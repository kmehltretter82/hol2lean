import Hol2Lean.CakeML.DeclarationSound
import Hol2Lean.CakeML.InitialConstructors

/- What whole programs can do, and the state in which CakeML starts them. -/
namespace Hol2Lean.CakeML.Ref
open Candle (MLString FMap lit)
open Candle.Faithful

/-- A finite or infinite list. -/
structure LazyList (A : Type u) where
  nth : Nat → Option A
  closed : ∀ n, nth n = none → nth (n + 1) = none

namespace LazyList
variable {A : Type u}

@[ext] theorem ext {a b : LazyList A} (h : ∀ n, a.nth n = b.nth n) : a = b := by
  cases a
  cases b
  cases funext h
  rfl

def nil : LazyList A := ⟨fun _ => none,fun _ _ => rfl⟩

instance : Inhabited (LazyList A) := ⟨nil⟩

def cons (x : A) (l : LazyList A) : LazyList A where
  nth | 0 => some x | n + 1 => l.nth n
  closed | 0, h => by cases h | n + 1, h => l.closed n h

def tail (l : LazyList A) : LazyList A := ⟨fun n => l.nth (n + 1),fun n => l.closed (n + 1)⟩

def ofList : List A → LazyList A
  | [] => nil
  | x::xs => cons x (ofList xs)

/-- The first `n` elements, if there are so many. -/
def take : Nat → LazyList A → Option (List A)
  | 0, _ => some []
  | n + 1, l => match l.nth 0 with
    | none => none
    | some x => (take n l.tail).map (x :: ·)

/-- The elements of a finite list. -/
noncomputable def toList (l : LazyList A) : Option (List A) :=
  open Classical in if h : ∃ xs, l = ofList xs then some h.choose else none

/-- `b` continues `a`. -/
def before (a b : LazyList A) : Prop := ∀ n x, a.nth n = some x → b.nth n = some x

/-- `l` is the shortest list that continues all members of `s`. -/
def lub (s : LazyList A → Prop) (l : LazyList A) : Prop :=
  (∀ a, s a → before a l) ∧ ∀ u, (∀ a, s a → before a u) → before l u
end LazyList

/-- How a run ended. Running out of memory is left to the compiler. -/
inductive Ending where
  | success
  | memoryOut
  | foreign (e : FinalEvent)
  deriving Inhabited

/-- What an observer sees of a program: its foreign calls and its end. -/
inductive Behaviour where
  | diverge (trace : LazyList Event)
  | terminate (how : Ending) (trace : List Event)
  -- A type error at run time.
  | fail
  deriving Inhabited

def runProgram (s : State α) (env : Env) (clock : Nat) (ds : List Dec) : Foreign α × Result Env Val :=
  let (t,r) := evaluateDecs {s with clock} env ds
  (t.ffi,r)

/-- How a run with the given result ends, unless the clock ran out. -/
def endsAs : Result Env Val → Ending → Prop
  | .err (.abort (.ffi e)), how => how = .foreign e
  | r, how => r ≠ .err (.abort .timeout) ∧ how = .success

/-- The behaviours for fixed oracles. A program diverges if every clock
    runs out. Its trace is then the limit of the traces for all clocks. -/
def behaves (s : State α) (env : Env) (ds : List Dec) : Behaviour → Prop
  | .terminate how trace => ∃ clock ffi r, runProgram s env clock ds = (ffi,r) ∧
    endsAs r how ∧ trace = ffi.events ∧ r ≠ .err (.abort .typeError)
  | .diverge trace => (∀ clock, ∃ ffi, runProgram s env clock ds = (ffi,.err (.abort .timeout))) ∧
    LazyList.lub (fun l => ∃ clock, l = .ofList (runProgram s env clock ds).1.events) trace
  | .fail => ∃ clock, (runProgram s env clock ds).2 = .err (.abort .typeError)

/-- The behaviours for any answers about pointer equality and `Eval`. -/
def programBehaves (s : State α) (env : Env) (ds : List Dec) (b : Behaviour) : Prop :=
  ∃ ptrEq evalOracle, behaves {s with ptrEq,evalOracle} env ds b

/-- Well-typed programs never run into a type error. -/
theorem TypedDecs.safe {α : Type u} {s : State α} {env c m is g x ds o b} (h : TypedDecs x g ds is o)
    (inv : Invariant s env c m is g) (run : programBehaves s env ds b) : b ≠ .fail := by
  rintro rfl
  obtain ⟨ptrEq,evalOracle,clock,run⟩ := run
  have inv : Invariant {s with ptrEq,evalOracle,clock} env c m is g :=
    ⟨inv.types,inv.ctors,inv.stamps,inv.values,inv.store⟩
  have ok := h.sound inv
  simp only [runProgram,evaluateDecs] at run
  generalize runDecs evalOne ds _ env = out at run ok
  cases ok with
  | bound => cases run
  | raised => cases run
  | stopped _ _ _ ne => exact ne (Err.abort.inj (Result.err.inj run))

/-- CakeML evaluates these declarations before any program. Their order
    gives the constructors of Booleans, lists and exceptions their stamps. -/
def initialDecs : List Dec :=
  [.exnD .none (lit "Bind") [], .exnD .none (lit "Chr") [], .exnD .none (lit "Div") [],
   .exnD .none (lit "Subscript") [],
   .typeD .none [([],lit "bool",[(lit "False",[]),(lit "True",[])])],
   .typeD .none [([lit "'a"],lit "list",
    [(lit "[]",[]),(lit "::",[.var (lit "'a"),.app [.var (lit "'a")] (.short (lit "list"))])])]]

def addDecs (p : State α × Env) (ds : List Dec) : Option (State α × Env) :=
  match evaluateDecs p.1 p.2 ds with
  | (t,.val inner) => some (t,extendEnv inner p.2)
  | (_,.err _) => none

/-- The state and environment in which a program starts. -/
def initialState (ffi : Foreign α) : Option (State α × Env) :=
  addDecs ({State.start ffi with ptrEq := fun _ _ => false, evalOracle := fun _ => (some (lit ""),fun _ _ _ => 0)},
    ⟨nsEmpty,nsEmpty⟩) initialDecs

def initialTypes : TypeEnv where
  v := nsEmpty
  c := fromList [(lit "Bind",[],[],Texn_num), (lit "Chr",[],[],Texn_num), (lit "Div",[],[],Texn_num),
    (lit "Subscript",[],[],Texn_num), (lit "False",[],[],Tbool_num), (lit "True",[],[],Tbool_num),
    (lit "[]",[lit "'a"],[],Tlist_num),
    (lit "::",[lit "'a"],[.var (lit "'a"),Tlist (.var (lit "'a"))],Tlist_num)].reverse
  t := fromList [(lit "array",[lit "'a"],.app [.var (lit "'a")] Tarray_num), (lit "bool",[],.app [] Tbool_num),
    (lit "char",[],.app [] Tchar_num), (lit "double",[],.app [] Tdouble_num), (lit "exn",[],.app [] Texn_num),
    (lit "int",[],.app [] Tint_num), (lit "list",[lit "'a"],.app [.var (lit "'a")] Tlist_num),
    (lit "ref",[lit "'a"],.app [.var (lit "'a")] Tref_num), (lit "string",[],.app [] Tstring_num),
    (lit "unit",[],.app [] Ttup_num), (lit "vector",[lit "'a"],.app [.var (lit "'a")] Tvector_num),
    (lit "word64",[],.app [] Tword64_num), (lit "word8",[],.app [] Tword8_num),
    (lit "word8array",[],.app [] Tword8array_num)].reverse

def initialIds : Nat → Prop := Lib.listSet (Tlist_num :: Tbool_num :: primitiveTypes)

end Hol2Lean.CakeML.Ref
