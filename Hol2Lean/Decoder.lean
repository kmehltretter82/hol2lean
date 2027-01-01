import Hol2Lean.Article

namespace Hol2Lean

/- A second, declarative check of the supported explicit-v6 text format.
   Compare each token with a canonical spelling, without calling decodeToken,
   toInt?, or slicing quotes off the input. -/
private def escapes : List Char → Bool
  | [] => true
  | '\\' :: c :: rest => (c == '.' || c == '"' || c == '\\') && escapes rest
  | c :: rest => c != '"' && c != '\\' && escapes rest

def Command.canonical (c : Command) : Bool :=
  match c.token with
  | .num k => c.raw == toString k
  | .name n => c.raw == "\"" ++ n ++ "\"" && escapes n.toList
  | .op op => c.raw == op && commands.contains op

def sourceLines (text : String) : List (String × Nat) :=
  ((text.splitOn "\n").zipIdx 1).filter (fun (s,_) => !s.isEmpty && !s.startsWith "#")

def header (cs : Array Command) : Bool :=
  match cs[0]?, cs[1]? with
  | some (Command.mk _ _ (.num 6)), some (Command.mk _ _ (.op "version")) => true
  | _, _ => false

def Conforms (text : String) (cs : Array Command) : Prop :=
  header cs = true ∧ cs.toList.map (fun c => (c.raw,c.line)) = sourceLines text ∧
  ∀ c ∈ cs.toList, c.canonical = true

private def checkText (text : String) (cs : Array Command) :
    Check {cs // Conforms text cs} :=
  if h : header cs && cs.toList.all Command.canonical then
    if e : cs.toList.map (fun c => (c.raw,c.line)) = sourceLines text then
      .ok ⟨cs,(Bool.and_eq_true_iff.mp h).1,e,List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2⟩
    else .error "command or source line mismatch"
  else .error "noncanonical v6 token or header"

def decodeChecked (text : String) : Check {cs // Conforms text cs} :=
  decode text >>= checkText text

structure CheckedArticle (bytes : ByteArray) (ds : List Definition) where
  text : String
  exactBytes : text.toUTF8 = bytes
  program : Array Command
  conforms : Conforms text program
  machine : Machine
  ran : execute program ds = .ok machine

def readBytes (bytes : ByteArray) (ds : List Definition := []) :
    Check (CheckedArticle bytes ds) := do
  let some text := String.fromUTF8? bytes | throw "invalid UTF-8 article"
  if e : text.toUTF8 = bytes then
    let ⟨cs,h⟩ ← decodeChecked text
    match run : execute cs ds with
    | .error msg => throw msg
    | .ok m => return ⟨text,e,cs,h,m,run⟩
  else throw "noncanonical UTF-8 article"

theorem CheckedArticle.sound {bytes : ByteArray} {ds : List Definition}
    (a : CheckedArticle bytes ds) (M : Model) (h : Inputs M a.machine.assumptions) :
    ∀ e ∈ a.machine.exports.toList, M.Valid e.proof.seq :=
  execute_sound a.program a.machine a.ran M h

end Hol2Lean
