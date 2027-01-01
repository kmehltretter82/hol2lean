import Hol2Lean.CakeML.MatchProof

/- HOL4's own theorems about the whole expression type and its typing relation. -/
namespace Hol2Lean.CakeML.Ref.Article.Facts
open Candle Candle.Faithful Store Environment

private def compute := "repeat' first | rfl | apply And.intro | intro"

theorem shapeInduct {P : Shape → Prop} (any : P .any) (prim : ∀ p, P (.prim p)) (con : ∀ k, P (.con k))
    (tuple : ∀ ss, (∀ s ∈ ss, P s) → P (.tuple ss)) (list : ∀ s, P s → P (.list s)) : ∀ s, P s :=
  Shape.rec (motive_2 := fun ss => ∀ s ∈ ss, P s) any prim con tuple list
    nofun (fun _ _ h t => List.forall_mem_cons.mpr ⟨h,t⟩)

/-- The expressions in a table of rows. -/
def InRows (P : Expr → Prop) (rows : Rows) : Prop :=
  ∀ row ∈ rows, (∀ x, row.2.1 = some x → P x) ∧ P row.2.2

theorem exprInduct {P : Expr → Prop} (raise : ∀ e, P e → P (.raise e))
    (handle : ∀ e rows, P e → InRows P rows → P (.handle e rows)) (lit : ∀ l, P (.lit l))
    (con : ∀ k es, (∀ e ∈ es, P e) → P (.con k es)) (var : ∀ x, P (.var x)) (fn : ∀ x e, P e → P (.fn x e))
    (app : ∀ op es, (∀ e ∈ es, P e) → P (.app op es)) (log : ∀ op a b, P a → P b → P (.log op a b))
    (ifE : ∀ a b e, P a → P b → P e → P (.ifE a b e)) (mat : ∀ e rows, P e → InRows P rows → P (.mat e rows))
    (letE : ∀ x a b, P a → P b → P (.letE x a b))
    (letrec : ∀ (fs : Funs Expr) e, (∀ f ∈ fs, P f.2.2) → P e → P (.letrec fs e)) (typed : ∀ e t, P e → P (.typed e t))
    (located : ∀ e l, P e → P (.located e l)) (openE : ∀ path e, P e → P (.openE path e))
    (assert : ∀ e s, P e → P (.assert e s)) : ∀ e, P e :=
  Expr.rec (motive_2 := fun es => ∀ e ∈ es, P e) (motive_3 := fun fs => ∀ f ∈ fs, P f.2.2) (motive_4 := InRows P)
    (motive_5 := fun p => P p.2.2) (motive_6 := fun row => (∀ x, row.2.1 = some x → P x) ∧ P row.2.2)
    (motive_7 := fun p => P p.2) (motive_8 := fun p => (∀ x, p.1 = some x → P x) ∧ P p.2)
    (motive_9 := fun o => ∀ x, o = some x → P x)
    lit (fun e => raise e) (fun k es => con k es) var (fun op es => app op es) (fun x e => fn x e)
    (fun op a b => log op a b) (fun a b e => ifE a b e) (fun x a b => letE x a b) (fun fs e => letrec fs e)
    (fun e rows => mat e rows) (fun e rows => handle e rows) (fun e t => typed e t) (fun e l => located e l)
    (fun path e => openE path e) (fun e s => assert e s)
    nofun (fun _ _ h t => List.forall_mem_cons.mpr ⟨h,t⟩) nofun (fun _ _ h t => List.forall_mem_cons.mpr ⟨h,t⟩)
    nofun (fun _ _ h t => List.forall_mem_cons.mpr ⟨h,t⟩)
    (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (fun _ _ h i => ⟨h,i⟩) nofun (fun _ h _ e => Option.some.inj e ▸ h)

/-- CakeML's premise for a table of rows, for any judgment P. -/
def RowsIn (P : TypeEnv → Context → Expr → Ty → Prop) (g : TypeEnv) (d : Context) (rows : Rows) (a t : Ty) : Prop :=
  ∀ row ∈ rows, ∃ bs, (patNames row.1).Nodup ∧ TypedPat (numTvs d) g row.1 a bs ∧
    (∀ x, row.2.1 = some x → P g (bindVars 0 bs d) x Tbool) ∧ P g (bindVars 0 bs d) row.2.2 t

/-- P, Q and R respect every typing rule for expressions, lists and functions. -/
structure Closed (P : TypeEnv → Context → Expr → Ty → Prop) (Q : TypeEnv → Context → List Expr → List Ty → Prop)
    (R : TypeEnv → Context → Funs Expr → Bindings → Prop) : Prop where
  lit : ∀ g d l, P g d (.lit l) (literalType l)
  raise : ∀ g d e t, checkFree (numTvs d) [] t ∧ P g d e Texn → P g d (.raise e) t
  handle : ∀ g d e rows t, P g d e t ∧ rows ≠ [] ∧ RowsIn P g d rows Texn t → P g d (.handle e rows) t
  con : ∀ g d k es names i args fields, (∀ a ∈ args, checkFree (numTvs d) [] a) ∧ List.length names = List.length args ∧
    Q g d es (specialize names args fields) ∧ nsLookup g.c k = some (names,fields,i) → P g d (.con (some k) es) (.app args i)
  tuple : ∀ g d es ts, Q g d es ts → P g d (.con none es) (Ttup ts)
  var : ∀ g d x u args k, k = List.length args ∧ (∀ a ∈ args, checkFree (numTvs d) [] a) ∧ lookupVar x d g = some (k,u) →
    P g d (.var x) (instantiate 0 args u)
  fn : ∀ g d x e a b, checkFree (numTvs d) [] a ∧ P g (.name x 0 a d) e b → P g d (.fn x e) (Tfn a b)
  app : ∀ g d op es ts t, Q g d es ts ∧ typeOp op ts t ∧ checkFree (numTvs d) [] t → P g d (.app op es) t
  log : ∀ g d op a b, P g d a Tbool ∧ P g d b Tbool → P g d (.log op a b) Tbool
  ifE : ∀ g d a b e t, P g d a Tbool ∧ P g d b t ∧ P g d e t → P g d (.ifE a b e) t
  mat : ∀ g d e rows a t, P g d e a ∧ rows ≠ [] ∧ RowsIn P g d rows a t → P g d (.mat e rows) t
  letE : ∀ g d x e body a b, P g d e a ∧ P g (optBind x 0 a d) body b → P g d (.letE x e body) b
  letrec : ∀ g d fs e t bs, R g (bindVars 0 bs d) fs bs ∧ P g (bindVars 0 bs d) e t → P g d (.letrec fs e) t
  typed : ∀ g d e a, astFree [] a ∧ astNames g.t a ∧ P g d e (astType g.t a) → P g d (.typed e a) (astType g.t a)
  located : ∀ g d e l t, P g d e t → P g d (.located e l) t
  openE : ∀ g d path o e t, openTypes path g = some o ∧ P (extendTypes o g) (mask (hides o.v) d) e t → P g d (.openE path e) t
  assert : ∀ g d e s t, P g d e t ∧ typeShape (numTvs d) g s t → P g d (.assert e s) t
  nil : ∀ g d, Q g d [] []
  cons : ∀ g d e es t ts, P g d e t ∧ Q g d es ts → Q g d (e::es) (t::ts)
  empty : ∀ g d, R g d [] []
  more : ∀ g d f x e fs bs a b, checkFree (numTvs d) [] (Tfn a b) ∧ P g (.name x 0 a d) e b ∧ R g d fs bs ∧
    Lib.lookup bs f = none → R g d ((f,x,e)::fs) ((f,Tfn a b)::bs)

section
variable {P : TypeEnv → Context → Expr → Ty → Prop} {Q : TypeEnv → Context → List Expr → List Ty → Prop}
  {R : TypeEnv → Context → Funs Expr → Bindings → Prop}

mutual
  theorem Closed.expr (c : Closed P Q R) {g d e t} (h : Typed g d e t) : P g d e t :=
    match h with
    | .lit => c.lit _ _ _
    | .raise f e => c.raise _ _ _ _ ⟨f,c.expr e⟩
    | .handle e ne rows => c.handle _ _ _ _ _ ⟨c.expr e,ne,c.rows rows⟩
    | .con f len es entry => c.con _ _ _ _ _ _ _ _ ⟨f,len,c.list es,entry⟩
    | .tuple es => c.tuple _ _ _ _ (c.list es)
    | .var len f entry => c.var _ _ _ _ _ _ ⟨len,f,entry⟩
    | .fn f e => c.fn _ _ _ _ _ _ ⟨f,c.expr e⟩
    | .app es op f => c.app _ _ _ _ _ _ ⟨c.list es,op,f⟩
    | .log a b => c.log _ _ _ _ _ ⟨c.expr a,c.expr b⟩
    | .ifE a b e => c.ifE _ _ _ _ _ _ ⟨c.expr a,c.expr b,c.expr e⟩
    | .mat e ne rows => c.mat _ _ _ _ _ _ ⟨c.expr e,ne,c.rows rows⟩
    | .letE e body => c.letE _ _ _ _ _ _ _ ⟨c.expr e,c.expr body⟩
    | .letrec fs e => c.letrec _ _ _ _ _ _ ⟨c.funs fs,c.expr e⟩
    | .typed f names e => c.typed _ _ _ _ ⟨f,names,c.expr e⟩
    | .located e => c.located _ _ _ _ _ (c.expr e)
    | .openE entry e => c.openE _ _ _ _ _ _ ⟨entry,c.expr e⟩
    | .assert e s => c.assert _ _ _ _ _ ⟨c.expr e,s⟩
  theorem Closed.rows (c : Closed P Q R) {g d rows a t} (h : TypedRows g d rows a t) : RowsIn P g d rows a t :=
    match h with
    | .nil => nofun
    | .cons nd p guard e rest =>
      List.forall_mem_cons.mpr ⟨⟨_,nd,p,fun x hx => c.expr (guard x hx),c.expr e⟩,c.rows rest⟩
  theorem Closed.list (c : Closed P Q R) {g d es ts} (h : TypedList g d es ts) : Q g d es ts :=
    match h with
    | .nil => c.nil _ _
    | .cons e es => c.cons _ _ _ _ _ _ ⟨c.expr e,c.list es⟩
  theorem Closed.funs (c : Closed P Q R) {g d fs bs} (h : TypedFuns g d fs bs) : R g d fs bs :=
    match h with
    | .nil => c.empty _ _
    | .cons f e fs fresh => c.more _ _ _ _ _ _ _ _ _ ⟨f,c.expr e,c.funs fs,fresh⟩
end
end

private def structural : List (String × String) := [
  ("list_NULL_DEF","simp [All,null]"), ("option_IS_SOME_DEF","simp [All,isSome]"),
  ("rich_list_REPLICATE",compute), ("pair_setFST_def",compute), ("bnfPrelims_IN_optSET",compute),
  ("nsOpen_def",compute), ("word_size_distinct","simp [All]"),
  ("word_size_induction","rintro P ⟨a,b⟩ x
  cases x <;> assumption"),
  ("prim_type_11","simp [All]"), ("prim_type_distinct","simp [All]"),
  ("prim_type_induction","rintro P ⟨a,b,c,d,w,f⟩ x
  cases x
  case word n => exact w n
  all_goals assumption"),
  ("shape_assert_11","simp [All]"), ("shape_assert_distinct","simp [All]"),
  ("shape_assert_induction","rintro P ⟨any,prim,con,tuple,list⟩
  exact shapeInduct any prim con tuple list"),
  ("exp_11","simp [All]"), ("exp_distinct","simp [All]"),
  ("exp_induction","rintro P ⟨raise,handle,lit,con,var,fn,app,log,ifE,mat,letE,letrec,typed,located,openE,assert⟩
  have rows : ∀ {rs : Rows}, InRows P rs → ∀ x r row, ((∃ o, o = some x ∧ o = r.1) ∨ x = r.2) ∧ r = row.2 ∧ row ∈ rs → P x := by
    rintro rs h x r row ⟨⟨_,rfl,eq⟩ | rfl,rfl,mem⟩
    · exact (h row mem).1 _ eq.symm
    · exact (h row mem).2
  refine exprInduct raise (fun e rs h i => handle e rs ⟨h,fun x row r ⟨⟨a,b⟩,c⟩ => rows i x r row ⟨a,b,c⟩⟩) lit
    (fun k es h => con es h k) var (fun x e h => fn e h x) (fun op es h => app es h op)
    (fun op a b h i => log a b ⟨h,i⟩ op) (fun a b e h i j => ifE a b e ⟨h,i,j⟩)
    (fun e rs h i => mat e rs ⟨h,fun x row r ⟨⟨a,b⟩,c⟩ => rows i x r row ⟨a,b,c⟩⟩)
    (fun x a b h i => letE a b ⟨h,i⟩ x) (fun fs e h i => letrec fs e ⟨?_,i⟩)
    (fun e t h => typed e h t) (fun e l h => located e h l) (fun path e h => openE e h path) (fun e s h => assert e h s)
  rintro x f r ⟨⟨eq,eq'⟩,mem⟩
  have same : x = f.2.2 := Eq.trans eq (congrArg Prod.snd eq')
  exact same ▸ h f mem")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [openLibrary,openNamespace,openSyntax] do
    Statements.proveAll x T structural

private def typing : List (String × String) := [
  ("recordtype_type_env_seldef_c_fupd_def",compute), ("recordtype_type_env_seldef_t_fupd_def",compute),
  ("extend_dec_tenv_def",compute), ("open_tenv_def",compute), ("tveMask_def",compute), ("t_of_def",compute),
  ("type_shape_def","simp [All,typeShape,typeShapes]"), ("is_value_def","simp [All,isValue,every]"),
  ("type_e_rules","exact ⟨fun _ _ _ _ => .lit,fun _ _ _ _ => .lit,fun _ _ _ _ => .lit,fun _ _ _ _ => .lit,
    fun _ _ _ _ => .lit,fun _ _ _ _ => .lit,
    fun _ _ _ _ ⟨f,e⟩ => .raise f e,fun _ _ _ _ _ ⟨e,ne,rows⟩ => .handle e ne (typedRowsIff.mpr rows),
    fun _ _ _ _ _ _ _ _ ⟨f,len,es,entry⟩ => .con f len (specializeAlist _ _ _ ▸ es) entry,fun _ _ _ _ es => .tuple es,
    fun _ _ _ _ _ _ ⟨len,f,entry⟩ => .var len f entry,fun _ _ _ _ _ _ ⟨f,e⟩ => .fn f e,
    fun _ _ _ _ _ _ ⟨es,op,f⟩ => .app es op f,fun _ _ _ _ _ ⟨a,b⟩ => .log a b,fun _ _ _ _ _ _ ⟨a,b,e⟩ => .ifE a b e,
    fun _ _ _ _ _ _ ⟨e,ne,rows⟩ => .mat e ne (typedRowsIff.mpr rows),fun _ _ _ _ _ _ _ ⟨e,body⟩ => .letE e body,
    fun _ _ _ _ _ _ ⟨fs,e⟩ => .letrec (typedFunsIff.mpr fs) e,fun _ _ _ _ ⟨f,names,e⟩ => .typed f names e,
    fun _ _ _ _ _ e => .located e,fun _ _ _ _ _ _ ⟨entry,e⟩ => .openE entry e,fun _ _ _ _ _ ⟨e,s⟩ => .assert e s,
    fun _ _ _ => .nil,fun _ _ _ _ _ _ ⟨e,es⟩ => .cons e es,
    fun _ _ _ => .nil,fun _ _ _ _ _ _ _ _ _ ⟨f,e,fs,fresh⟩ => .cons f e fs fresh⟩"),
  ("type_e_ind","rintro P Q R ⟨i,c,s,w,d,f,raise,handle,con,tuple,var,fn,app,log,ifE,mat,letE,letrec,typed,located,
    openE,assert,nil,cons,empty,more⟩
  have all : Closed P Q R := {
    lit := fun _ _ l => match l with
      | .int _ => i _ _ _ trivial
      | .char _ => c _ _ _ trivial
      | .str _ => s _ _ _ trivial
      | .word8 _ => w _ _ _ trivial
      | .word64 _ => d _ _ _ trivial
      | .float64 _ => f _ _ _ trivial
    raise, handle
    con := fun _ _ _ _ _ _ _ _ ⟨f,len,es,entry⟩ => con _ _ _ _ _ _ _ _ ⟨f,len,specializeAlist _ _ _ ▸ es,entry⟩
    tuple, var, fn, app, log, ifE, mat, letE, letrec, typed, located, openE, assert
    nil := fun _ _ => nil _ _ trivial
    cons
    empty := fun _ _ => empty _ _ trivial
    more }
  exact ⟨fun _ _ _ _ h => all.expr h,fun _ _ _ _ h => all.list h,fun _ _ _ _ h => all.funs (typedFunsIff.mpr h)⟩"),
  ("type_e_cases","refine ⟨fun g d e t => propext ⟨fun h => ?_,?_⟩,fun g d es ts => propext ⟨fun h => ?_,?_⟩,
    fun g d fs bs => propext ⟨fun h => ?_,?_⟩⟩
  · cases h with
    | lit =>
      rename_i l
      cases l
      case int => exact .inl ⟨_,rfl,rfl,trivial⟩
      case char =>
        iterate 1 apply Or.inr
        exact .inl ⟨_,rfl,rfl,trivial⟩
      case str =>
        iterate 2 apply Or.inr
        exact .inl ⟨_,rfl,rfl,trivial⟩
      case word8 =>
        iterate 3 apply Or.inr
        exact .inl ⟨_,rfl,rfl,trivial⟩
      case word64 =>
        iterate 4 apply Or.inr
        exact .inl ⟨_,rfl,rfl,trivial⟩
      case float64 =>
        iterate 5 apply Or.inr
        exact .inl ⟨_,rfl,rfl,trivial⟩
    | raise f e =>
      iterate 6 apply Or.inr
      exact .inl ⟨_,rfl,f,e⟩
    | handle e ne rows =>
      iterate 7 apply Or.inr
      exact .inl ⟨_,_,rfl,e,ne,typedRowsIff.mp rows⟩
    | con f len es entry =>
      iterate 8 apply Or.inr
      exact .inl ⟨_,_,_,_,_,_,rfl,rfl,f,len,specializeAlist _ _ _ ▸ es,entry⟩
    | tuple es =>
      iterate 9 apply Or.inr
      exact .inl ⟨_,_,rfl,rfl,es⟩
    | var len f entry =>
      iterate 10 apply Or.inr
      exact .inl ⟨_,_,_,_,rfl,rfl,len,f,entry⟩
    | fn f e =>
      iterate 11 apply Or.inr
      exact .inl ⟨_,_,_,_,rfl,rfl,f,e⟩
    | app es op f =>
      iterate 12 apply Or.inr
      exact .inl ⟨_,_,_,rfl,es,op,f⟩
    | log a b =>
      iterate 13 apply Or.inr
      exact .inl ⟨_,_,_,rfl,rfl,a,b⟩
    | ifE a b e =>
      iterate 14 apply Or.inr
      exact .inl ⟨_,_,_,rfl,a,b,e⟩
    | mat e ne rows =>
      iterate 15 apply Or.inr
      exact .inl ⟨_,_,_,rfl,e,ne,typedRowsIff.mp rows⟩
    | letE e body =>
      iterate 16 apply Or.inr
      exact .inl ⟨_,_,_,_,rfl,e,body⟩
    | letrec fs e =>
      iterate 17 apply Or.inr
      exact .inl ⟨_,_,_,rfl,typedFunsIff.mp fs,e⟩
    | typed f names e =>
      iterate 18 apply Or.inr
      exact .inl ⟨_,_,rfl,rfl,f,names,e⟩
    | located e =>
      iterate 19 apply Or.inr
      exact .inl ⟨_,_,rfl,e⟩
    | openE entry e =>
      iterate 20 apply Or.inr
      exact .inl ⟨_,_,_,rfl,entry,e⟩
    | assert e s =>
      iterate 21 apply Or.inr
      exact ⟨_,_,rfl,e,s⟩
  · rintro (⟨_,rfl,rfl,_⟩ | ⟨_,rfl,rfl,_⟩ | ⟨_,rfl,rfl,_⟩ | ⟨_,rfl,rfl,_⟩ |
      ⟨_,rfl,rfl,_⟩ | ⟨_,rfl,rfl,_⟩ | ⟨_,rfl,f,e⟩ | ⟨_,_,rfl,e,ne,rows⟩ |
      ⟨_,_,_,_,_,_,rfl,rfl,f,len,es,entry⟩ | ⟨_,_,rfl,rfl,es⟩ | ⟨_,_,_,_,rfl,rfl,len,f,entry⟩ | ⟨_,_,_,_,rfl,rfl,f,e⟩ |
      ⟨_,_,_,rfl,es,op,f⟩ | ⟨_,_,_,rfl,rfl,a,b⟩ | ⟨_,_,_,rfl,a,b,e⟩ | ⟨_,_,_,rfl,e,ne,rows⟩ |
      ⟨_,_,_,_,rfl,e,body⟩ | ⟨_,_,_,rfl,fs,e⟩ | ⟨_,_,rfl,rfl,f,names,e⟩ | ⟨_,_,rfl,e⟩ |
      ⟨_,_,_,rfl,entry,e⟩ | ⟨_,_,rfl,e,s⟩)
    · exact .lit
    · exact .lit
    · exact .lit
    · exact .lit
    · exact .lit
    · exact .lit
    · exact .raise f e
    · exact .handle e ne (typedRowsIff.mpr rows)
    · exact .con f len (specializeAlist _ _ _ ▸ es) entry
    · exact .tuple es
    · exact .var len f entry
    · exact .fn f e
    · exact .app es op f
    · exact .log a b
    · exact .ifE a b e
    · exact .mat e ne (typedRowsIff.mpr rows)
    · exact .letE e body
    · exact .letrec (typedFunsIff.mpr fs) e
    · exact .typed f names e
    · exact .located e
    · exact .openE entry e
    · exact .assert e s
  · cases h with
    | nil => exact .inl ⟨rfl,rfl,trivial⟩
    | cons e es => exact .inr ⟨_,_,_,_,rfl,rfl,e,es⟩
  · rintro (⟨rfl,rfl,_⟩ | ⟨_,_,_,_,rfl,rfl,e,es⟩)
    · exact .nil
    · exact .cons e es
  · cases typedFunsIff.mpr h with
    | nil => exact .inl ⟨rfl,rfl,trivial⟩
    | cons f e fs fresh => exact .inr ⟨_,_,_,_,_,_,_,rfl,rfl,f,e,fs.functions,fresh⟩
  · rintro (⟨rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,_,rfl,rfl,f,e,fs,fresh⟩)
    · exact Functions.nil
    · exact Functions.cons f e fs fresh")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [openTyping] do
    Statements.proveAll x T typing

end Hol2Lean.CakeML.Ref.Article.Facts
