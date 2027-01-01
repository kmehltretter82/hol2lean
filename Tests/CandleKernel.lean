import Hol2Lean.Candle.Theory
import Hol2Lean.Audit

namespace Hol2Lean.Candle.Example

def x := Term.var (lit "x") boolTy
def identity := Term.abs x x
def input := Term.comb identity x

theorem inputOk (o : Operations) : TERM o initCtxt input :=
  let std := (initTheoryOk o).2.2
  let hb : TYPE o initCtxt boolTy := .app std.2.1 (fun _ h => nomatch h)
  TermOk.comb (.abs hb (.var hb)) (.var hb) ⟨_, .comb (.abs .var) .var⟩

-- Compute both sides independently of the abstract typing and derivability lemmas.
example (s : Refs) :
    REFL input s = (.success (.sequent []
      (.comb (.comb (.const (lit "=") (funTy boolTy (funTy boolTy boolTy))) input) input)), s) :=
  rfl

example (o : Operations) : THM o initCtxt (.sequent [] (equation input input)) :=
  (derivesREFL (o := o) (initTheoryOk o) (inputOk o) default).2

-- A bad binder and a bad operator fail in different branches of type_of.
example (s : Refs) :
    REFL (.abs identity x) s = (.failure (.failure (lit "match")), s) :=
  rfl

example (s : Refs) :
    REFL (.comb (.var (lit "v") (.tyvar (lit "a"))) x) s =
      (.failure (.failure (lit "dest_type: type variable not a constructor")), s) :=
  rfl

run_cmd do
  for n in [``inspectType, ``equationOk, ``safeMkEq_spec, ``initTheoryOk, ``REFL_result,
            ``derivesREFL, ``inputOk] do
    discard <| Lean.Elab.Command.liftCoreM (Audit.axioms n)

#print axioms REFL_result
#print axioms derivesREFL

end Hol2Lean.Candle.Example
