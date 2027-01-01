import Hol2Lean.Render

/- A companion file from HOL4's Term.all_consts records each exported
   symbol's original type scheme in postfix order. Only the trusted Lean
   interpretation supplies target names. -/
namespace Hol2Lean.HOL4

private def scheme (v : Vocabulary) (text : String) : Check Ty := do
  let mut stack := []
  for token in text.splitOn " " do
    if token.startsWith "'" then
      stack := Ty.param token :: stack
    else
      let [digits,op] := token.splitOn ":" | throw s!"invalid type token {token}"
      let some arity := digits.toNat? | throw s!"invalid arity {digits}"
      unless arity ≤ stack.length do throw "missing type arguments"
      let args := (stack.take arity).reverse
      stack := (← v.typeOfOp op args) :: stack.drop arity
  let [t] := stack | throw "expected a single type"
  return t

def interpretation (text : String) (operators : List (String × Nat × String))
    (symbols : List (String × String)) : Check Render.Interpretation := do
  let i : Render.Interpretation := {operators}
  let mut constants := []
  let mut seen := []
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    let [n,src] := line.splitOn "\t" | throw s!"expected a HOL4 signature: {line}"
    if seen.contains n then throw s!"duplicate HOL4 constant: {n}"
    seen := n :: seen
    let t ← (scheme i.vocabulary src).mapError (s!"{n}: " ++ ·)
    if (Term.constant n t).isOk then continue
    let some target := symbols.lookup n | throw s!"missing HOL4 interpretation for {n}"
    constants := (n,t,target) :: constants
  unless (symbols.map Prod.fst).Nodup do throw "duplicate HOL4 interpretation"
  return {i with constants := constants.reverse}

end Hol2Lean.HOL4
