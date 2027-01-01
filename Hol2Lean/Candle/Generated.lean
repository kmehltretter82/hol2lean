import Hol2Lean.Candle.Replay

namespace Hol2Lean.Candle

namespace Replay
open Hol2Lean.Candle.Inputs
open scoped Hol2Lean.Replay

-- Stream one declaration at a time. Expanded intermediate propositions
-- repeat the complete conjunction of inference rules many times.
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd do
  let a ← Lean.ofExcept (Source.read Source.article.toUTF8)
  let (m,e) := (a.checked.machine, a.target.entry)
  -- The three string literals in this proof occur almost forty thousand
  -- times. Use the actual dictionary terms, including all CHR numerals.
  let lits := m.dict.toList.filterMap fun (_,v) => match v with
    | .term t@(.app (.declared "HOL4.mlstring.implode" ..) _) => some t
    | _ => none
  let i := {a.interp with literals := lits.eraseDups}
  elaborateDeclarations (← Lean.ofExcept (Render.literalDefinitions i))
  for n in m.nodes do
    let decl ← Lean.ofExcept ((Source.render i n).mapError (s!"article line {n.line}: " ++ ·))
    elaborateDeclarations #[decl]
    if (← get).messages.hasErrors then
      throwError "Candle replay failed at line {n.line} ({n.command})"
  elaborateDeclarations #[← Lean.ofExcept (Render.output "reflThm" e.proof "n" i)]

end Replay

end Hol2Lean.Candle
