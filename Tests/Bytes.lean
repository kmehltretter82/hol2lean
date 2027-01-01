import Hol2Lean.Decoder
import Hol2Lean.Standard

open Hol2Lean

#eval show IO Unit from do
  let mut ds := []
  for (label,_) in standardArticles do
    let bytes ← IO.FS.readBinFile s!"experiments/opentheory/{label}.art"
    let a ← IO.ofExcept (readBytes bytes ds)
    ds := a.machine.definitions
  let bytes ← IO.FS.readBinFile "experiments/list-export/hol4/listPilot.art"
  let a ← IO.ofExcept (readBytes bytes)
  unless a.program.size == 7067 && a.machine.exports.size == 3 do
    throw (IO.userError "wrong certified list article")
  if (readBytes ⟨#[255]⟩).isOk then throw (IO.userError "accepted invalid UTF-8")
  let b ← IO.ofExcept (readBytes "# header\n6\n\nversion\n\"x\\.x\"\n".toUTF8)
  unless b.program.toList.map Command.line == [2,4,5] do throw (IO.userError "wrong source lines")
  let c ← IO.ofExcept (readBytes "6\n# λ\nversion\n\"文\\.α\"".toUTF8)
  unless c.program.toList.map Command.line == [1,3,4] do throw (IO.userError "UTF-8 line mismatch")
  for bad in ["α\\q", "β\\", "文\""] do
    let cmd : Command := ⟨3, "\"" ++ bad ++ "\"", .name bad⟩
    if cmd.canonical then throw (IO.userError "accepted noncanonical name")
