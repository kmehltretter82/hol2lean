import Hol2Lean.Article

namespace Hol2Lean
open scoped SourceNames

/- A second, declarative check of the supported explicit-v6 text format.
   Compare each token with a canonical spelling, without calling decodeToken,
   toInt?, or slicing quotes off the input. The ASCII delimiters cannot
   occur inside multibyte code points. Nat comparison avoids importing
   classical decidability through the UInt8 order instance. -/
private def octets (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def escapes : List Nat → Bool
  | [] => true
  | 92 :: c :: rest => (c == 46 || c == 34 || c == 92) && escapes rest
  | c :: rest => c != 34 && c != 92 && escapes rest

def Command.canonical (c : Command) : Bool :=
  match c.token with
  | .num k => c.raw == toString k
  | .name n => c.raw == "\"" ++ n ++ "\"" && escapes (octets n)
  | .op op => c.raw == op && commands.contains op

def sourceLines (text : String) : List (List Nat × Nat) :=
  (((octets text).splitOn 10).zipIdx 1).filter (fun (s,_) => !s.isEmpty && s.head? != some 35)

private def commandLines (cs : Array Command) :=
  cs.toList.map fun c => (octets c.raw, c.line)

def header (cs : Array Command) : Bool :=
  match cs[0]?, cs[1]? with
  | some (Command.mk _ _ (.num 6)), some (Command.mk _ _ (.op "version")) => true
  | _, _ => false

def Conforms (text : String) (cs : Array Command) : Prop :=
  header cs = true ∧ commandLines cs = sourceLines text ∧
  ∀ c ∈ cs.toList, c.canonical = true

private def checkText (text : String) (cs : Array Command) :
    Check {cs // Conforms text cs} :=
  if h : header cs && cs.toList.all Command.canonical then
    if e : commandLines cs = sourceLines text then
      .ok ⟨cs,(Bool.and_eq_true_iff.mp h).1,e,List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2⟩
    else .error "command or source line mismatch"
  else .error "noncanonical v6 token or header"

def decodeChecked (text : String) : Check {cs // Conforms text cs} :=
  decode text >>= checkText text

structure CheckedArticle (bytes : ByteArray) (ds : List Definition) (v : Vocabulary := {}) where
  text : String
  exactBytes : text.toUTF8 = bytes
  program : Array Command
  conforms : Conforms text program
  machine : Machine
  ran : execute program ds v = .ok machine

def readBytes (bytes : ByteArray) (ds : List Definition := []) (v : Vocabulary := {}) :
    Check (CheckedArticle bytes ds v) := do
  let some text := String.fromUTF8? bytes | throw "invalid UTF-8 article"
  if e : text.toUTF8 = bytes then
    let ⟨cs,h⟩ ← decodeChecked text
    match run : execute cs ds v with
    | .error msg => throw msg
    | .ok m => return ⟨text,e,cs,h,m,run⟩
  else throw "noncanonical UTF-8 article"

theorem CheckedArticle.sound {bytes : ByteArray} {ds : List Definition} {v : Vocabulary}
    (a : CheckedArticle bytes ds v) (M : Model) (h : Inputs M a.machine.assumptions) :
    ∀ e ∈ a.machine.exports.toList, M.Valid e.proof.seq :=
  execute_sound a.program a.machine a.ran M h

end Hol2Lean
