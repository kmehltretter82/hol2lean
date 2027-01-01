import Hol2Lean
import experiments.«list-export».Signatures

open Hol2Lean
universe u

example : Fixture.appendNil.{u} := APPEND_NIL
example : Fixture.appendAssoc.{u} := APPEND_ASSOC
example : Fixture.reverseAppend.{u} := REVERSE_APPEND
