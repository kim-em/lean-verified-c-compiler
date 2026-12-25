/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Sem.Behaviour
import VerifiedCCSpec.Sem.Match
import VerifiedCCSpec.Sem.MatchSim
import VerifiedCCSpec.Sem.Progress
import VerifiedCCSpec.Spike.Mem
import VerifiedCCSpec.Spike.Lang
import VerifiedCCSpec.C.Ptr
import VerifiedCCSpec.C.PtrSub
import VerifiedCCSpec.C.Layout
import VerifiedCCSpec.C.Mem
import VerifiedCCSpec.C.MInv
import VerifiedCCSpec.C.SmallGaps
import VerifiedCCSpec.C.Value
import VerifiedCCSpec.C.AbiDomain
import VerifiedCCSpec.C.Program
import VerifiedCCSpec.C.Commons
import VerifiedCCSpec.C.EvalOrder
import VerifiedCCSpec.C.Tls
import VerifiedCCSpec.C.Env
import VerifiedCCSpec.C.Libc
import VerifiedCCSpec.C.Libc.Library
import VerifiedCCSpec.C.Libc.Glibc
import VerifiedCCSpec.C.Libc.Stdio
import VerifiedCCSpec.C.Libc.Alloc
import VerifiedCCSpec.C.Builtins
import VerifiedCCSpec.C.Subobject
import VerifiedCCSpec.C.Varargs
import VerifiedCCSpec.C.AddrTaken
import VerifiedCCSpec.C.Expr
import VerifiedCCSpec.C.Atomic
import VerifiedCCSpec.C.Step
import VerifiedCCSpec.C.CallSpec
import VerifiedCCSpec.C.VolRMW
import VerifiedCCSpec.C.Args
import VerifiedCCSpec.C.Closed
import VerifiedCCSpec.C.Volatile
import VerifiedCCSpec.C.LinkAttrs
import VerifiedCCSpec.C.LinkImages
import VerifiedCCSpec.Target.Kraken
import VerifiedCCSpec.Target.Lift
import VerifiedCCSpec.Target.X64.Kraken
import VerifiedCCSpec.Target.X64.Machine
import VerifiedCCSpec.Target.X64.Link
import VerifiedCCSpec.Target.X64.DynLink
import VerifiedCCSpec.Target.X64.Open
import VerifiedCCSpec.Target.X64.Obj
import VerifiedCCSpec.Target.X64.Event
import VerifiedCCSpec.Target.X64.Abi
import VerifiedCCSpec.Frontend.StmtExpr
import VerifiedCCSpec.Frontend.MemberRoots
import VerifiedCCSpec.Frontend.Slice
import VerifiedCCSpec.Frontend.UnionAdmit
import VerifiedCCSpec.Frontend.Typed
import VerifiedCCSpec.Frontend.Bounds
import VerifiedCCSpec.Frontend.Names
import VerifiedCCSpec.Frontend.Scoped
import VerifiedCCSpec.Frontend.SystemFiles
import VerifiedCCSpec.Frontend.Embed
import VerifiedCCSpec.Compile.Error
import VerifiedCCSpec.Correctness
import VerifiedCCSpec.Target.X64.StackFrontier
import VerifiedCCSpec.Target.X64.LineRows
import VerifiedCCSpec.Hardening
import VerifiedCCSpec.Target.X64.VarLoc
import VerifiedCCSpec.ImageGuarantee

/-!
# The specification

What a reader must check to believe the main theorems (docs/TRUST.md):
the C semantics (`C/`) and its behaviours (`Sem/`), the x86-64 target
model (`Target/X64/`, the first target instance), the intake's acceptance
predicates (`Frontend/`), the object interface the statements mention
(`Target/X64/Obj.lean`, `Compile/Error.lean`) and the statements
themselves (`Correctness.lean`, with the hardening guarantees in
`Hardening.lean` and the image guarantee of a function specification in
`ImageGuarantee.lean`), for an arbitrary compiler. It imports
nothing from the compiler (`VerifiedCC`, `Main`, `Driver`), which
`scripts/spec-imports.sh` checks; it moves to its own repository once it
stabilises (PLAN.md, *Components*).

`Target/X64/VarLoc.lean`, the interpreter of DWARF variable locations,
is a trusted definition that none of the correctness or guarantee
statements uses yet (only its tests do): the claim that will use it is
milestone 11's D2a2.

`Target/X64/LineRows.lean`, the line rows of a compiled unit and the
raw DWARF row lookup over the offsets of its code (no row before the
first one, or at or past the code's end), is a trusted
definition that none of the correctness or guarantee statements uses yet
(only its tests and the driver's line-table check do): the claim that
will use it is milestone 11's D2a2.
-/
