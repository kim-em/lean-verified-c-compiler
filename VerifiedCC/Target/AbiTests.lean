/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Abi
import VerifiedCCSpec.C.AbiDomain

/-!
# Tests of the ABI relation (decision 50, PR B)

Direct tests of `Abi.AbiMatch`, `Abi.AccsMatch` and `C.SigCovered`
(docs/design/ABI-MATCH.md, section 4), against the System V placement the
shared classifier gives. This file imports only those definitions, so a
mutant of them reaches these tests (docs/design/MUTATIONS.md).
-/

namespace VerifiedCC.Target.AbiTests

open VerifiedCC.Target.Abi
open X86Asm.Call (retLocOf)
open VerifiedCC.C (AbiVal Dir SigCovered)

/-- Machine data with the given argument registers, `%rax`, `%rsp`, and
`%xmm0`'s low 64 bits. -/
def md (rdi rsi rax rsp : UInt64) (x0 : BitVec 64 := 0) : MachineData :=
  { regs := { rdi, rsi, rax, rsp }, zmms := { zmm0 := x0.setWidth 512 } }

/-! ## Arguments in registers -/

/-- Two INTEGER arguments are in `%rdi` and `%rsi`. -/
theorem argsAt_two_ints : ArgsAt [.mk 64 5, .mk 32 7] (md 5 7 0 0x1000) 0x1008 := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha => cases hv; cases ha; exact ⟨trivial, by decide⟩
  | 1, hv, ha => cases hv; cases ha; exact ⟨trivial, by decide⟩
  | _ + 2, hv, _ => simp at hv

/-- ... and not swapped. -/
theorem not_argsAt_swapped : ¬ ArgsAt [.mk 64 5, .mk 32 7] (md 7 5 0 0x1000) 0x1008 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  have := (h 0 _ _ rfl rfl).2
  revert this; decide

/-- A `double` argument is in `%xmm0`, not in an INTEGER register. -/
theorem argsAt_double : ArgsAt [.sse 64 0x4000000000000000] (md 0 0 0 0x1000 0x4000000000000000) 0x1008 := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha => cases hv; cases ha; exact ⟨trivial, by decide⟩
  | _ + 1, hv, _ => simp at hv

theorem not_argsAt_double_in_rdi : ¬ ArgsAt [.sse 64 0x4000000000000000] (md 0x4000000000000000 0 0 0x1000) 0x1008 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  have := (h 0 _ _ rfl rfl).2
  revert this; decide

/-! ## Stack arguments and the window -/

/-- Seven `long`s: the seventh is on the stack, at offset 0 from `%rsp` at
the call. -/
theorem seventh_on_stack :
    ((X86Asm.Call.classify ⟨none, List.replicate 7 (.scalar (.int .b8 false)), false⟩).args[6]?.map
      (·.loc)) = some (.stack 0) := by decide

/-- The seventh argument must lie in the stack window: with the window
ending at the return slot's end, no memory can supply it. -/
theorem not_argsAt_outside_window :
    ¬ ArgsAt (List.replicate 7 (.mk 64 0)) (md 0 0 0 0x1000) 0x1008 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  have := (h 6 _ _ rfl rfl).1
  dsimp only [InWindow] at this; revert this; decide

/-! ## `%al` -/

/-- `%al = 0` bounds the vector registers of an all-INTEGER call. -/
theorem alOk_ints : AlOk [.mk 64 5] (md 5 0 0 0x1000) := ⟨_, rfl, by decide, by decide⟩

/-- `%al` must count a `double` argument. -/
theorem not_alOk_double : ¬ AlOk [.sse 64 0] (md 0 0 0 0x1000) := by
  rintro ⟨tys, htys, h, -⟩
  cases htys; revert h; decide

/-- `%al` is at most 8. -/
theorem not_alOk_nine : ¬ AlOk [] (md 0 0 9 0x1000) := by
  rintro ⟨tys, htys, -, h⟩
  cases htys; revert h; decide

/-! ## Results -/

/-- An `__int128` result is in `%rax` (low half) and `%rdx` (high half). -/
theorem retAt_int128 :
    RetAt (some (.mk 128 ((2 : BitVec 128) <<< 64 ||| 1))) { regs := { rax := 1, rdx := 2 } } :=
  ⟨_, rfl, by rw [show retLocOf (some (.scalar (.int128 false))) =
    .regs [⟨.gpr .rax, 0, 8⟩, ⟨.gpr .rdx, 8, 8⟩] from by decide]; decide⟩

theorem not_retAt_int128_swapped :
    ¬ RetAt (some (.mk 128 ((2 : BitVec 128) <<< 64 ||| 1))) { regs := { rax := 2, rdx := 1 } } := by
  rintro ⟨ty, hty, h⟩
  cases hty; rw [show retLocOf (some (.scalar (.int128 false))) =
    .regs [⟨.gpr .rax, 0, 8⟩, ⟨.gpr .rdx, 8, 8⟩] from by decide] at h; revert h; decide

/-- A `double` result is in `%xmm0`, not `%rax`. -/
theorem not_retAt_double_in_rax : ¬ RetAt (some (.sse 64 1)) { regs := { rax := 1 } } := by
  rintro ⟨ty, hty, h⟩
  cases hty
  rw [show retLocOf (some (.scalar .double)) = .regs [⟨.xmm 0, 0, 8⟩] from by decide] at h
  simp [piecesBytes, regVal, valBytes, leBytes] at h
  have := h 0 (by decide)
  simp [zmmZero] at this

/-- An aggregate result has no case. -/
theorem not_retAt_agg : ¬ RetAt (some (.agg [0])) {} := by
  rintro ⟨ty, hty, -⟩; cases hty

/-! ## Calls out -/

/-- A context where `f` is at `0x2000` and `[0x3000, 0x3004)` is a static
volatile object. -/
def X : Ctx := { addr := fun s => if s = "f" then some 0x2000 else none, volRanges := [(0x3000, 0x3004)] }

/-- A call out to `f()`, aligned (`%rsp + 8` a multiple of 16), with the
direction flag clear and `%al = 0`. -/
theorem abiMatch_callOut : AbiMatch X (.extCall "f" []) (.callOut 0x2000 (md 0 0 0 0x1008) 0x2000) :=
  ⟨rfl, ⟨_, rfl, by decide, fun i _ _ hv => by simp at hv⟩, ⟨_, rfl, by decide, by decide⟩, rfl, by decide⟩

/-- A misaligned call out does not match. -/
theorem not_abiMatch_misaligned : ¬ AbiMatch X (.extCall "f" []) (.callOut 0x2000 (md 0 0 0 0x1000) 0x2000) := by
  rintro ⟨-, -, -, -, h⟩; revert h; decide

/-- A call out with the direction flag set does not match. -/
theorem not_abiMatch_df : ¬ AbiMatch X (.extCall "f" []) (.callOut 0x2000 { md 0 0 0 0x1008 with df := true } 0x2000) := by
  rintro ⟨-, -, -, h, -⟩; cases h

/-- A call out to another address does not match `f`. -/
theorem not_abiMatch_callOut_addr : ¬ AbiMatch X (.extCall "f" []) (.callOut 0x2004 (md 0 0 0 0x1008) 0x2000) := by
  rintro ⟨h, -⟩; cases h

/-- A call out whose arguments are not where the psABI puts them does not
match. -/
theorem not_abiMatch_callOut_args : ¬ AbiMatch X (.extCall "f" [.mk 64 5]) (.callOut 0x2000 (md 0 0 0 0x1008) 0x2000) := by
  rintro ⟨-, ⟨tys, htys, -, h⟩, -⟩
  cases htys
  have := (h 0 _ _ rfl rfl).2
  revert this; decide

/-- A call out passing a `double` with `%al = 0` does not match. -/
theorem not_abiMatch_callOut_al :
    ¬ AbiMatch X (.extCall "f" [.sse 64 0]) (.callOut 0x2000 (md 0 0 0 0x1008) 0x2000) := by
  rintro ⟨-, -, ⟨tys, htys, h, -⟩, -⟩
  cases htys; revert h; decide

/-- A call in at `fa` with its argument in `%rdi`. -/
theorem abiMatch_callIn : AbiMatch X (.callIn 0x2000 [.mk 64 5] []) (.callIn 0x2000 (md 5 0 0 0x1000) 0x1008 []) := by
  refine ⟨rfl, rfl, _, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha => cases hv; cases ha; exact ⟨trivial, by decide⟩
  | _ + 1, hv, _ => simp at hv

theorem not_abiMatch_callIn_addr : ¬ AbiMatch X (.callIn 0x2000 [] []) (.callIn 0x2004 (md 0 0 0 0x1000) 0x1008 []) := by
  rintro ⟨h, -⟩; cases h

theorem not_abiMatch_callIn_args : ¬ AbiMatch X (.callIn 0x2000 [.mk 64 5] []) (.callIn 0x2000 (md 0 0 0 0x1000) 0x1008 []) := by
  rintro ⟨-, -, tys, htys, -, h⟩
  cases htys
  have := (h 0 _ _ rfl rfl).2
  revert this; decide

/-- A return from the environment, or out of our code, has its result in
the psABI's registers. -/
theorem not_abiMatch_extRet : ¬ AbiMatch X (.extRet (some (.mk 64 1)) []) (.extRet { regs := { rdx := 1 } } []) := by
  rintro ⟨-, ty, hty, h⟩
  cases hty
  rw [show retLocOf (some (.scalar (.int .b8 false))) = .regs [⟨.gpr .rax, 0, 8⟩] from by decide] at h
  revert h; decide

theorem not_abiMatch_retOut : ¬ AbiMatch X (.retOut (some (.mk 64 1))) (.retOut { regs := { rdx := 1 } }) := by
  rintro ⟨ty, hty, h⟩
  cases hty
  rw [show retLocOf (some (.scalar (.int .b8 false))) = .regs [⟨.gpr .rax, 0, 8⟩] from by decide] at h
  revert h; decide

/-- The closed model's return from `main` is `exit(status)`. -/
theorem abiMatch_mainExit : AbiMatch X (.extCall "exit" [.mk 32 3]) (.mainExit 3) := ⟨rfl, rfl⟩

theorem not_abiMatch_mainExit_status : ¬ AbiMatch X (.extCall "exit" [.mk 32 3]) (.mainExit 4) := by
  rintro ⟨-, h⟩; simp at h

theorem not_abiMatch_mainExit_name : ¬ AbiMatch X (.extCall "f" [.mk 32 3]) (.mainExit 3) := by
  rintro ⟨h, -⟩; simp at h

/-! ## Volatile accesses -/

/-- A write of 4 bytes to the static volatile object is the source's
volatile write of that value. -/
theorem accsMatch_vol : AccsMatch X [.write 0x3000 [1, 0, 0, 0]] [.vol true 0x3000 (.mk 32 1)] :=
  .vol .nil (by decide)

/-- ... and not of another value. -/
theorem not_accsMatch_vol_value : ¬ AccsMatch X [.write 0x3000 [1, 0, 0, 0]] [.vol true 0x3000 (.mk 32 2)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide⟩
  | vol _ hb => revert hb; decide

/-- An access matched by no source event must not touch the static
volatile object ... -/
theorem not_accsMatch_unmatched_vol : ¬ AccsMatch X [.read 0x3002 [0]] [] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide⟩

/-- ... nor straddle its start ... -/
theorem not_accsMatch_unmatched_straddle : ¬ AccsMatch X [.read 0x2fff [0, 0]] [] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide⟩

/-- ... and a read is not a volatile write ... -/
theorem not_accsMatch_kind : ¬ AccsMatch X [.read 0x3000 [1, 0, 0, 0]] [.vol true 0x3000 (.mk 32 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide⟩

/-- ... but may touch anything else. -/
theorem accsMatch_unmatched_other : AccsMatch X [.read 0x3004 [0]] [] := by
  refine .skip ?_ .nil
  rintro ⟨r, hr, -, h1, h2⟩
  simp [X] at hr; subst hr; simp [Access.addr] at h1 h2

/-- A block of two volatile events is one instruction's read and write,
in order. -/
theorem evMatch_rmw :
    EvMatch X (.mem [.read 0x3000 [1, 0, 0, 0], .write 0x3000 [2, 0, 0, 0]])
      [.vol false 0x3000 (.mk 32 1), .vol true 0x3000 (.mk 32 2)] :=
  .mem (.vol (.vol .nil (by decide)) (by decide))

/-! ## The domain -/

open CFrontend.Ast in
/-- `int printf(const char *, ...)`. -/
def printfTy : CFrontend.Ast.FunType :=
  .mk (.ofType (.int .int)) [.ofType (.pointer (.ofType (.int .char)))] true true

/-- A variadic call out is covered, and a call in through the same type is
not. -/
theorem sigCovered_printf_out : SigCovered .outbound CFrontend.Target.x86_64_linux #[] printfTy = true := by decide
theorem not_sigCovered_printf_in : SigCovered .inbound CFrontend.Target.x86_64_linux #[] printfTy = false := by decide

open CFrontend.Ast in
/-- `int f(long double)` and `struct s f(void)` are not covered. -/
theorem not_sigCovered_longDouble :
    SigCovered .outbound CFrontend.Target.x86_64_linux #[]
      (.mk (.ofType (.int .int)) [.ofType (.float .longDouble)] false true) = false := by decide

open CFrontend.Ast in
theorem not_sigCovered_struct_ret :
    SigCovered .outbound CFrontend.Target.x86_64_linux #[] (.mk (.ofType (.composite 0)) [] false true) = false := by
  decide

/-- The composites of a program declaring `__va_list_tag`. -/
def vaCs : Array CFrontend.Ast.Composite :=
  #[{ tag := some "__va_list_tag", isUnion := false, members := #[], size := 24, align := 8, complete := true,
      hasFlexibleArray := false, packed := false }]

open CFrontend.Ast in
/-- `void vf(va_list)`: a call out may pass a `va_list`, a call in may not. -/
def vfTy : FunType := .mk (.ofType .void) [.ofType (.pointer (.ofType (.composite 0)))] false true

theorem sigCovered_vaList_out : SigCovered .outbound CFrontend.Target.x86_64_linux vaCs vfTy = true := by decide
theorem not_sigCovered_vaList_in : SigCovered .inbound CFrontend.Target.x86_64_linux vaCs vfTy = false := by decide

end VerifiedCC.Target.AbiTests
