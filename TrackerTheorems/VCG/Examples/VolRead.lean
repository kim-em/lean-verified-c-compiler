/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.VolRead

/-!
# A volatile integer global as a test

Regressions for `VCG/VolRead.lean`, the expressions as the frontend gives
them: nauty's `if (nauty_kill_request) return NAUTY_KILLED;` (nauty.c:640,
751), a read of a `volatile int` global as the whole condition, and
`while (v)`. The value read is 0 in the first, the `else` branch taken;
nonzero in the second, the body run, each after the trace with the read's
event. The invariant is one of the trace only (`IKeep.trace`) that accepts
the event.
-/

namespace VerifiedCC.Logic.VCG.Examples.VolReadEx

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

abbrev intT : QualType := .mk (.int .int) {} none
abbrev vintT : QualType := .mk (.int .int) { volatile := true } none

/-- The read of the `volatile int` global `g`. -/
abbrev rdV (g : String) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.global g none)) vintT .lvalue default) false false []) intT .rvalue default

theorem access_vint {L : Linked} (hT : L.target = .x86_64_linux) (es : Array EnumInfo) :
    accessOf L.target es vintT = some (.int 4 true, 4) := by rw [hT]; rfl

theorem size_int {L : Linked} (hT : L.target = .x86_64_linux) : scalarSize L.target #[] (.int .int) = some 4 := by
  rw [hT]; rfl

section
variable {L : Linked} {E : EnvSpec} {W Q : State × List Event → Prop} {log : List Event}
  {A : Act} {M : Mem} {k : Cont} {stk : List Frame} {t e body : Stmt}

/-- **`if (nauty_kill_request) t else e`** with the flag 0: the `else`
branch, after the event. -/
example (hT : L.target = .x86_64_linux) (P : List Event → Prop) {b : BlockId} {blk : Block} {ad : Nat}
    (hres : L.resolve A.unit "nauty_kill_request" = some b) (hcell : vcellVal M b 0 4 true 4 = some 0)
    (hblk : M.blocks b = some blk) (hadr : blk.addr = some ad) (hP : P log) (hPe : P (log ++ [volEv ad 4 0]))
    (hf : Reach (openLTS L E) (fun c => P c.2) W Q (.stmt e k A (recordEv stk (volEv ad 4 0)) M, log ++ [volEv ad 4 0])) :
    Reach (openLTS L E) (fun c => P c.2) W Q (.stmt (.ite (rdV "nauty_kill_request") t e) k A stk M, log) :=
  reach_iteVol (IKeep.trace P (fun _ => False)) (ik := .int) rfl rfl (access_vint hT _) (by simpa [refBlock] using hres)
    hcell hblk hadr (size_int hT) hP (fun _ _ _ _ _ => hPe) (fun h => absurd rfl h) fun _ _ => hf

/-- **`while (v) body`** with `v` holding 1: the body, after the event. -/
example (hT : L.target = .x86_64_linux) (P : List Event → Prop) {b : BlockId} {blk : Block} {ad : Nat}
    (hres : L.resolve A.unit "v" = some b) (hcell : vcellVal M b 0 4 true 4 = some 1)
    (hblk : M.blocks b = some blk) (hadr : blk.addr = some ad) (hP : P log) (hPe : P (log ++ [volEv ad 4 1]))
    (ht : Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt body (.loopWhile (rdV "v") body k) A (recordEv stk (volEv ad 4 1)) M, log ++ [volEv ad 4 1])) :
    Reach (openLTS L E) (fun c => P c.2) W Q (.stmt (.while (rdV "v") body) k A stk M, log) :=
  reach_whileVol (IKeep.trace P (fun _ => False)) (ik := .int) rfl rfl (access_vint hT _) (by simpa [refBlock] using hres)
    hcell hblk hadr (size_int hT) hP (fun _ _ _ _ _ => hPe) (fun _ _ => ht) fun h => absurd h (by decide)

end

end VerifiedCC.Logic.VCG.Examples.VolReadEx
