/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Examples.NautyConds

/-!
Conditional exact-memory fixtures of the PR3d rules at nauty's
recorded tests (`NautyConds.lean`):

* `exact422`, `exact284`: the engine (`reach_iteAsgV`) at naugraph.c:422
  and nautil.c:284, the continuation in the exact memory after the
  store (`storeMem`, `setMem`), where the stored cell reads back the
  value stored.
* `shared284`: `reach_vcg_iteAsgLtS` at nautil.c:284 with `orbits`'s block
  shared, the `else` branch and the store's offset and value forced.
* `refine269_ne`, `refine269_eq`: `reach_vcg_iteRdAsgCmp` at naugraph.c:269
  (`reach_refine`), `set1`, `set2` at the last words of two-word arrays:
  old words 3 and 5 (`x = 1`, the `then` branch) and 2 and 5 (`x = 0`, the
  `else` branch), both pointers moved to byte 16, one past the two words
  `IntsAt` fixes (the blocks' extent is not fixed, so nothing here says
  byte 16 is the end of the block).
* `refineLimit`, `refineLimit2` (both from `refineLimitAt`):
  `reach_vcg_iteRdAsgCmp` with `R` reading a local `limit` none of the
  stores writes: `v = limit = 1`, the `else` branch; `limit = 2`, the
  `then` branch.
-/

namespace VerifiedCC.Logic.VCG.Examples.NautyExact

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run
open NautyConds

/-! ### The engine at naugraph.c:422 and nautil.c:284 -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {sx sw sg sl si so : Slot} {bg bl bo : BlockId}

/-- **naugraph.c:422 at the engine**, `reach422_ne`'s cells: the `then`
branch, in `storeMem M sx.b 8 4`, where `x`'s cell reads 4. -/
theorem exact422 (hIK : IKeep I K) (hT : L.target = .x86_64_linux) (hF : Fr L m₀ A S M)
    (hlx : look S "x" = some sx) (hlayx : sx.lay = .int 8 false 8)
    (hlw : look S "workset0" = some sw) (hlayw : sw.lay = .int 8 false 8) (hvw : sw.v = .int 5)
    (hlg : look S "g" = some sg) (hlayg : sg.lay = .ptr) (hvg : sg.v = .ptr (.blk bg 0 .whole))
    (hll : look S "lab" = some sl) (hlayl : sl.lay = .ptr) (hvl : sl.v = .ptr (.blk bl 0 .whole))
    (hli : look S "i" = some si) (hlayi : si.lay = .int 4 true 4) (hvi : si.v = .int 1)
    (hlox : LayOK L A tSW (.int 8 false 8)) (hlow : LayOK L A tSt (.int 8 false 8)) (hlog : LayOK L A tGP .ptr)
    (hlol : LayOK L A tIP .ptr) (hloi : LayOK L A tI (.int 4 true 4))
    (hG : IntsAt M bg 0 8 false 3 (fun j => if j = 2 then 4 else 1))
    (hL : IntsAt M bl 0 4 true 3 (fun j => if j = 1 then 2 else 0))
    (hK : ∀ b, K b → b < m₀.next) {tS eS : Stmt}
    (hI : I (.stmt (.ite cond422 tS eS) k A stk M, log))
    (h : I (.stmt tS k A stk (storeMem M sx.b 8 4), log) → cellValAt (storeMem M sx.b 8 4) sx.b 0 8 false 8 = some 4 →
      Reach (openLTS L E) I W Q (.stmt tS k A stk (storeMem M sx.b 8 4), log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite cond422 tS eS) k A stk M, log) := by
  have hv : pureVal ⟨L, A⟩ M rhs422 = some 4 := by c_val
  have ha := hF.asg hlx hlayx hlox hv (l := ng 422 22 12058)
  let J : ACmp := ⟨.mk (.var (.local "x")) tSW .lvalue (ng 422 22 12058), rhs422, tUL, .rvalue, ng 422 24 12060,
    .ne, .unsigned 64, zero422, false, tI, .rvalue, ng 422 48 12084, sx.b, asgPend sx.b 8 4, storeMem M sx.b 8 4, 4, 0⟩
  have hS : J.OK L A M := { asg := Asg.asgOK ha, kc := rfl, rv := by c_val, agR := va_zero, avR := la_zero }
  have e : (if cmpRes .ne 4 0 ≠ 0 then tS else eS) = tS := by simp [cmpRes, cmpNum]
  exact reach_iteAsgV (S := J) hIK hS (hF.notK hK hlx) hI fun hI' => by
    simp only [J, ACmp.z, e] at hI' ⊢
    exact h hI' (cellValAt_storeMem_eq ha.cell.readAt rfl)

/-- **nautil.c:284 at the engine**, `reach284`'s cells: the `else` branch,
in `setMem M bo 8 bs` for the 4 bytes of `0`, where `orbits[2]` reads 0. -/
theorem exact284 (hIK : IKeep I K) (hF : Fr L m₀ A S M)
    (hlo : look S "orbits" = some so) (hlayo : so.lay = .ptr) (hvo : so.v = .ptr (.blk bo 0 .whole))
    (hli : look S "i" = some si) (hlayi : si.lay = .int 4 true 4) (hvi : si.v = .int 2)
    (hloo : LayOK L A tIP .ptr) (hloi : LayOK L A tI (.int 4 true 4))
    (hO : IntsAt M bo 0 4 true 3 (fun j => if j = 2 then 1 else if j = 0 then 2 else 0)) (hs : SlotAt M bo 8 4 4)
    (hvf : volFree ⟨L, A⟩ lhs284 = true) (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4))
    (hb : bo < m₀.next) (hKb : ¬ K bo) {tS eS : Stmt} (hI : I (.stmt (.ite cond284 tS eS) k A stk M, log))
    (h : I (.stmt eS k A stk (VerifiedCC.Logic.setMem M bo 8 ((bytesOfInt 4 0).map VerifiedCC.C.AByte.int)), log) →
      cellValAt (VerifiedCC.Logic.setMem M bo 8 ((bytesOfInt 4 0).map VerifiedCC.C.AByte.int)) bo 8 4 true 4 = some 0 →
      Reach (openLTS L E) I W Q
        (.stmt eS k A stk (VerifiedCC.Logic.setMem M bo 8 ((bytesOfInt 4 0).map VerifiedCC.C.AByte.int)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite cond284 tS eS) k A stk M, log) := by
  have hv : pureVal ⟨L, A⟩ M rhs284 = some 0 := by c_val
  have hi : pureVal ⟨L, A⟩ M (rd "i" tI (nu 284 21 4041)) = some 2 := by c_val
  have hp := hF.ptrVal hlo hlayo hvo hloo (l₁ := nu 284 14 4034) (l₂ := nu 284 14 4034) (f₁ := false) (f₂ := false)
    (rp := []) (c := .rvalue) (t' := tIP)
  obtain ⟨-, ⟨blk, hbk, hal, hobj, hsz⟩, -⟩ := hO
  have hl : locVal ⟨L, A⟩ M lhs284 = some (.blk bo 8 .whole) := by
    rw [locVal_deref]
    exact ptrVal_ptrAdd (sz := 4) hp hi hbk hal hobj (by omega) (by decide)
      (by push_cast; exact_mod_cast (show 8 ≤ blk.size by omega))
  have hne : si.b ≠ bo := by have := hF.slot_ge (lookL_mem hli).1; bomega
  have ha := asgL_int hl hvf rfl hacc hs hv
  let J : ACmp := ⟨lhs284, rhs284, tI, .rvalue, nu 284 24 4044, .eq, .signed 32, rd "i" tI (nu 284 48 4068), false, tI,
    .rvalue, nu 284 45 4065, bo, asgLPend bo 8 ((bytesOfInt 4 0).map VerifiedCC.C.AByte.int),
    VerifiedCC.Logic.setMem M bo 8 ((bytesOfInt 4 0).map VerifiedCC.C.AByte.int), 0, 2⟩
  have hS : J.OK L A M :=
    { asg := AsgL.asgOK ha, kc := rfl, rv := by c_val, agR := va_rd hF hli hne, avR := la_rd hF hli hne }
  have e : (if cmpRes .eq 0 2 ≠ 0 then tS else eS) = eS := by simp [cmpRes, cmpNum]
  exact reach_iteAsgV (S := J) hIK hS hKb hI fun hI' => by
    simp only [J, ACmp.z, e] at hI' ⊢
    exact h hI' (cellValAt_setMem_self hs.readAt 0)

/-- **nautil.c:284 with `orbits`'s block shared** (`reach_vcg_iteAsgLtS`,
the store's `StoreOK` by `StoreOK.ints`), `reach284`'s cells: the frame
after the 4 bytes of `0` stored at byte 8, the `else` branch, and the
protected blocks' bound. -/
theorem shared284 (hIK : IKeep I K) {heap : Bool} (hF : FrB heap L m₀ A S M)
    (hlo : look S "orbits" = some so) (hlayo : so.lay = .ptr) (hvo : so.v = .ptr (.blk bo 0 .whole))
    (hli : look S "i" = some si) (hlayi : si.lay = .int 4 true 4) (hvi : si.v = .int 2)
    (hloo : LayOK L A tIP .ptr) (hloi : LayOK L A tI (.int 4 true 4))
    (hO : IntsAt M bo 0 4 true 3 (fun j => if j = 2 then 1 else if j = 0 then 2 else 0)) (hs : SlotAt M bo 8 4 4)
    {blk₀ : Block} (hshd : M.blocks bo = some blk₀ ∧ blk₀.shared = true)
    (hvf : volFree ⟨L, A⟩ lhs284 = true) (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4))
    (hb : bo < m₀.next) (hKb : ¬ K bo) (hK : ∀ b, K b → b < m₀.next) {tS eS : Stmt}
    (hI : I (.stmt (.ite cond284 tS eS) k A stk M, log))
    (h : ∀ M', FrB heap L (VerifiedCC.Logic.setMem m₀ bo 8 ((bytesOfInt 4 0).map VerifiedCC.C.AByte.int)) A S M' →
      (∀ b', K b' → b' < m₀.next) → I (.stmt eS k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt eS k A stk M', log)) :
    ¬ (∀ blk, M.blocks bo = some blk → blk.shared = false) ∧
      Reach (openLTS L E) I W Q (.stmt (.ite cond284 tS eS) k A stk M, log) := by
  refine ⟨fun hu => by simpa [hshd.2] using hu _ hshd.1, ?_⟩
  have hv : pureVal ⟨L, A⟩ M rhs284 = some 0 := by c_val
  have hi : pureVal ⟨L, A⟩ M (rd "i" tI (nu 284 21 4041)) = some 2 := by c_val
  have hp := hF.ptrVal hlo hlayo hvo hloo (l₁ := nu 284 14 4034) (l₂ := nu 284 14 4034) (f₁ := false) (f₂ := false)
    (rp := []) (c := .rvalue) (t' := tIP)
  obtain ⟨-, ⟨blk, hbk, hal, hobj, hsz⟩, -⟩ := hO
  have hl : locVal ⟨L, A⟩ M lhs284 = some (.blk bo 8 .whole) := by
    rw [locVal_deref]
    exact ptrVal_ptrAdd (sz := 4) hp hi hbk hal hobj (by omega) (by decide)
      (by push_cast; exact_mod_cast (show 8 ≤ blk.size by omega))
  have hne : si.b ≠ bo := by have := hF.slot_ge (lookL_mem hli).1; bomega
  have e : (if cmpRes .eq 0 2 ≠ 0 then tS else eS) = eS := by simp [cmpRes, cmpNum]
  exact reach_vcg_iteAsgLtS (y := 2) hIK hF (asgL_int hl hvf rfl hacc hs hv) hb StoreOK.ints (by decide) (by c_val)
    (va_rd hF hli hne) (la_rd hF hli hne) hKb hK hI fun M' hF' hK' hI' => by
      rw [e] at hI' ⊢; exact h M' hF' (by simpa using hK') hI'

end

/-! ### naugraph.c:269 at concrete words -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {s₁ s₂ sx : Slot}
  {b₁ b₂ : BlockId}

/-- The facts at word 1 (byte 8) of two `unsigned long` words from byte 0
holding `w` there: it reads `w`, and the pointer moves to byte 16. -/
theorem lastWord {f : Nat → Int} {w : Int} {b : BlockId} (h : IntsAt M b 0 8 false 2 f) (hw : f 1 = w) :
    cellValAt M b 8 8 false 8 = some w ∧ addPtr M (.blk b 8 .whole) (incBy true 8) = some (.blk b (8 + 8) .whole) := by
  refine ⟨by simpa [hw] using h.val 1 (by decide), ?_⟩
  have := (h.shift (j := 1) (by decide)).addPtr (y := 1) (by decide) (by decide) .whole
  simpa [incBy] using this

/-- **naugraph.c:269, the words 3 and 5**: `set1`, `set2` at the last
words (byte 8) of two-word arrays holding 3 and 5; `x = 3 & 5 = 1`, the
`then` branch, both pointers moved to byte 16, one past the two words
`IntsAt` fixes. -/
theorem refine269_ne (hIK : IKeep I K) (hT : L.target = .x86_64_linux) (hF : Fr L m₀ A Sc M)
    (hl₁ : look Sc "set1" = some s₁) (hl₂ : look Sc "set2" = some s₂) (hlx : look Sc "x" = some sx)
    (hlay₁ : s₁.lay = .ptr) (hlay₂ : s₂.lay = .ptr) (hlayx : sx.lay = .int 8 false 8)
    (hlo₁ : LayOK L A tSetP .ptr) (hlox : LayOK L A tSW (.int 8 false 8))
    (hv₁ : s₁.v = .ptr (.blk b₁ 8 .whole)) (hv₂ : s₂.v = .ptr (.blk b₂ 8 .whole))
    (hb₁ : b₁ < m₀.next) (hb₂ : b₂ < m₀.next)
    (hA₁ : IntsAt M b₁ 0 8 false 2 (fun j => if j = 1 then 3 else 7))
    (hA₂ : IntsAt M b₂ 0 8 false 2 (fun j => if j = 1 then 5 else 6))
    (hvf₁ : volFree ⟨L, A⟩ (RdAsgCmpEx.rd "set1" tSetP l269.r₁ s₁ b₁ 8 3).Lx = true)
    (hvf₂ : volFree ⟨L, A⟩ (RdAsgCmpEx.rd "set2" tSetP l269.r₂ s₂ b₂ 8 5).Lx = true)
    (hacc : accessOf L.target (L.enums A.unit) RdAsgCmpEx.tSet = some (.int 8 false, 8))
    (hK : ∀ b, K b → b < m₀.next) {c : Ast.Expr} {tS eS : Stmt}
    (hc : (c, tS, eS) ∈ itesAt TrackerTheorems.NautyCanon.naugraph "refine" 269)
    (hI : I (.stmt (.ite c tS eS) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd (upd (upd Sc "set1" (.ptr (.blk b₁ 16 .whole))) "set2" (.ptr (.blk b₂ 16 .whole)))
        "x" (.int 1)) M' → I (.stmt tS k A stk M', log) → Reach (openLTS L E) I W Q (.stmt tS k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite c tS eS) k A stk M, log) := by
  obtain ⟨hc₁, hadd₁⟩ := lastWord hA₁ rfl
  obtain ⟨hc₂, hadd₂⟩ := lastWord hA₂ rfl
  have e : (if (1 : Int) ≠ 0 then tS else eS) = tS := by simp
  exact reach_refine (v := 1) hIK hT conds269 hF hl₁ hl₂ hlx hlay₁ hlay₂ hlayx hlo₁ hlox hv₁ hv₂ (.inl hb₁) hb₂ hc₁ hc₂ hadd₁ hadd₂
    hvf₁ hvf₂ hacc (by decide) (by decide) hK hc hI fun M' hF' _ hI' => by rw [e] at hI' ⊢; exact h M' hF' hI'

/-- **The words 2 and 5**: `x = 2 & 5 = 0`, the `else` branch, both
pointers moved to byte 16. -/
theorem refine269_eq (hIK : IKeep I K) (hT : L.target = .x86_64_linux) (hF : Fr L m₀ A Sc M)
    (hl₁ : look Sc "set1" = some s₁) (hl₂ : look Sc "set2" = some s₂) (hlx : look Sc "x" = some sx)
    (hlay₁ : s₁.lay = .ptr) (hlay₂ : s₂.lay = .ptr) (hlayx : sx.lay = .int 8 false 8)
    (hlo₁ : LayOK L A tSetP .ptr) (hlox : LayOK L A tSW (.int 8 false 8))
    (hv₁ : s₁.v = .ptr (.blk b₁ 8 .whole)) (hv₂ : s₂.v = .ptr (.blk b₂ 8 .whole))
    (hb₁ : b₁ < m₀.next) (hb₂ : b₂ < m₀.next)
    (hA₁ : IntsAt M b₁ 0 8 false 2 (fun j => if j = 1 then 2 else 7))
    (hA₂ : IntsAt M b₂ 0 8 false 2 (fun j => if j = 1 then 5 else 6))
    (hvf₁ : volFree ⟨L, A⟩ (RdAsgCmpEx.rd "set1" tSetP l269.r₁ s₁ b₁ 8 2).Lx = true)
    (hvf₂ : volFree ⟨L, A⟩ (RdAsgCmpEx.rd "set2" tSetP l269.r₂ s₂ b₂ 8 5).Lx = true)
    (hacc : accessOf L.target (L.enums A.unit) RdAsgCmpEx.tSet = some (.int 8 false, 8))
    (hK : ∀ b, K b → b < m₀.next) {c : Ast.Expr} {tS eS : Stmt}
    (hc : (c, tS, eS) ∈ itesAt TrackerTheorems.NautyCanon.naugraph "refine" 269)
    (hI : I (.stmt (.ite c tS eS) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd (upd (upd Sc "set1" (.ptr (.blk b₁ 16 .whole))) "set2" (.ptr (.blk b₂ 16 .whole)))
        "x" (.int 0)) M' → I (.stmt eS k A stk M', log) → Reach (openLTS L E) I W Q (.stmt eS k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite c tS eS) k A stk M, log) := by
  obtain ⟨hc₁, hadd₁⟩ := lastWord hA₁ rfl
  obtain ⟨hc₂, hadd₂⟩ := lastWord hA₂ rfl
  have e : (if (0 : Int) ≠ 0 then tS else eS) = eS := by simp
  exact reach_refine (v := 0) hIK hT conds269 hF hl₁ hl₂ hlx hlay₁ hlay₂ hlayx hlo₁ hlox hv₁ hv₂ (.inl hb₁) hb₂ hc₁ hc₂ hadd₁ hadd₂
    hvf₁ hvf₂ hacc (by decide) (by decide) hK hc hI fun M' hF' _ hI' => by rw [e] at hI' ⊢; exact h M' hF' hI'

end

/-! ### The full rule with an `R` that reads -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {s₁ s₂ sx sl : Slot}
  {b₁ b₂ : BlockId}

/-- naugraph.c:269's tree with `R` the `unsigned long` local `limit`, read:
`(x = ((*set1++) & (*set2++))) != limit`. -/
abbrev condL (l : RdAsgCmpEx.Pos) (lr : SrcPos) : Ast.Expr :=
  .mk (.cmp .ne (.unsigned 64) (.mk (.assign (.mk (.var (.local "x")) tSW .lvalue l.x)
      (.mk (.arith .bitAnd (.unsigned 64) (RdAsgCmpEx.rdInc "set1" tSetP l.r₁) (RdAsgCmpEx.rdInc "set2" tSetP l.r₂) false) tUL .rvalue l.b))
      tUL .rvalue l.a)
    (NautyConds.rd "limit" tUL lr) false) tI .rvalue l.e

/-- **`reach_vcg_iteRdAsgCmp` with `R` reading `limit`** (a local none of
the three stores writes, holding `y`), the words 3 and 5 at the last
elements: `x = 1`, compared with `y`, `x` 1 and both pointers moved to
byte 16. -/
theorem refineLimitAt {y : Int} (hIK : IKeep I K) (hF : Fr L m₀ A Sc M) {l : RdAsgCmpEx.Pos}
    {lr : SrcPos} (hl₁ : look Sc "set1" = some s₁) (hl₂ : look Sc "set2" = some s₂)
    (hlx : look Sc "x" = some sx) (hll : look Sc "limit" = some sl)
    (hlay₁ : s₁.lay = .ptr) (hlay₂ : s₂.lay = .ptr) (hlayx : sx.lay = .int 8 false 8)
    (hlayl : sl.lay = .int 8 false 8) (hvl : sl.v = .int y)
    (hlo₁ : LayOK L A tSetP .ptr) (hlox : LayOK L A tSW (.int 8 false 8)) (hlol : LayOK L A tUL (.int 8 false 8))
    (hv₁ : s₁.v = .ptr (.blk b₁ 8 .whole)) (hv₂ : s₂.v = .ptr (.blk b₂ 8 .whole))
    (hb₁ : b₁ < m₀.next) (hb₂ : b₂ < m₀.next)
    (hA₁ : IntsAt M b₁ 0 8 false 2 (fun j => if j = 1 then 3 else 7))
    (hA₂ : IntsAt M b₂ 0 8 false 2 (fun j => if j = 1 then 5 else 6))
    (hvf₁ : volFree ⟨L, A⟩ (RdAsgCmpEx.rd "set1" tSetP l.r₁ s₁ b₁ 8 3).Lx = true)
    (hvf₂ : volFree ⟨L, A⟩ (RdAsgCmpEx.rd "set2" tSetP l.r₂ s₂ b₂ 8 5).Lx = true)
    (hacc : accessOf L.target (L.enums A.unit) RdAsgCmpEx.tSet = some (.int 8 false, 8))
    (hK : ∀ b, K b → b < m₀.next) {tS eS : Stmt}
    (hI : I (.stmt (.ite (condL l lr) tS eS) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd (upd (upd Sc "set1" (.ptr (.blk b₁ 16 .whole))) "set2" (.ptr (.blk b₂ 16 .whole)))
        "x" (.int 1)) M' → I (.stmt (if cmpRes .ne 1 y ≠ 0 then tS else eS) k A stk M', log) →
        Reach (openLTS L E) I W Q (.stmt (if cmpRes .ne 1 y ≠ 0 then tS else eS) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (condL l lr) tS eS) k A stk M, log) := by
  obtain ⟨hc₁, hadd₁⟩ := lastWord hA₁ rfl
  obtain ⟨hc₂, hadd₂⟩ := lastWord hA₂ rfl
  let R₁ := RdAsgCmpEx.rd "set1" tSetP l.r₁ s₁ b₁ 8 3
  let R₂ := RdAsgCmpEx.rd "set2" tSetP l.r₂ s₂ b₂ 8 5
  have gx := hF.slot_ge (lookL_mem hlx).1
  have g₁ := hF.slot_ge (lookL_mem hl₁).1
  have g₂ := hF.slot_ge (lookL_mem hl₂).1
  have hok : ∀ {x : String} {s : Slot} {b o : Nat} {c : Int} {lr : RdAsgCmpEx.RPos}, look Sc x = some s → b < m₀.next →
      volFree ⟨L, A⟩ (RdAsgCmpEx.rd x tSetP lr s b o c).Lx = true → (RdAsgCmpEx.rd x tSetP lr s b o c).OK L A := by
    intro x s b o c lr hl hb hvf
    have g := hF.slot_ge (lookL_mem hl).1
    exact {
      var := hF.prdVar hl hlo₁ rfl lr.v
      ne := show b ≠ s.b by bomega
      vol := hvf
      tvol := rfl
      tint := ⟨_, rfl⟩
      acc := hacc }
  have hbl : VerifiedCC.Logic.refBlock ⟨L, A⟩ (.local "limit") = some sl.b := by
    obtain ⟨hs, he⟩ := lookL_mem hll
    have := (hF.base.slots sl (by simpa [flat] using hs)).loc
    rwa [he] at this
  have n₁ : sl.b ≠ s₁.b := hF.b_ne hl₁ hll (by decide)
  have n₂ : sl.b ≠ s₂.b := hF.b_ne hl₂ hll (by decide)
  have nx : sl.b ≠ sx.b := hF.b_ne hlx hll (by decide)
  let J : RAC := {
    S₁ := R₁, S₂ := R₂, ob := .bitAnd, kb := .unsigned 64, feB := false, tyB := tUL
    catB := .rvalue, locB := l.b, lhs := .mk (.var (.local "x")) tSW .lvalue l.x, tyA := tUL, catA := .rvalue
    locA := l.a, o := .ne, kc := .unsigned 64, R := NautyConds.rd "limit" tUL lr, ty := tI, cat := .rvalue, loc := l.e
    bx := sx.b, nx := 8, sx := false, alx := 8, v := 1, y := y
    fe' := false }
  refine reach_vcg_iteRdAsgCmp (S := J) hIK hF hl₁ hl₂ hlx (by decide) (by decide) (by decide) hlay₁ hlay₂ hlayx
    hlox rfl rfl rfl rfl rfl (hok hl₁ hb₁ hvf₁) (hok hl₂ hb₂ hvf₂) rfl rfl rfl rfl hv₁ hv₂ hc₁ hc₂
    (PRd.Src.of_addPtr rfl hadd₁ rfl rfl) (PRd.Src.of_addPtr rfl hadd₂ rfl rfl)
    (show b₁ ≠ s₂.b by bomega) (show b₂ ≠ s₁.b by bomega) (show b₁ ≠ sx.b by bomega)
    (show b₂ ≠ sx.b by bomega) ⟨false, 64, rfl, show intArith .bitAnd false 64 3 5 = some 1 by decide⟩
    (show wrapInt false 8 1 = 1 by decide) rfl (by c_val)
    (fun _ _ _ => allSub_conv (va_rdVar hbl (RAC.ap_blocks_ne n₁ n₂ nx)) (allSub_var va_var))
    (NautyConds.la_rd hF hll n₁) (NautyConds.la_rd hF hll n₂) (NautyConds.la_rd hF hll nx) hK hI fun M' hF' _ _ _ hI' => ?_
  rw [RAC.mC_blk rfl rfl] at hF'
  simp only [J, RAC.z] at hI' hF' ⊢
  exact h M' hF' hI'

/-- **`limit` holding 1**: `x = 1 = limit`, so the `else` branch. -/
theorem refineLimit (hIK : IKeep I K) (hF : Fr L m₀ A Sc M) {l : RdAsgCmpEx.Pos}
    {lr : SrcPos} (hl₁ : look Sc "set1" = some s₁) (hl₂ : look Sc "set2" = some s₂)
    (hlx : look Sc "x" = some sx) (hll : look Sc "limit" = some sl)
    (hlay₁ : s₁.lay = .ptr) (hlay₂ : s₂.lay = .ptr) (hlayx : sx.lay = .int 8 false 8)
    (hlayl : sl.lay = .int 8 false 8) (hvl : sl.v = .int 1)
    (hlo₁ : LayOK L A tSetP .ptr) (hlox : LayOK L A tSW (.int 8 false 8)) (hlol : LayOK L A tUL (.int 8 false 8))
    (hv₁ : s₁.v = .ptr (.blk b₁ 8 .whole)) (hv₂ : s₂.v = .ptr (.blk b₂ 8 .whole))
    (hb₁ : b₁ < m₀.next) (hb₂ : b₂ < m₀.next)
    (hA₁ : IntsAt M b₁ 0 8 false 2 (fun j => if j = 1 then 3 else 7))
    (hA₂ : IntsAt M b₂ 0 8 false 2 (fun j => if j = 1 then 5 else 6))
    (hvf₁ : volFree ⟨L, A⟩ (RdAsgCmpEx.rd "set1" tSetP l.r₁ s₁ b₁ 8 3).Lx = true)
    (hvf₂ : volFree ⟨L, A⟩ (RdAsgCmpEx.rd "set2" tSetP l.r₂ s₂ b₂ 8 5).Lx = true)
    (hacc : accessOf L.target (L.enums A.unit) RdAsgCmpEx.tSet = some (.int 8 false, 8))
    (hK : ∀ b, K b → b < m₀.next) {tS eS : Stmt}
    (hI : I (.stmt (.ite (condL l lr) tS eS) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd (upd (upd Sc "set1" (.ptr (.blk b₁ 16 .whole))) "set2" (.ptr (.blk b₂ 16 .whole)))
        "x" (.int 1)) M' → I (.stmt eS k A stk M', log) → Reach (openLTS L E) I W Q (.stmt eS k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (condL l lr) tS eS) k A stk M, log) := by
  have e : (if cmpRes .ne 1 1 ≠ 0 then tS else eS) = eS := by simp [cmpRes, cmpNum]
  exact refineLimitAt hIK hF hl₁ hl₂ hlx hll hlay₁ hlay₂ hlayx hlayl hvl hlo₁ hlox hlol hv₁ hv₂ hb₁ hb₂ hA₁ hA₂
    hvf₁ hvf₂ hacc hK hI fun M' hF' hI' => by rw [e] at hI' ⊢; exact h M' hF' hI'

/-- **`limit` holding 2**: `x = 1 ≠ limit`, so the `then` branch, the
same inputs and stores (a loaded `limit`, not the assignment's value,
is compared). -/
theorem refineLimit2 (hIK : IKeep I K) (hF : Fr L m₀ A Sc M) {l : RdAsgCmpEx.Pos}
    {lr : SrcPos} (hl₁ : look Sc "set1" = some s₁) (hl₂ : look Sc "set2" = some s₂)
    (hlx : look Sc "x" = some sx) (hll : look Sc "limit" = some sl)
    (hlay₁ : s₁.lay = .ptr) (hlay₂ : s₂.lay = .ptr) (hlayx : sx.lay = .int 8 false 8)
    (hlayl : sl.lay = .int 8 false 8) (hvl : sl.v = .int 2)
    (hlo₁ : LayOK L A tSetP .ptr) (hlox : LayOK L A tSW (.int 8 false 8)) (hlol : LayOK L A tUL (.int 8 false 8))
    (hv₁ : s₁.v = .ptr (.blk b₁ 8 .whole)) (hv₂ : s₂.v = .ptr (.blk b₂ 8 .whole))
    (hb₁ : b₁ < m₀.next) (hb₂ : b₂ < m₀.next)
    (hA₁ : IntsAt M b₁ 0 8 false 2 (fun j => if j = 1 then 3 else 7))
    (hA₂ : IntsAt M b₂ 0 8 false 2 (fun j => if j = 1 then 5 else 6))
    (hvf₁ : volFree ⟨L, A⟩ (RdAsgCmpEx.rd "set1" tSetP l.r₁ s₁ b₁ 8 3).Lx = true)
    (hvf₂ : volFree ⟨L, A⟩ (RdAsgCmpEx.rd "set2" tSetP l.r₂ s₂ b₂ 8 5).Lx = true)
    (hacc : accessOf L.target (L.enums A.unit) RdAsgCmpEx.tSet = some (.int 8 false, 8))
    (hK : ∀ b, K b → b < m₀.next) {tS eS : Stmt}
    (hI : I (.stmt (.ite (condL l lr) tS eS) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd (upd (upd Sc "set1" (.ptr (.blk b₁ 16 .whole))) "set2" (.ptr (.blk b₂ 16 .whole)))
        "x" (.int 1)) M' → I (.stmt tS k A stk M', log) → Reach (openLTS L E) I W Q (.stmt tS k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (condL l lr) tS eS) k A stk M, log) := by
  have e : (if cmpRes .ne 1 2 ≠ 0 then tS else eS) = tS := by simp [cmpRes, cmpNum]
  exact refineLimitAt hIK hF hl₁ hl₂ hlx hll hlay₁ hlay₂ hlayx hlayl hvl hlo₁ hlox hlol hv₁ hv₂ hb₁ hb₂ hA₁ hA₂
    hvf₁ hvf₂ hacc hK hI fun M' hF' hI' => by rw [e] at hI' ⊢; exact h M' hF' hI'

end

end VerifiedCC.Logic.VCG.Examples.NautyExact
