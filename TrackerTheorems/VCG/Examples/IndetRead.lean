/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.VCG.IndetRead

/-!
# nauty.c:884, `canoncode[i] = firstcode[i]`, reading a never-written `short`

`firstterminal`'s loop (nauty.c:884) copies `firstcode[i]` into
`canoncode[i]`; at `i = 0` the `short` read is in a `malloc`'d array that
was never written, so its two bytes are `.undef` (`reach_vcg_asgIndStmt`).

* `body884_eq`: the loop's body in the frontend's tree of nauty
  (`TrackerTheorems.NautyCanonIO.nauty`, function 523, `firstterminal`;
  its body's statement 6, the `if`'s block, its statement 4, a block, its
  statement 1, the `for`; dump /var/tmp/a12f-ind/ast884.txt, lines 4-166)
  is `asg884` with the two global pointers, only the source positions free.
* The regression: in heap mode (`FrB true`), the cell a block of the
  environment's heap (`HeapBlock`) with both bytes `.undef`, the statement
  runs for every two bytes `ys` (`CellPick` of two `.undef` bytes is just
  `ys.length = 2`), the value `intOfBytes true ys` stored at the other
  array's cell. `AsgPlace` in both memories and the agreement of `lhs`'s
  values are built from the frame (`FrB.ptrVal`, `FrB.pureVal`,
  `ptrVal_ptrAdd`, `va_rdVar`, `va_ptrAdd`), not assumed.

The regression reads the two pointers from slots of the frame
(`.local "canoncode"`, `.local "firstcode"`), not from the globals nauty
uses: the engine has no lemma for the value of a global pointer variable
(only for global arrays, `pv_globIdx`). The rule takes the cell's location
as a premise (`IndCell.loc`), so how the pointer is read does not enter it.

* Non-vacuity: `CellPick` of the two `.undef` bytes holds of `[0, 0]`, and
  the read has an outcome (`loadV_indBlk_exists`).
-/

namespace VerifiedCC.Logic.VCG.Examples.IndEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- `short`. -/
abbrev tS : QualType := .mk (.int .short) {} none
/-- `short *`. -/
abbrev tPS : QualType := .mk (.pointer tS) {} none
/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none

/-- `p[i]`, `p` the variable `r` of type `short *`, `i` the local `int`
`i`, as the frontend writes it (an lvalue). -/
abbrev idx (r : VarRef) (lp li la : SrcPos) : Ast.Expr :=
  .mk (.deref (.mk (.ptrAdd (.mk (.conv .lvalue (.mk (.var r) tPS .lvalue lp) false false []) tPS .rvalue lp)
      (.mk (.conv .lvalue (.mk (.var (.local "i")) tI .lvalue li) false false []) tI .rvalue li) 2 false)
    tPS .rvalue la) true) tS .lvalue la

/-- `rc[i] = rf[i]`, as the frontend writes it. -/
abbrev asg884 (rc rf : VarRef) (l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos) : Stmt :=
  .expr (.mk (.assign (idx rc l₁ l₂ l₃) (.mk (.conv .lvalue (idx rf l₄ l₅ l₆) false false []) tS .rvalue l₆))
    tS .rvalue l₇)

/-- The body of `firstterminal`'s loop at nauty.c:884 in the frontend's
tree of nauty (module documentation). -/
def body884 : Option Stmt :=
  match TrackerTheorems.NautyCanonIO.nauty.functions[523]? with
  | some d => if d.symbol = "firstterminal" then
      match d.body with
      | some b => match b.body with
        | .block _ ss => match ss[6]? with
          | some (Stmt.ite _ (Stmt.block _ ts) _) => match ts[4]? with
            | some (Stmt.block _ us) => match us[1]? with
              | some (Stmt.for _ _ bd _) => some bd
              | _ => none
            | _ => none
          | _ => none
        | _ => none
      | none => none
    else none
  | none => none

set_option maxRecDepth 200000 in
/-- **The frontend's nauty.c:884 is `asg884` of the globals `canoncode`
and `firstcode`.** -/
theorem body884_eq : ∃ l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos,
    body884 = some (asg884 (.global "canoncode" none) (.global "firstcode" none) l₁ l₂ l₃ l₄ l₅ l₆ l₇) :=
  ⟨_, _, _, _, _, _, _, rfl⟩

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- The location of `x[i]`, `x` a pointer slot to the start of block `b`
and `i` of value `j`, the cell at `2 * j` readable. -/
theorem loc_idx (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s)
    (hlay : s.lay = .ptr) {b : BlockId} (hv : s.v = .ptr (.blk b 0 .whole)) (hlo : LayOK L A tPS .ptr)
    {si : Slot} (hli : look S "i" = some si) (hlayi : si.lay = .int 4 true 4) {j : Nat} (hvi : si.v = .int j)
    (hloi : LayOK L A tI (.int 4 true 4)) {blk : Block} (hb : M.blocks b = some blk) {al : Nat}
    (hr : ReadOK blk (2 * j) 2 al) {lp li la : SrcPos} :
    locVal ⟨L, A⟩ M (idx (.local x) lp li la) = some (.blk b (2 * j) .whole) := by
  have hp := hF.ptrVal hl hlay hv hlo (t' := tPS) (l₁ := lp) (l₂ := lp) (f₁ := false) (f₂ := false) (rp := [])
    (c := .rvalue)
  have hi := hF.pureVal hli hlayi hvi hloi (t' := tI) (l₁ := li) (l₂ := li) (f₁ := false) (f₂ := false) (rp := [])
    (c := .rvalue)
  obtain ⟨-, hal, hobj, hsz, -⟩ := hr
  rw [locVal_deref, ptrVal_ptrAdd hp hi hb hal hobj (Nat.zero_le _) (by omega) (by push_cast; omega)]
  congr 3; omega

/-- The values of `x[i]`'s parts agree after a write into a block `b'`
that is no slot's. -/
theorem agree_idx (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s)
    (hlay : s.lay = .ptr) {b : BlockId} (hv : s.v = .ptr (.blk b 0 .whole)) (hlo : LayOK L A tPS .ptr)
    {si : Slot} (hli : look S "i" = some si) {b' : BlockId} (hne : b ≠ b')
    (hns : ∀ t ∈ flat S, t.b ≠ b') {off : Nat} {bs : List AByte} {lp li la : SrcPos} :
    AllSub (ValsAgree ⟨L, A⟩ (setMem M b' off bs) M) (idx (.local x) lp li la) := by
  have hmem : ∀ {y : String} {t : Slot}, look S y = some t → t ∈ flat S := fun hy => by
    obtain ⟨ht, -⟩ := lookL_mem hy; simpa [flat] using ht
  have hpa := va_rdVar (ty := tPS) (cat := .rvalue) (l' := lp) (f₁ := false) (f₂ := false) (t := tPS) (l := lp)
    (m' := setMem M b' off bs) (m := M) (hF.refBlock hl) (setMem_blocks_ne (hns s (hmem hl)))
  have hia := va_rdVar (ty := tI) (cat := .rvalue) (l' := li) (f₁ := false) (f₂ := false) (t := tI) (l := li)
    (m' := setMem M b' off bs) (m := M) (hF.refBlock hli) (setMem_blocks_ne (hns si (hmem hli)))
  have hp := hF.ptrVal hl hlay hv hlo (t' := tPS) (l₁ := lp) (l₂ := lp) (f₁ := false) (f₂ := false) (rp := [])
    (c := .rvalue)
  have hpa' := va_ptrAdd (sz := 2) (sub := false) (t := tPS) (c := .rvalue) (l := la) hpa hia hp
    (setMem_blocks_ne hne)
  exact allSub_deref (va_deref hpa') (allSub_ptrAdd hpa' (allSub_conv hpa (allSub_var va_var))
    (allSub_conv hia (allSub_var va_var)))

/-- `CellPick` of two `.undef` bytes: any two bytes. -/
theorem cellPick_undef2 {blk : Block} {off : Nat} (h0 : blk.contents off = .undef)
    (h1 : blk.contents (off + 1) = .undef) {ys : List (BitVec 8)} : CellPick blk off 2 ys ↔ ys.length = 2 := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun i x hi hx => ?_⟩⟩
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · rw [Nat.add_zero, h0] at hx; cases hx
  · rw [h1] at hx; cases hx

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **nauty.c:884 at a never-written cell** (module documentation): for
every two bytes `ys`, the run continues with `ys` written back at
`firstcode`'s cell and `intOfBytes true ys` stored at `canoncode`'s. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next)
    {l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos}
    -- the two pointer slots, to the starts of two heap blocks
    {sc sf : Slot} (hlc : look S "canoncode" = some sc) (hlayc : sc.lay = .ptr)
    (hlf : look S "firstcode" = some sf) (hlayf : sf.lay = .ptr) {bc bf : BlockId}
    (hvc : sc.v = .ptr (.blk bc 0 .whole)) (hvf : sf.v = .ptr (.blk bf 0 .whole)) (hlo : LayOK L A tPS .ptr)
    (hhc : HeapBlock M bc) (hhf : HeapBlock M bf) (hne : bc ≠ bf) (hkc : ¬ K bc) (hkf : ¬ K bf)
    -- `i`, an `int` slot holding `j`
    {si : Slot} (hli : look S "i" = some si) (hlayi : si.lay = .int 4 true 4) {j : Nat} (hvi : si.v = .int j)
    (hloi : LayOK L A tI (.int 4 true 4))
    -- `canoncode[j]` writable, `firstcode[j]` readable and never written
    (hsc : SlotAt M bc (2 * j) 2 2) {blk : Block} (hbf : M.blocks bf = some blk) (hrf : ReadOK blk (2 * j) 2 2)
    (hreg : blk.regLike = false) (hu0 : blk.contents (2 * j) = .undef) (hu1 : blk.contents (2 * j + 1) = .undef)
    (hacc : accessOf L.target (L.enums A.unit) tS = some (.int 2 true, 2))
    (hvl : volFree ⟨L, A⟩ (idx (.local "canoncode") l₁ l₂ l₃) = true)
    (hvr : volFree ⟨L, A⟩ (idx (.local "firstcode") l₄ l₅ l₆) = true)
    (hI : I (.stmt (asg884 (.local "canoncode") (.local "firstcode") l₁ l₂ l₃ l₄ l₅ l₆ l₇) k A stk M, log))
    (h : ∀ ys : List (BitVec 8), ys.length = 2 →
      FrB true L (setMem (setMem m₀ bf (2 * j) (ys.map .int)) bc (2 * j) (asgBytes 2 (intOfBytes true ys))) A S
        (setMem (setMem M bf (2 * j) (ys.map .int)) bc (2 * j) (asgBytes 2 (intOfBytes true ys))) →
      I (.stmt .null k A stk (setMem (setMem M bf (2 * j) (ys.map .int)) bc (2 * j)
        (asgBytes 2 (intOfBytes true ys))), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (setMem (setMem M bf (2 * j) (ys.map .int)) bc (2 * j)
        (asgBytes 2 (intOfBytes true ys))), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (asg884 (.local "canoncode") (.local "firstcode") l₁ l₂ l₃ l₄ l₅ l₆ l₇) k A stk M, log) := by
  obtain ⟨blkc, hbc, hrc, -⟩ := id hsc
  have hlv : AsgPlace ⟨L, A⟩ M (idx (.local "canoncode") l₁ l₂ l₃) bc (2 * j) 2 true 2 :=
    ⟨loc_idx hF hlc hlayc hvc hlo hli hlayi hvi hloi hbc hrc, rfl, hvl, hacc, hsc⟩
  have hrd : IndCell ⟨L, A⟩ M (idx (.local "firstcode") l₄ l₅ l₆) bf blk (2 * j) 2 true 2 :=
    ⟨loc_idx hF hlf hlayf hvf hlo hli hlayi hvi hloi hbf hrf, hvr, hacc, rfl, by omega, hbf, hrf, hreg,
      fun i hi => .inl (by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · simpa using hu0
        · exact hu1)⟩
  have hag : ∀ ys, CellPick blk (2 * j) 2 ys →
      AllSub (ValsAgree ⟨L, A⟩ (setMem M bf (2 * j) (ys.map .int)) M) (idx (.local "canoncode") l₁ l₂ l₃) :=
    fun _ _ => agree_idx hF hlc hlayc hvc hlo hli hne (hF.heap_ne hhf)
  refine reach_vcg_asgIndStmt hIK hF hK hlv hrd
    (fun ys hp => hlv.of_blocks (hag ys hp _ .refl).2.2 (setMem_blocks_ne hne)) hag
    hkc hkf (hF.heap_notSlot hhc) (hF.heap_notSlot hhf) hI
    fun ys hp hF' _ hI' => h ys ((cellPick_undef2 hu0 hu1).1 hp) hF' hI'

end

/-! ### Non-vacuity -/

/-- The bytes `[0, 0]` are a `CellPick` of two `.undef` bytes. -/
example {blk : Block} {off : Nat} (h0 : blk.contents off = .undef) (h1 : blk.contents (off + 1) = .undef) :
    CellPick blk off 2 [0, 0] :=
  (cellPick_undef2 h0 h1).2 rfl

/-- The read of such a cell has an outcome. -/
example {m : Mem} {b : BlockId} {blk : Block} {off al : Nat} (hb : m.blocks b = some blk)
    (hr : ReadOK blk off 2 al) (hreg : blk.regLike = false) (h0 : blk.contents off = .undef)
    (h1 : blk.contents (off + 1) = .undef) :
    ∃ m' v, m.LoadV (.int 2 true) al (.blk b off .whole) b off m' v :=
  loadV_indBlk_exists ⟨hb, hr, hreg, intOrUndef_getBytes fun i hi => .inl (by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simpa using h0
    · exact h1)⟩ (by omega)

end VerifiedCC.Logic.VCG.Examples.IndEx
