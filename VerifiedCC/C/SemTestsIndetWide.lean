/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsR1Base

/-!
# Regression tests of the C semantics: no indeterminate result of a wide read

Definitions-only tests of `Mem.LoadV.other`'s premise (#574;
docs/C-SEMANTICS.md, *Bytes and the uninitialised-read rule*, `c17-147`,
now lifted). The module imports no proof of the compiler, so that a
mutant of the premise is judged by these tests alone.

`u` is a `double` none of whose 8 bytes was ever written, in an object
that is not `register`-like (block 0). Every result of its read is a
pick (`Mem.LoadV.wide`), whose bytes are all determinate:
`Mem.LoadV.other` gives no indeterminate value here, as its premise is
`Val.Indet` (`.undef` as well as `mixed`). So no result is `.undef` or
`mixed`, whose use in arithmetic would be undefined or `wrong`.

* `u_load_not_indet`: no `Mem.LoadV` result of `u` is indeterminate.
  The proof uses `Mem.LoadV.other`'s premise, not `Mem.Decode`'s never
  giving `.undef` at a wide chunk (`Mem.load_wide_ne_undef`), so it is
  killed by a premise that admits `.undef` (mutant `ix-wide-indet`) as
  well as by one that admits `mixed` (`ix-wide-mixed`);
* `w_read_picks`: the read of `w`, an `unsigned int` none of whose 4
  bytes was ever written (not `register`-like), may pick any 4 bytes
  (`Mem.LoadV.wide`; mutants `ix-wide-off`, `ix-wide-int`);
* `r_load_indet`: the read of `r`, the same but `register`-like
  (C17 6.3.2.1p2, `Block.regLike`), picks nothing: every result is
  indeterminate (mutant `ix-pickat-reglike`);
* `pick_after_reveal`: the pick of a read's bytes is judged in the memory
  after the reveal (`RevealPick.pick`, `RedUB.picked`: `RedReadsPick` in
  `m₀`). `c`, 4 bytes never written in an object of alignment 1, read
  as an `unsigned int` (alignment 4): before its address is revealed some
  placement misaligns it, so the read resolves nowhere; once its address
  is revealed as 4096 it resolves, and its bytes may be picked;
* `addR_picked_after_reveal`, `x_no_resolve_before_reveal`: so `x += 1`
  on such an `int` is undefined (`RedUB.picked`) through the pick
  `INT_MAX` made after the reveal, though the read resolves nowhere
  before it.
-/

namespace VerifiedCC.C.SemTestsIndetWide

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests
open VerifiedCC.C.SemTestsR1 (aligned_of)

/-- `double`. -/
def dQT : QualType := .mk (.float .double) {} none

/-- `u`, a `double` none of whose bytes was ever written. -/
def uBlk : Block :=
  { size := 8, align := 8, contents := fun _ => .undef,
    alive := true, addr := none, exposed := false, born := 0, died := none, kind := .object true,
    owner := .unit, ty := fixTy dQT }

/-- The memory before the read of `u`. -/
def uMem : Mem :=
  { blocks := fun b => if b = 0 then some uBlk else none,
    next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem exposeFrags_ints_det {m m' : Mem} : ∀ {l : List (BitVec 8)}, Mem.ExposeFrags m (l.map .int) m' → m' = m
  | [], h => by cases h; rfl
  | _ :: _, h => by cases h with | other _ h => exact exposeFrags_ints_det h

theorem intBytes_ints (m : Mem) : ∀ l : List (BitVec 8), m.intBytes (l.map .int) = some l
  | [] => rfl
  | x :: l => by
    have ih := intBytes_ints m l
    simp only [Mem.intBytes] at ih ⊢
    simp [List.mapM_cons, Mem.intByte, ih]

theorem u_picked_bytes (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    Mem.getBytes (Mem.setBytes uBlk 0 (Mem.fillUndef (Mem.getBytes uBlk 0 8) [x0, x1, x2, x3, x4, x5, x6, x7])) 0 8 =
      [x0, x1, x2, x3, x4, x5, x6, x7].map .int := rfl

/-- **No read of the never-written `double` `u` is indeterminate**
(neither `.undef` nor `mixed`). -/
theorem u_load_not_indet (m' : Mem) (v : Val) (h : Mem.LoadV uMem (.flt .f64) 8 (.blk 0 0 .whole) 0 0 m' v) :
    ¬ v.Indet := by
  cases h with
  | @wide _ _ _ _ _ _ _ xs _ _ _ _ _ hx hp hl =>
    cases hp with
    | mk hb _ _ _ =>
      simp only [uMem, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      match xs, hx with
      | [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
        cases hl with
        | mk hres hb' hd =>
          cases hres
          simp only [Mem.update, ↓reduceIte, Option.some.injEq] at hb'
          subst hb'
          change Mem.Decode _ (.flt .f64) (Mem.getBytes (Mem.setBytes uBlk 0
            (Mem.fillUndef (Mem.getBytes uBlk 0 8) [x0, x1, x2, x3, x4, x5, x6, x7])) 0 8) _ _ at hd
          rw [u_picked_bytes] at hd
          cases hd with
          | flt => simp [fltOfBytes, Val.Indet]
          | indet _ _ he hi =>
            obtain rfl := exposeFrags_ints_det he
            rw [intBytes_ints] at hi; cases hi
  | other _ _ hw =>
    intro hi
    obtain ⟨blk, hb, hr | hu⟩ := hw rfl hi
    · simp only [uMem, ↓reduceIte, Option.some.injEq] at hb; subst hb; cases hr
    · simp only [uMem, ↓reduceIte, Option.some.injEq] at hb; subst hb; exact hu 0 (by decide) rfl

/-- `unsigned int`. -/
def uQT : QualType := .mk (.int .uint) {} none

/-- `w`, an `unsigned int` none of whose bytes was ever written. -/
def wBlk : Block :=
  { size := 4, align := 4, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object true, owner := .unit, ty := fixTy uQT }

/-- The memory before the read of `w`. -/
def wMem : Mem :=
  { blocks := fun b => if b = 0 then some wBlk else none,
    next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The memory after the read of `w` picks `ys`. -/
def wMemP (ys : List (BitVec 8)) : Mem := wMem.update 0 (Mem.setBytes wBlk 0 (Mem.fillUndef (Mem.getBytes wBlk 0 4) ys))

theorem exposeFrags_undef4 (m : Mem) : Mem.ExposeFrags m [.undef, .undef, .undef, .undef] m :=
  .other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h)
    (.other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h) .nil)))

theorem exposeFrags_ints (m : Mem) (l : List (BitVec 8)) : Mem.ExposeFrags m (l.map .int) m := by
  induction l with
  | nil => exact .nil
  | cons _ _ ih => exact .other (fun _ _ h => nomatch h) ih

/-- **The read of `w` picks**: for any bytes `y0` to `y3`, the read of
`w` at `unsigned int` may give their value, written back. -/
theorem w_read_picks (y0 y1 y2 y3 : BitVec 8) :
    Mem.LoadV wMem (.int 4 false) 4 (.blk 0 0 .whole) 0 0 (wMemP [y0, y1, y2, y3])
      (.int (intOfBytes false [y0, y1, y2, y3])) := by
  have h₁ : Mem.Load wMem (.int 4 false) 4 (.blk 0 0 .whole) 0 0 wMem
      (.mixed ([.undef, .undef, .undef, .undef].map wMem.intAByte)) :=
    .mk (blk := wBlk) (.blk rfl rfl rfl (Nat.le_refl _) (aligned_of _ 0 wBlk 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4)))
      rfl (.indet (by simp) (by simp) (exposeFrags_undef4 _) rfl)
  have h₂ : Mem.Load (wMemP [y0, y1, y2, y3]) (.int 4 false) 4 (.blk 0 0 .whole) 0 0 (wMemP [y0, y1, y2, y3])
      (.int (intOfBytes false [y0, y1, y2, y3])) :=
    .mk (.blk rfl rfl rfl (Nat.le_refl _) (aligned_of _ 0 _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl
      (by change Mem.Decode _ (.int 4 false) ([y0, y1, y2, y3].map .int) _ _
          exact .int (exposeFrags_ints _ _) (intBytes_ints _ _))
  exact .wide (xs := [y0, y1, y2, y3]) rfl h₁ rfl (.mk rfl rfl rfl ⟨0, Nat.zero_lt_succ _, rfl⟩) h₂

/-- `r`, as `w` but `register`-like. -/
def rBlk : Block := { wBlk with regLike := true }

/-- The memory before the read of `r`. -/
def rMem : Mem :=
  { blocks := fun b => if b = 0 then some rBlk else none,
    next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- **The read of the `register`-like `r` picks nothing**: every result
is indeterminate. -/
theorem r_load_indet (m' : Mem) (v : Val) (h : Mem.LoadV rMem (.int 4 false) 4 (.blk 0 0 .whole) 0 0 m' v) : v.Indet := by
  cases h with
  | wide _ _ _ hp _ =>
    cases hp with
    | mk hb _ hr _ =>
      simp only [rMem, ↓reduceIte, Option.some.injEq] at hb
      subst hb; exact absurd hr (by decide)
  | other _ hl _ =>
    cases hl with
    | mk hres hb hd =>
      cases hres
      simp only [rMem, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      change Mem.Decode _ (.int 4 false) [.undef, .undef, .undef, .undef] _ _ at hd
      cases hd with
      | int _ hi => cases hi
      | indet => simp [Val.Indet, Chunk.isByte, Chunk.size]

/-- `c`, 4 bytes never written, in an object of alignment 1 (an
`unsigned char [4]`, say). -/
def cBlk : Block := { wBlk with align := 1 }

/-- The memory before the read of `c`. -/
def cMem : Mem := mem1 cBlk

/-- `c` with its address revealed as 4096. -/
def cMemA : Mem := cMem.update 0 { cBlk with addr := some 4096 }

/-- `c` read as an `unsigned int`. -/
def cL : Ast.Expr := .mk (.var (.local "c")) uQT .lvalue default

def loadC : RExpr := .op (.conv .lvalue cL false false []) uQT [.loc (.blk 0 0 .whole) []]

/-- A memory of one block of alignment 1 with no address has the
placement putting it at any `k`. -/
theorem mem1_placement (blk : Block) (hal : blk.align = 1) (hf : blk.Fits) (hna : blk.addr = none) (k : Nat)
    (h0 : 0 < k) (hk : k + blk.size ≤ Mem.addrBound) : Mem.Placement (mem1 blk) (fun _ => k) := by
  refine Mem.placement_of_bounded ⟨fun b x hb => ?_, fun b b' x x' hne hb hb' _ _ => ?_, by simp [mem1]⟩
    (fun b x hb => ?_)
  · simp only [mem1] at hb; split at hb <;> cases hb
    exact ⟨by rw [hal]; exact Nat.mod_one _, h0, hf, fun a ha => by rw [hna] at ha; cases ha⟩
  · simp only [mem1] at hb hb'; split at hb <;> split at hb' <;> simp_all
  · simp only [mem1] at hb; split at hb <;> cases hb; exact hk

theorem cMem_placement (k : Nat) (h0 : 0 < k) (hk : k + 4 ≤ Mem.addrBound) : Mem.Placement cMem (fun _ => k) :=
  mem1_placement cBlk rfl (by decide) rfl k h0 hk

theorem acc_c : accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) uQT = some (.int 4 false, 4) := rfl

/- The `c` and `x` blocks below are synthetic: an object of alignment 1
read through an `unsigned int` or `int` lvalue, standing for a location
that only a revealed address aligns (an actual `unsigned char [4]` read
so would also raise C17 6.5p7). -/

/-- **The read of `c` resolves only once its address is revealed** ... -/
theorem c_resolves_after_reveal :
    (¬ ∃ al b off, accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) uQT = some (.int 4 false, al) ∧ cMem.Resolve (.blk 0 0 .whole) 4 al b off) ∧
      cMemA.Resolve (.blk 0 0 .whole) 4 4 0 0 := by
  refine ⟨?_, .blk rfl rfl rfl (by decide) fun pl hp => ?_⟩
  · rintro ⟨al, b, off, ha, hr⟩
    rw [acc_c] at ha; cases ha
    cases hr with
    | blk _ _ _ _ hal =>
      have := hal _ (cMem_placement 1 (by decide) (by decide))
      simp [Mem.locOf] at this
  · have := (hp.1.1 0 _ rfl).2.2.2 4096 rfl
    simp [Mem.locOf, this]

/-- **... and its bytes may then be picked**: the reveal of `c`'s
address followed by a pick of its 4 bytes is a choice a redex reading
`c` is judged over (`RevealPick.pick`, as `RedUB.picked` has it). -/
theorem pick_after_reveal (ys : List (BitVec 8)) (hy : ys.length = 4) :
    RevealPick ctxA.L.target (ctxA.L.enums ctxA.act.unit) loadC cMem
      (cMemA.update 0 (Mem.setBytes { cBlk with addr := some 4096 } 0
        (Mem.fillUndef (Mem.getBytes { cBlk with addr := some 4096 } 0 ys.length) ys))) := by
  have hv : Mem.ValidAddr cMem 0 cBlk 4096 :=
    ⟨by decide, by decide, by decide, fun b' _ _ hne hb' _ _ => by simp [cMem, mem1, hne] at hb',
      _, cMem_placement 4096 (by decide) (by decide), rfl⟩
  refine .pick (b := 0) (off := 0) (.step (.fresh rfl rfl rfl hv) .refl)
    ⟨uQT, .blk 0 0 .whole, .int 4 false, 4, rfl, acc_c, rfl, hy.symm ▸ rfl,
      hy ▸ c_resolves_after_reveal.2⟩
    (.mk rfl rfl rfl ⟨0, by omega, rfl⟩)

/-! ### `x += 1` on such an `int`: undefined through a pick after the reveal -/

/-- `x`, an `int` never written, in an object of alignment 1. -/
def xBlk : Block := blk0 fxInt 4 1 (.object true) .unit none false .undef

def xMem : Mem := mem1 xBlk

def xBlkA : Block := { xBlk with addr := some 4096 }

/-- `x` with its address revealed as 4096. -/
def xMemA : Mem := xMem.update 0 xBlkA

/-- `x` with its address revealed and its bytes picked as `ys`. -/
def xMemP (ys : List (BitVec 8)) : Mem := xMemA.update 0 (Mem.setBytes xBlkA 0 (Mem.fillUndef (Mem.getBytes xBlkA 0 4) ys))

def xL : Ast.Expr := .mk (.var (.local "x")) intTy .lvalue default

def one : Ast.Expr := .mk (.intConst 1) intTy .rvalue default

/-- `x += 1`. -/
def addR : RExpr :=
  .op (.compoundAssign .add (.signed 32) xL one intTy .usualArith .assign false) intTy [.loc (.blk 0 0 .whole) [], .val (.int 1) []]

theorem acc_x : accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) xL.ty = some (.int 4 true, 4) := rfl

theorem decode_ints {m m' : Mem} {n : Nat} {s : Bool} {l : List (BitVec 8)} {v : Val}
    (h : Mem.Decode m (.int n s) (l.map .int) m' v) : m' = m ∧ v = .int (intOfBytes s l) := by
  cases h with
  | int he hi =>
    obtain rfl := exposeFrags_ints_det he
    rw [intBytes_ints] at hi; cases hi; exact ⟨rfl, rfl⟩
  | indet _ _ he hi =>
    obtain rfl := exposeFrags_ints_det he
    rw [intBytes_ints] at hi; cases hi

/-- After the pick, every successful read of `x` has the one result. -/
theorem xP_stable {a b c d : BitVec 8} {al : Nat} {b' off : Nat} {m' : Mem} {v : Val}
    (h : (xMemP [a, b, c, d]).LoadV (.int 4 true) al (.blk 0 0 .whole) b' off m' v) :
    b' = 0 ∧ off = 0 ∧ m' = xMemP [a, b, c, d] ∧ v = .int (intOfBytes true [a, b, c, d]) := by
  have hdet : ∀ {b' off m₁ v₁}, (xMemP [a, b, c, d]).Load (.int 4 true) al (.blk 0 0 .whole) b' off m₁ v₁ →
      b' = 0 ∧ off = 0 ∧ m₁ = xMemP [a, b, c, d] ∧ v₁ = .int (intOfBytes true [a, b, c, d]) := fun h => by
    cases h with
    | mk hres hb' hd =>
      cases hres
      simp only [xMemP, Mem.update, ↓reduceIte, Option.some.injEq] at hb'
      subst hb'
      change Mem.Decode _ (.int 4 true) ([a, b, c, d].map .int) _ _ at hd
      exact ⟨rfl, rfl, (decode_ints hd).1, (decode_ints hd).2⟩
  obtain ⟨_, _, h0⟩ := h.toLoad
  obtain ⟨rfl, rfl, -, -⟩ := hdet h0
  cases h with
  | wide _ _ hx hp _ =>
    cases hp with
    | mk hb' _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      simp only [xMemP, Mem.update, ↓reduceIte, Option.some.injEq] at hb'
      subst hb'
      have : i < 4 := by rw [hx] at hi; exact hi
      rcases i with _ | _ | _ | _ | i
      all_goals first | omega | cases hu
  | other _ hl _ => exact hdet hl

/-- `INT_MAX`'s bytes. -/
def maxBytes : List (BitVec 8) := [0xff, 0xff, 0xff, 0x7f]

theorem addR_no_step_at_max : ¬ ∃ r' m', Red ctxA addR (xMemP maxBytes) r' m' := by
  rintro ⟨_, _, h₀⟩
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | compound _ hacc _ hl hc₁ hk har =>
    rw [acc_x] at hacc; cases hacc
    obtain ⟨-, -, rfl, rfl⟩ := xP_stable hl
    cases hc₁ with
    | int _ _ hdst =>
      cases hdst
      simp [arithIntOf] at hk; obtain ⟨rfl, rfl⟩ := hk
      have hov : intArith .add true 32 (convInt ctxA.L.target .int (intOfBytes true [255, 255, 255, 127])) 1 = none := by decide
      rw [hov] at har; cases har
    | _ => contradiction
  | fcompound _ _ _ _ _ hf => simp [arithFltOf] at hf

/-- **`x += 1` is undefined through a pick made after the reveal**
(`RedUB.picked`, `RedReadsPick` in the memory after the reveal): `x`'s
read resolves only once its address is revealed (as for `c`,
`c_resolves_after_reveal`), and with `x` then picked as `INT_MAX` the sum
overflows (C17 6.5p5). -/
theorem addR_picked_after_reveal : RedUB ctxA addR xMem := by
  have hv : Mem.ValidAddr xMem 0 xBlk 4096 :=
    ⟨by decide, by decide, by decide, fun b' _ _ hne hb' _ _ => by simp [xMem, mem1, hne] at hb',
      _, mem1_placement xBlk rfl (by decide) rfl 4096 (by decide) (by decide), rfl⟩
  have hres : xMemA.Resolve (.blk 0 0 .whole) 4 4 0 0 :=
    .blk rfl rfl rfl (by decide) fun pl hp => by
      have := (hp.1.1 0 _ rfl).2.2.2 4096 rfl
      simp [Mem.locOf, this]
  exact .picked (xs := maxBytes) (.step (.fresh rfl rfl rfl hv) .refl)
    ⟨_, _, .int 4 true, 4, rfl, acc_x, rfl, rfl, hres⟩
    (.mk rfl rfl rfl ⟨0, by decide, rfl⟩) ⟨by simp [RExpr.done], rfl, rfl, .inl ⟨rfl, ⟨_, rfl⟩, _, rfl⟩⟩
    addR_no_step_at_max

/-- **The witness `addR_picked_after_reveal` uses**, stated: the reveal of
`x`'s address, the read's location in the memory after it, the pick
`INT_MAX` there, and no step after the pick. (`RedUB` itself also holds
through `RedUB.placed`, a misaligned placement with no reveal.) -/
theorem addR_pick_witness :
    Mem.RevealMore xMem xMemA ∧ RedReadsPick ctxA.L.target (ctxA.L.enums ctxA.act.unit) xMemA addR 0 0 maxBytes.length ∧
      Mem.PickAt xMemA 0 0 maxBytes (xMemP maxBytes) ∧ ¬ ∃ r' m', Red ctxA addR (xMemP maxBytes) r' m' := by
  have hv : Mem.ValidAddr xMem 0 xBlk 4096 :=
    ⟨by decide, by decide, by decide, fun b' _ _ hne hb' _ _ => by simp [xMem, mem1, hne] at hb',
      _, mem1_placement xBlk rfl (by decide) rfl 4096 (by decide) (by decide), rfl⟩
  have hres : xMemA.Resolve (.blk 0 0 .whole) 4 4 0 0 :=
    .blk rfl rfl rfl (by decide) fun pl hp => by
      have := (hp.1.1 0 _ rfl).2.2.2 4096 rfl
      simp [Mem.locOf, this]
  exact ⟨.step (.fresh rfl rfl rfl hv) .refl, ⟨_, _, .int 4 true, 4, rfl, acc_x, rfl, rfl, hres⟩,
    .mk rfl rfl rfl ⟨0, by decide, rfl⟩, addR_no_step_at_max⟩

/-- **... where, before the reveal, the read of `x` resolves nowhere**. -/
theorem x_no_resolve_before_reveal (b off : Nat) : ¬ xMem.Resolve (.blk 0 0 .whole) 4 4 b off := by
  intro hr
  cases hr with
  | blk _ _ _ _ hal =>
    have := hal _ (mem1_placement xBlk rfl (by decide) rfl 1 (by decide) (by decide))
    simp [Mem.locOf] at this

end VerifiedCC.C.SemTestsIndetWide
