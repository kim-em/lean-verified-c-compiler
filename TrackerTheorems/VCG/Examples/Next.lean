/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FirstBit
import TrackerTheorems.NautyCanonIO.Program

/-! nauty's `nextelement` (nautil.c) by `c_vcg`: its `m == 1` case, the
entry to its `for (;;)` loop from `pos`'s word, and a pass (`c_loop`,
`c_enter`); `FIRSTBITNZ` by `cs_fbnz`. The specification `NextSpecV`
and the model `nextC` are the pilot's. -/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO

/-- `nextelement`'s declaration. -/
def nextDecl : FunctionDecl := (nautil.functions.toList.find? (·.symbol == "nextelement")).get!

/-- `nextelement`'s body. -/
def nextBody : FunctionBody := nextDecl.body.get!

/-! ### The model (the pilot's `Model/Next.lean`; `lbN`, `fbN` from `FirstBit`) -/

/-- Word `w` of `ws`. -/
def wordN (ws : List (BitVec 64)) (w : Nat) : Nat := (ws.getD w 0).toNat

attribute [c_norm] wordN

/-- The scan from word `w` with `setwd = x`. -/
def scanC (ws : List (BitVec 64)) (m : Nat) : Nat → Nat → Nat → Int
  | 0, _, _ => -1
  | fuel + 1, w, x =>
    if x ≠ 0 then ((64 * w + fbN x : Nat) : Int)
    else if w + 1 = m then -1 else scanC ws m fuel (w + 1) (wordN ws (w + 1))

/-- What `nextelement(set1, m, pos)` computes: the scan from `pos`'s
word, its bits up to `pos` masked off (`BITMASK`), or from word zero
unmasked for a negative `pos`. Its agreement with the C result is
proved on `NextSpecV`'s domain (`ws` of `m ≥ 1` words, `64 * m < 2 ^ 31`,
`-1 ≤ pos < 64 * m`, and the memory premises listed there); `nextC` is
total, and outside that domain nothing is claimed (`nextC [] 0 (-1) = -1`). -/
def nextC (ws : List (BitVec 64)) (mN : Nat) (pos : Int) : Int :=
  if pos < 0 then scanC ws mN mN 0 (wordN ws 0)
  else scanC ws mN (mN - pos.toNat / 64) (pos.toNat / 64)
    (wordN ws (pos.toNat / 64) &&& (0x7FFFFFFFFFFFFFFF >>> (pos.toNat % 64)))

/-! ### The C side -/

c_body nxB := nextBody.body

/-- The activation at entry. -/
abbrev nPA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u nextDecl nextBody) ["set1", "m", "pos"] b

/-- **`nextelement` returns `nextC`**: from its body's start, the
arguments bound (`nPA`), with `set1` at the words `ws` (`mN` of them,
`1 ≤ mN`, `64 * mN < 2 ^ 31`), `-1 ≤ pos < 64 * mN` and the table
`leftbit`'s contents and alignment at block `bl` (that `bl` is
`leftbit`'s block, `L.resolve u "leftbit" = some bl`, the unit and the
x86-64 target are premises of `nextSpecV`), the memory sound (`MemOK m`),
every execution runs silently to the return of `nextC ws mN pos` and
continues as the given return continuation does from there, given the
facts of the memory with the return's scopes (`k.scopes`) freed: the
caller's memory kept (`Keeps`) and the memory sound (`MemOK`). -/
def NextSpecV (L : Linked) (E : EnvSpec) (u bl : Nat) : Prop :=
  ∀ (log : List Event) (Q : State → Prop) (ws : List (BitVec 64)) (mN : Nat) (pos : Int) (bs : BlockId) (off : Nat)
    (m : Mem) (stk : List Frame),
    ws.length = mN → 1 ≤ mN → 64 * mN < 2 ^ 31 → -1 ≤ pos → pos < 64 * mN → MemOK m →
    IntsAt m bs off 8 false mN (fun i => (wordN ws i : Int)) →
    IntsAt m bl 0 4 true 256 (fun j => (lbN j : Int)) → (∀ blk, m.blocks bl = some blk → BlkAligned blk 4) →
    (∀ (k : Cont) m₂ (a' : Act), a'.fn = nextDecl → Keeps m (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Exec L E log Q (.ret (.int (nextC ws mN pos)) k a' stk m₂)) →
    Exec L E log Q (.stmt nextBody.body (.endBlock (List.range' m.next 3) .stop) (nPA u m.next) stk
      (pushArgs (L.declTy u) m nextBody.params.toList [.ptr (.blk bs off .whole), .int (mN : Int), .int pos]))

/-- The loop's frame: `setwd` is `x`, `w` is `w`. -/
abbrev nS (M m : Mem) (bs : BlockId) (off mN : Nat) (pos : Int) (w x : Nat) : List Scope :=
  [⟨M.next, 2, [⟨"setwd", M.next, .int 8 false 8, .int x⟩, ⟨"w", M.next + 1, .int 4 true 4, .int w⟩]⟩,
   ⟨m.next, 3, [⟨"set1", m.next, .ptr, .ptr (.blk bs off .whole)⟩, ⟨"m", m.next + 1, .int 4 true 4, .int mN⟩,
     ⟨"pos", m.next + 2, .int 4 true 4, .int pos⟩]⟩]

/-- The loop's invariant, of `(w, setwd)`. -/
abbrev nI (L : Linked) (u : Nat) (m M : Mem) (bs : BlockId) (off : Nat) (ws : List (BitVec 64)) (mN : Nat)
    (pos : Int) (a : Nat × Nat) (A : Act) (M' : Mem) : Prop :=
  SameFn (bindFrom (nPA u m.next) ["setwd", "w"] M.next) A ∧ Fr L m A (nS M m bs off mN pos a.1 a.2) M' ∧
    a.1 < mN ∧ a.2 < 2 ^ 64 ∧ nextC ws mN pos = scanC ws mN (mN - a.1) a.1 a.2

set_option maxHeartbeats 4000000 in
theorem nextSpecV {L : Linked} {E : EnvSpec} {u bl : Nat} (hT : L.target = Target.x86_64_linux)
    (hu : L.units[u]? = some nautil) (hres : L.resolve u "leftbit" = some bl) : NextSpecV L E u bl := by
  intro log Q ws mN pos bs off m stk hlen hm1 hm hp0 hp1 hok hS hLB hLBa hk
  obtain ⟨p, hp⟩ := nxB.eq
  rw [hp]
  c_vcg
  -- `m == 1`.
  all_goals try (c_ret hk; obtain rfl : mN = 1 := by omega)
  case h.h.h.h.ht.ht.h.ht.h => c_arith_prep; simp_all [nextC, scanC, wordN]
  case h.h.h.h.ht.ht.h.hf.hk => c_arith_prep; simp_all [nextC, scanC, wordN]
  case h.h.h.h.ht.hf.h.ht.h =>
    have : pos.toNat < 64 := by omega
    c_arith_prep; simp_all [nextC, scanC, wordN, Nat.mod_eq_of_lt this, Nat.div_eq_of_lt this]
    intro; omega
  case h.h.h.h.ht.hf.h.hf.hk =>
    have : pos.toNat < 64 := by omega
    c_arith_prep; simp_all [nextC, scanC, wordN, Nat.mod_eq_of_lt this, Nat.div_eq_of_lt this]
    intro; omega
  -- The loop, from `w` and `setwd`.
  case' h.h.h.h.hf.ht.h.h =>
    c_loop (nI L u m M bs off ws mN pos) (fun a => mN - a.1) (0, (ws.getD 0 0).toNat)
    case start => exact ⟨SameFn.refl _, ‹_›, by omega, BitVec.isLt _, by simp [nextC, wordN, *]⟩
  case' h.h.h.h.hf.hf.h.h =>
    c_loop (nI L u m M bs off ws mN pos) (fun a => mN - a.1) (pos.toNat >>> Int.toNat 6,
      (ws.getD (pos.toNat >>> Int.toNat 6) 0).toNat &&& Int.toNat 9223372036854775807 >>> (pos.toNat &&& Int.toNat 63))
    case start =>
      refine ⟨SameFn.refl _, ‹_›, ?_, Nat.lt_of_le_of_lt Nat.and_le_left (BitVec.isLt _), ?_⟩
      · simp only [Int.reduceToNat, Nat.shiftRight_eq_div_pow]; omega
      · simp only [nextC, wordN, Int.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 6]
        simp only [show ¬pos < 0 by omega, ite_false]
  -- A pass, from `(w, setwd)`.
  all_goals
    clear ‹Fr _ _ _ _ _›
    rintro ⟨w, x⟩ A M' ⟨hA, hF, hw, hx, hn⟩ ih
    c_enter
  all_goals
    simp only at hw hx hn
    rw [show mN - w = (mN - (w + 1)) + 1 by omega] at hn
    first
    | (refine ih (w + 1, (ws.getD (w + 1) 0).toNat) A _ ⟨hA, ‹_›, by omega, BitVec.isLt _, ?_⟩ (by simp; omega)
       rw [hn]
       simp [scanC, *, show w + 1 ≠ mN by omega, wordN])
    | (c_ret hk
       rw [hn]
       c_arith_prep
       simp_all [scanC, Int.natCast_add, Int.natCast_mul]
       try omega)


/-- A caller of `nextSpecV` whose `leftbit` block has recorded alignment 1
at a fixed address that 4 divides (`BlkAligned`'s second case). -/
example {L : Linked} {E : EnvSpec} {u bl : Nat} (hT : L.target = Target.x86_64_linux)
    (hu : L.units[u]? = some nautil) (hres : L.resolve u "leftbit" = some bl)
    {log : List Event} {Q : State → Prop} {ws : List (BitVec 64)} {mN : Nat} {pos : Int} {bs : BlockId}
    {off : Nat} {m : Mem} {stk : List Frame} (hlen : ws.length = mN) (hm1 : 1 ≤ mN) (hm : 64 * mN < 2 ^ 31)
    (hp0 : -1 ≤ pos) (hp1 : pos < 64 * mN) (hok : MemOK m)
    (hS : IntsAt m bs off 8 false mN (fun i => (wordN ws i : Int)))
    (hLB : IntsAt m bl 0 4 true 256 (fun j => (lbN j : Int)))
    (hfix : ∀ blk, m.blocks bl = some blk → blk.align = 1 ∧ blk.addr = some 0x2000)
    (hk : ∀ (k : Cont) m₂ (a' : Act), a'.fn = nextDecl → Keeps m (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret (.int (nextC ws mN pos)) k a' stk m₂)) :
    Exec L E log Q (.stmt nextBody.body (.endBlock (List.range' m.next 3) .stop) (nPA u m.next) stk
      (pushArgs (L.declTy u) m nextBody.params.toList [.ptr (.blk bs off .whole), .int (mN : Int), .int pos])) :=
  nextSpecV (E := E) hT hu hres log Q ws mN pos bs off m stk hlen hm1 hm hp0 hp1 hok hS hLB
    (fun blk hb => .inr ⟨0x2000, (hfix blk hb).2, by decide⟩) hk

end VerifiedCC.Logic.VCG.Examples
