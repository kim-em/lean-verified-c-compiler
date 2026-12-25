/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Revcast.Link
import TrackerTheorems.Logic.Frame
import TrackerTheorems.Logic.Params
import TrackerTheorems.Logic.Bits
import TrackerTheorems.Logic.Observed
import VerifiedCCLogic.Arrays
import VerifiedCCLogic.AssignLv
import VerifiedCCLogic.PtrStmt
import VerifiedCCLogic.Cond
import VerifiedCCLogic.Rules

/-!
# Facts about `reverse`'s body

What `reverse`'s proof assumes of the link (`RvLink`); the activations
of its body (`RvA`: the parameters `s` and `len` and the locals `lo` and
`hi` in four consecutive blocks; a pass of the loop adds `t`); the
memory at its entry for a call `reverse(text + o, n)` (`rvEntry`); what
it assumes of the caller's memory: `text`'s block a live, writable,
private object of 31 bytes (`TxBlk`), whose bytes, read as `char`s, are
the values of a function `f` (`TxHas`), each a `char`'s (`Chars`); the
word reversed in place (`revF`), and the text after `j` swaps of the
loop (`swF`); and the values of the body's expressions: the pointer
locals' reads, `(char *)s`, an identity cast (C17 6.5.4p5), `(char *)s +
len - 1` (6.5.6p8), `*p` of a pointer into `text` (6.5.3.2p4), `lo <
hi` of two pointers into it (6.5.8p5), and `len < 2`.
-/

namespace TrackerTheorems.Revcast

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The link -/

/-- **What the proof of `reverse` assumes of the link**: unit `u`
defines `reverse`, with its type and parameter types compatible with
themselves (what a call checks). -/
structure RvLink (L : Linked) (u : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  defn : L.funDefIn u "reverse" = some (rvDecl, rvBody)
  compat : L.CompatTy u u (.function rvDecl.type) (.function rvFty)
  argCompatP : L.CompatTy u u tPC.ty tPC.ty
  argCompatI : L.CompatTy u u (.int .int) (.int .int)

/-! ### The text and the model -/

/-- **`text`'s block** (block 0): live, writable, private, of 31 bytes,
with no volatile bytes, of a declared type with no `const` bit. -/
def TxBlk (m : Mem) : Prop :=
  ∃ blk, m.blocks 0 = some blk ∧ blk.alive = true ∧ blk.kind = .object true ∧ blk.size = 31 ∧
    blockVolFree blk = true ∧ blk.shared = false ∧ blockConstFree blk = true

/-- **`text`'s bytes**: byte `x < 31`, read as a `char`, is `f x`. -/
def TxHas (m : Mem) (f : Nat → Int) : Prop := ∀ x, x < 31 → cellValAt m 0 x 1 true 1 = some (f x)

/-- The values of `f` are `char`s. -/
def Chars (f : Nat → Int) : Prop := ∀ x, -128 ≤ f x ∧ f x < 128

/-- **The `n` bytes from `o` reversed** in `f`. -/
def revF (f : Nat → Int) (o n : Nat) (x : Nat) : Int := if o ≤ x ∧ x < o + n then f (2 * o + n - 1 - x) else f x

/-- **The `n` bytes from `o` after `j` swaps** of `reverse`'s loop: the
first `j` and the last `j` of them exchanged. -/
def swF (f : Nat → Int) (o n j : Nat) (x : Nat) : Int :=
  if (o ≤ x ∧ x < o + j) ∨ (o + n - j ≤ x ∧ x < o + n) then f (2 * o + n - 1 - x) else f x

theorem revF_chars {f : Nat → Int} (h : Chars f) (o n : Nat) : Chars (revF f o n) := fun x => by
  unfold revF; split <;> exact h _

theorem swF_chars {f : Nat → Int} (h : Chars f) (o n j : Nat) : Chars (swF f o n j) := fun x => by
  unfold swF; split <;> exact h _

theorem swF_zero (f : Nat → Int) (o n : Nat) (x : Nat) : swF f o n 0 x = f x := by
  unfold swF; split
  · rename_i h; exfalso; omega
  · rfl

/-- After `n / 2` swaps the bytes are reversed. -/
theorem swF_half (f : Nat → Int) (o n : Nat) (x : Nat) : swF f o n (n / 2) x = revF f o n x := by
  unfold swF revF
  by_cases h1 : (o ≤ x ∧ x < o + n / 2) ∨ (o + n - n / 2 ≤ x ∧ x < o + n)
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
  · rw [ite_eq_right h1]
    by_cases h2 : o ≤ x ∧ x < o + n
    · rw [ite_eq_left h2]; congr 1; omega
    · rw [ite_eq_right h2]

/-- **A swap** of `reverse`'s loop, `2 * j + 1 < n`: the byte at `o + j`
becomes the one at `o + n - 1 - j`, and that one the old byte at
`o + j`. -/
theorem swF_succ (f : Nat → Int) {o n j : Nat} (hj : 2 * j + 1 < n) (x : Nat) :
    swF f o n (j + 1) x =
      if x = o + n - 1 - j then swF f o n j (o + j) else if x = o + j then swF f o n j (o + n - 1 - j)
        else swF f o n j x := by
  unfold swF
  by_cases e₁ : x = o + n - 1 - j
  · subst e₁
    rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_right (by omega)]
    congr 1; omega
  · rw [ite_eq_right e₁]
    by_cases e₂ : x = o + j
    · subst e₂
      rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_right (by omega)]
      congr 1; omega
    · rw [ite_eq_right e₂]
      by_cases h : (o ≤ x ∧ x < o + (j + 1)) ∨ (o + n - (j + 1) ≤ x ∧ x < o + n)
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

/-! ### The activations -/

/-- `reverse`'s activation, its parameters `s` and `len` in the blocks
`b` and `b + 1`. -/
abbrev rvAct (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u rvDecl rvBody) ["s", "len"] b

/-- The activation of `reverse`'s block: `lo` and `hi` in `b + 2` and
`b + 3`. -/
abbrev rvBAct (u : Nat) (b : BlockId) : Act := bindFrom (rvAct u b) ["lo", "hi"] (b + 2)

/-- `reverse`'s local `x`. -/
def rvLV (x : String) : LocalVar := ((Act.start 0 rvDecl rvBody).localVar x).get!

/-- **An activation of `reverse`'s block**: of unit `u`, `reverse`'s,
`s`, `len`, `lo` and `hi` in the blocks `b` to `b + 3`. -/
structure RvA (u : Nat) (b : BlockId) (A : Act) : Prop where
  unit : A.unit = u
  fn : A.fn = rvDecl
  body : A.body = rvBody
  s : A.locals "s" = some b
  len : A.locals "len" = some (b + 1)
  lo : A.locals "lo" = some (b + 2)
  hi : A.locals "hi" = some (b + 3)

/-- `reverse`'s names. -/
def rvNames : List String := ["s", "len", "lo", "hi", "t"]

section
variable {L : Linked} {u : Nat} {b c : BlockId} {A : Act}

theorem rvA_start : RvA u b (rvBAct u b) where
  unit := rfl
  fn := rfl
  body := rfl
  s := by simp [Act.bind, bindFrom]
  len := by simp [Act.bind, bindFrom]
  lo := by simp [Act.bind, bindFrom]
  hi := by simp [Act.bind, bindFrom]

/-- A pass's block binds `t`. -/
theorem RvA.pass (hA : RvA u b A) (c : BlockId) : RvA u b (bindFrom A ["t"] c) where
  unit := hA.unit
  fn := hA.fn
  body := hA.body
  s := by simp [Act.bind, bindFrom, hA.s]
  len := by simp [Act.bind, bindFrom, hA.len]
  lo := by simp [Act.bind, bindFrom, hA.lo]
  hi := by simp [Act.bind, bindFrom, hA.hi]

theorem pass_t : (bindFrom A ["t"] c).locals "t" = some c := by simp [Act.bind, bindFrom]

theorem RvA.lv_eq (hA : RvA u b A) {x : String} (hx : x ∈ rvNames) : A.localVar x = some (rvLV x) := by
  simp only [Act.localVar, hA.body, rvLV]
  simp only [rvNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem RvA.declVol (hA : RvA u b A) {x : String} (hx : x ∈ rvNames) :
    VerifiedCC.Logic.declVol ⟨L, A⟩ (.local x) = false := by
  simp only [VerifiedCC.Logic.declVol, hA.lv_eq hx]
  simp only [rvNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
end

section
variable {L : Linked} (hT : L.target = Target.x86_64_linux)
include hT

theorem rvLV_len : IntVar L.target (rvLV "len") 4 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem rvLV_t : IntVar L.target (rvLV "t") 1 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem rvLV_ptr {x : String} (hx : x = "lo" ∨ x = "hi") : PtrVar L.target (rvLV x) := by
  rw [hT]; rcases hx with rfl | rfl <;> exact PtrVar.x86 rfl (by intro _ _ _ h; cases h) rfl

theorem access_char {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tChar = some (.int 1 true, 1) := by rw [hT]; rfl
theorem access_pc {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tPC = some (.ptr, 8) := by rw [hT]; rfl
theorem access_int {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tInt = some (.int 4 true, 4) := by rw [hT]; rfl

theorem convInt_int {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) : convInt L.target .int x = x :=
  have hw : Target.x86_64_linux.intWidth .int = 32 := rfl
  convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hT, hw]; decide) (by rw [hT, hw]; simpa using h0)
    (by rw [hT, hw]; simpa using h1)
end

/-! ### The entry -/

/-- `reverse`'s parameters: a pointer and an `int`. -/
theorem rvBody_params : ∃ p₁ p₂, rvBody.params.toList = [p₁, p₂] ∧ PtrParam Target.x86_64_linux p₁ ∧
    IntParam Target.x86_64_linux p₂ 4 true :=
  ⟨_, _, rfl, PtrParam.x86 rfl rfl (by intro _ _ _ h; cases h) rfl, IntParam.x86 rfl rfl rfl (by simp [x86Ints])⟩

/-- The memory at `reverse`'s entry from the caller's `m`, for the call
`reverse(text + o, n)`. -/
abbrev rvEntry (L : Linked) (u : Nat) (m : Mem) (o : Nat) (n : Int) : Mem :=
  pushArgs (L.declTy u) m rvBody.params.toList [.ptr (.blk 0 o .whole), .int n]

section
variable {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux)
include hT

theorem rvArgs_fit (o : Nat) {n : Int} (h0 : -2 ^ 31 ≤ n) (h1 : n < 2 ^ 31) :
    ArgsFit L.target rvBody.params.toList [.ptr (.blk 0 o .whole), .int n] := by
  obtain ⟨p₁, p₂, he, h₁, h₂⟩ := rvBody_params
  rw [he, hT]; exact .ptr h₁ (.int h₂ (by simp only [Fits, ↓reduceIte]; omega) .nil)

/-- The facts of the entry memory the proof uses. -/
theorem rvEntry_facts (m : Mem) (o : Nat) {n : Int} (h0 : -2 ^ 31 ≤ n) (h1 : n < 2 ^ 31) :
    Pushed m (rvEntry L u m o n) 2 ∧ (rvEntry L u m o n).next = m.next + 2 ∧
      ptrCellAt (rvEntry L u m o n) m.next 0 8 = some (.blk 0 o .whole) ∧
      cellVal (rvEntry L u m o n) (m.next + 1) 4 true 4 = some n := by
  have hf := rvArgs_fit hT o h0 h1
  refine ⟨pushArgs_pushed hf m, pushArgs_next hf m, by simpa using (pushArgs_ptr hf m 0 (by simp) rfl).1, ?_⟩
  obtain ⟨p₁, p₂, he, h₁, h₂⟩ := rvBody_params
  have hf' : ArgsFit L.target [p₁, p₂] [.ptr (.blk 0 o .whole), .int n] := he ▸ hf
  have h₂' : IntParam L.target p₂ 4 true := hT ▸ h₂
  have := pushArgs_cell (dt := L.declTy u) hf' m 1 (by simp) (x := n) rfl (n := 4) (sg := true) h₂'
  simp only [rvEntry, he]
  simpa using this
end

/-! ### Values -/

/-- The pointer `k` elements of `sz` bytes back from one into a live
object (C17 6.5.6p8), within it or one past its end. -/
theorem ptrVal_ptrSub {X : Ctx} {m : Mem} {p i : Ast.Expr} {sz : Nat} {pt : QualType} {cat : ValueCat} {l : SrcPos}
    {b : BlockId} {off : Nat} {k : Int} {blk : Block} (hp : ptrVal X m p = some (.blk b off .whole))
    (hi : pureVal X m i = some k) (hblk : m.blocks b = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true)
    (hoff : off ≤ blk.size) (h0 : 0 ≤ (off : Int) - k * sz) (hle : (off : Int) - k * sz ≤ blk.size) :
    ptrVal X m (.mk (.ptrAdd p i sz true) pt cat l) = some (.blk b ((off : Int) - k * sz).toNat .whole) := by
  simp only [ptrVal, hp, hi]
  simp only [addPtr, hblk, hal, hobj, hoff, ite_true, Int.neg_mul, true_and]
  rw [ite_eq_left ⟨by omega, by omega⟩]
  congr 3

section
variable {L : Linked} {u : Nat} {b : BlockId} {A : Act} {M : Mem} (hT : L.target = Target.x86_64_linux)
  (hA : RvA u b A)
include hT hA

/-- `len`, read. -/
theorem pv_rdLen {v : Int} (hv : cellVal M (b + 1) 4 true 4 = some v) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, A⟩ M (rdL "len" l₁ l₂) = some v := by
  simp only [pureVal]
  rw [readVal_eq rfl (hA.declVol (by simp [rvNames])) (by simpa [refBlock] using hA.len) (access_int hT), hv]

/-- `t`, read, `t` in the block `c`. -/
theorem pv_rdT {c : BlockId} (hc : A.locals "t" = some c) {v : Int} (hv : cellVal M c 1 true 1 = some v)
    (l₁ l₂ : SrcPos) : pureVal ⟨L, A⟩ M (rdT l₁ l₂) = some v := by
  simp only [pureVal]
  rw [readVal_eq rfl (hA.declVol (by simp [rvNames])) (by simpa [refBlock] using hc) (access_char hT), hv]

/-- A pointer local of `reverse`'s, read whole. -/
theorem pv_rdP {x : String} (hx : x ∈ rvNames) {bx : BlockId} (hbx : A.locals x = some bx) {q : Ptr}
    (hq : ptrCellAt M bx 0 8 = some q) (l₁ l₂ : SrcPos) : ptrVal ⟨L, A⟩ M (rdP x l₁ l₂) = some q := by
  have ht : ptrTy tPC = true := rfl
  simp [ptrVal, readPtr, ht, hA.declVol (L := L) hx, refBlock, hbx, access_pc hT, hq]

/-- **`(char *)s`**, an identity cast: `s`'s pointer. -/
theorem pv_castS {q : Ptr} (hq : ptrCellAt M b 0 8 = some q) (l : List SrcPos) :
    ptrVal ⟨L, A⟩ M (castS l) = some q :=
  ptrVal_cast (pv_rdP hT hA (by simp [rvNames]) hA.s hq _ _) rfl

/-- **`(char *)s + len - 1`**, `s` at offset `o` of `text`'s block and
`len` holding `n ≥ 1`, `o + n ≤ 31`: the pointer to byte `o + n - 1`. -/
theorem pv_hiE (htx : TxBlk M) {o n : Nat} (hq : ptrCellAt M b 0 8 = some (.blk 0 o .whole))
    (hn : cellVal M (b + 1) 4 true 4 = some (n : Int)) (h1 : 1 ≤ n) (h31 : o + n ≤ 31) (lc ll : List SrcPos)
    (a c d : SrcPos) : ptrVal ⟨L, A⟩ M (hiE lc ll a c d) = some (.blk 0 (o + n - 1) .whole) := by
  obtain ⟨blk, hb, ha, hk, hs, -, -⟩ := htx
  have hobj : blk.isObject = true := by simp [Block.isObject, hk]
  have h₁ := ptrVal_ptrAdd (sz := 1) (pt := tPC) (cat := .rvalue) (l := a) (pv_castS hT hA hq lc)
    (pv_rdLen hT hA hn ll[0]! ll[1]!) hb ha hobj (by omega) (by omega) (by rw [hs]; omega)
  rw [show ((o : Int) + (n : Int) * ((1 : Nat) : Int)).toNat = o + n by omega] at h₁
  have h₂ := ptrVal_ptrSub (sz := 1) (pt := tPC) (cat := .rvalue) (l := d) (i := cK 1 c) (k := 1) h₁ rfl hb ha hobj
    (by omega) (by omega) (by rw [hs]; omega)
  rw [h₂]; congr 2; omega

/-- **`lo < hi`** of two pointers into `text`'s block: the comparison of
their offsets (C17 6.5.8p5). -/
theorem cv_loLtHi (htx : TxBlk M) {p q : Nat} (hp : ptrCellAt M (b + 2) 0 8 = some (.blk 0 p .whole))
    (hq : ptrCellAt M (b + 3) 0 8 = some (.blk 0 q .whole)) (l : List SrcPos) :
    condVal ⟨L, A⟩ M (loLtHi l) = some (if p < q then 1 else 0) := by
  obtain ⟨blk, hb, ha, hk, -⟩ := htx
  rw [condVal_ptrRel (.inl rfl) (pv_rdP hT hA (by simp [rvNames]) hA.lo hp _ _)
    (pv_rdP hT hA (by simp [rvNames]) hA.hi hq _ _) ⟨blk, hb, ha, by simp [Block.isObject, hk]⟩]
  simp [cmpNum]

omit hT hA in
/-- `*x` names no `volatile` object. -/
theorem volFree_star {x : String} (l : List SrcPos) : volFree ⟨L, A⟩ (starLv x l) = true := by
  simp [volFree, namedObj, ptrObj, pendAcc]

/-- **`*x`**, read, `x` a pointer local holding the pointer to byte `p`
of `text`'s block. -/
theorem pv_star {x : String} (hx : x ∈ rvNames) {bx : BlockId} (hbx : A.locals x = some bx) {p : Nat}
    (hq : ptrCellAt M bx 0 8 = some (.blk 0 p .whole)) (l : List SrcPos) :
    pureVal ⟨L, A⟩ M (starRd x l) = cellValAt M 0 p 1 true 1 :=
  pureVal_derefInt rfl (volFree_star [l[0]!, l[1]!, l[2]!]) (pv_rdP hT hA hx hbx hq _ _) (access_char hT)

/-- `*x`, as an lvalue: byte `p` of `text`'s block. -/
theorem lv_star {x : String} (hx : x ∈ rvNames) {bx : BlockId} (hbx : A.locals x = some bx) {p : Nat}
    (hq : ptrCellAt M bx 0 8 = some (.blk 0 p .whole)) (l : List SrcPos) :
    locVal ⟨L, A⟩ M (starLv x l) = some (.blk 0 p .whole) := by
  rw [locVal_deref]; exact pv_rdP hT hA hx hbx hq _ _
end

/-! ### `text`'s block -/

theorem TxBlk.of_blocks {m m' : Mem} (h : TxBlk m) (e : m'.blocks 0 = m.blocks 0) : TxBlk m' := by
  obtain ⟨blk, hb, hr⟩ := h; exact ⟨blk, e.trans hb, hr⟩

theorem TxHas.of_blocks {m m' : Mem} {f : Nat → Int} (h : TxHas m f) (e : m'.blocks 0 = m.blocks 0) : TxHas m' f :=
  fun x hx => by rw [cellValAt_eqB e]; exact h x hx

theorem TxBlk.setMem {m : Mem} (h : TxBlk m) (off : Nat) (bs : List AByte) : TxBlk (setMem m 0 off bs) := by
  obtain ⟨blk, hb, ha, hk, hs, hv, hsh, hcf⟩ := h
  exact ⟨_, setMem_blocks_self hb, by simpa [Mem.setBytes] using ha, by simpa [Mem.setBytes] using hk,
    by simpa [Mem.setBytes] using hs, by simpa [Mem.setBytes, blockVolFree] using hv, by simpa [Mem.setBytes] using hsh,
    by simpa [Mem.setBytes, blockConstFree] using hcf⟩

theorem TxBlk.priv {m : Mem} (h : TxBlk m) : ∀ blk, m.blocks 0 = some blk → blk.shared = false := by
  obtain ⟨blk, hb, -, -, -, -, hs, -⟩ := h
  intro blk' hb'; rw [hb] at hb'; cases hb'; exact hs

/-- A byte of `text` is a writable one-byte slot. -/
theorem TxBlk.slot {m : Mem} (h : TxBlk m) {i : Nat} (hi : i < 31) : SlotAt m 0 i 1 1 := by
  obtain ⟨blk, hb, ha, hk, hs, hv, -, hcf⟩ := h
  exact ⟨blk, hb, ⟨by decide, ha, by simp [Block.isObject, hk], by omega, .inl (Nat.one_dvd _), Nat.one_dvd _, by decide, hv⟩,
    writableBytes_of_blockConstFree (by simp [Block.isWritable, hk]) hcf _ _⟩

theorem TxBlk.alive {m : Mem} (h : TxBlk m) : m.isAlive 0 := by
  obtain ⟨blk, hb, ha, -⟩ := h; exact ⟨blk, hb, ha⟩

/-- **A byte written** into `text`: `TxHas` of the function with the
value at `x` changed. -/
theorem TxHas.write {m : Mem} {f : Nat → Int} (h : TxHas m f) (htx : TxBlk m) {x : Nat} (hx : x < 31) {v : Int}
    (hv : -128 ≤ v ∧ v < 128) :
    TxHas (setMem m 0 x ((bytesOfInt 1 v).map VerifiedCC.C.AByte.int)) (fun y => if y = x then v else f y) := by
  intro y hy
  have hbs : ((bytesOfInt 1 v).map VerifiedCC.C.AByte.int).length = 1 := by simp [bytesOfInt]
  by_cases e : y = x
  · subst e
    rw [cellValAt_setMem_self (htx.slot hx).readAt]
    simp only [ite_true]
    congr 1
    exact wrapInt_signed (n := 1) (by simp; omega) (by simp; omega) (by decide)
  · rw [cellValAt_setMem_disjoint (by rw [hbs]; omega)]
    simp only [e, ite_false]
    exact h y hy

end TrackerTheorems.Revcast
