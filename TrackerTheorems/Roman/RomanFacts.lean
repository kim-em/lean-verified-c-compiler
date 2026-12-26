/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.RomanBody
import TrackerTheorems.Roman.PrintFacts
import TrackerTheorems.Roman.Model
import TrackerTheorems.Roman.Start
import TrackerTheorems.Logic.WrIn
import VerifiedCCLogic.Arrays
import VerifiedCCLogic.Rules
import VerifiedCCLogic.Compound
import VerifiedCCLogic.SubVals

/-!
# Facts about `roman`'s body

What `roman`'s proof assumes of the link (`RmLink`); the activations of
its body (`RmA`: the parameters `n` and `out` and the locals `len`,
`place` and `unit` in five consecutive blocks; a pass of the loop adds
`d`); the memory at its entry for a call `roman(n, buf)` (`rmEntry`);
what it assumes of the caller's memory: `letters`' block holding
`"IVXLCDM"` (`LetBlock`) and `buf`'s a live, writable, private object of
at least 16 bytes (`BufBlk`); what the first bytes of `buf` hold
(`BufHas`); and the values of the body's expressions (C17 6.5.5p6: `/`
truncates, here of non-negative operands; 6.5.8p6, 6.5.9p3: a
comparison is 1 or 0).
-/

namespace TrackerTheorems.Roman

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The link -/

/-- **What the proof of `roman` assumes of the link**: unit `u` is
`program` and defines `roman`, with its type and parameter types
compatible with themselves (what a call checks), and `letters` resolves
to the block `bl`. -/
structure RmLink (L : Linked) (u bl : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  defn : L.funDefIn u "roman" = some (rmDecl, rmBody)
  compat : L.CompatTy u u (.function rmDecl.type) (.function rmFty)
  argCompatI : L.CompatTy u u (.int .int) (.int .int)
  argCompatP : L.CompatTy u u tPC.ty tPC.ty
  resolveL : L.resolve u "letters" = some bl
  unit : L.units[u]? = some program

/-! ### The activations -/

/-- `roman`'s activation, its parameters `n` and `out` in the blocks `b`
and `b + 1`. -/
abbrev rmAct (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u rmDecl rmBody) ["n", "out"] b

/-- The activation of `roman`'s block: `len`, `place` and `unit` in
`b + 2`, `b + 3` and `b + 4`. -/
abbrev rmBAct (u : Nat) (b : BlockId) : Act := bindFrom (rmAct u b) ["len", "place", "unit"] (b + 2)

/-- `roman`'s local `x`. -/
def rmLV (x : String) : LocalVar := ((Act.start 0 rmDecl rmBody).localVar x).get!

/-- **An activation of `roman`'s block** (module documentation): of unit
`u`, `roman`'s, `n`, `out`, `len`, `place` and `unit` in the blocks `b`
to `b + 4`. -/
structure RmA (u : Nat) (b : BlockId) (A : Act) : Prop where
  unit : A.unit = u
  fn : A.fn = rmDecl
  body : A.body = rmBody
  n : A.locals "n" = some b
  out : A.locals "out" = some (b + 1)
  len : A.locals "len" = some (b + 2)
  place : A.locals "place" = some (b + 3)
  uni : A.locals "unit" = some (b + 4)

/-- `roman`'s names. -/
def rmNames : List String := ["n", "out", "len", "place", "unit", "d"]

section
variable {L : Linked} {u : Nat} {b c : BlockId} {A : Act}

theorem rmA_start : RmA u b (rmBAct u b) where
  unit := rfl
  fn := rfl
  body := rfl
  n := by simp [Act.bind, bindFrom]
  out := by simp [Act.bind, bindFrom]
  len := by simp [Act.bind, bindFrom]
  place := by simp [Act.bind, bindFrom]
  uni := by simp [Act.bind, bindFrom]

/-- A pass's block binds `d`. -/
theorem RmA.pass (hA : RmA u b A) (c : BlockId) : RmA u b (bindFrom A ["d"] c) where
  unit := hA.unit
  fn := hA.fn
  body := hA.body
  n := by simp [Act.bind, bindFrom, hA.n]
  out := by simp [Act.bind, bindFrom, hA.out]
  len := by simp [Act.bind, bindFrom, hA.len]
  place := by simp [Act.bind, bindFrom, hA.place]
  uni := by simp [Act.bind, bindFrom, hA.uni]

theorem pass_d : (bindFrom A ["d"] c).locals "d" = some c := by simp [Act.bind, bindFrom]

theorem RmA.lv_eq (hA : RmA u b A) {x : String} (hx : x ∈ rmNames) : A.localVar x = some (rmLV x) := by
  simp only [Act.localVar, hA.body, rmLV]
  simp only [rmNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem RmA.declVol (hA : RmA u b A) {x : String} (hx : x ∈ rmNames) :
    VerifiedCC.Logic.declVol ⟨L, A⟩ (.local x) = false := by
  simp only [VerifiedCC.Logic.declVol, hA.lv_eq hx]
  simp only [rmNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
end

section
variable {L : Linked} (hT : L.target = Target.x86_64_linux)
include hT

theorem rmLV_int {x : String} (hx : x = "n" ∨ x = "len" ∨ x = "place" ∨ x = "unit" ∨ x = "d") :
    IntVar L.target (rmLV x) 4 true := by
  rw [hT]; rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem rmLV_out : PtrVar L.target (rmLV "out") := by
  rw [hT]; exact PtrVar.x86 rfl (by intro _ _ _ h; cases h) rfl

theorem access_char {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tChar = some (.int 1 true, 1) := by rw [hT]; rfl
theorem access_cchar {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tCC = some (.int 1 true, 1) := by rw [hT]; rfl
theorem access_pc {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tPC = some (.ptr, 8) := by rw [hT]; rfl
end

/-! ### The entry -/

/-- The memory at `roman`'s entry from the caller's `m`, for the call
`roman(n, buf)` with `buf` the start of block `bd`. -/
abbrev rmEntry (L : Linked) (u : Nat) (m : Mem) (n : Int) (bd : BlockId) : Mem :=
  pushArgs (L.declTy u) m rmBody.params.toList [.int n, .ptr (.blk bd 0 .whole)]

section
variable {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux)
include hT

theorem rmArgs_fit {n : Int} (h0 : -2 ^ 31 ≤ n) (h1 : n < 2 ^ 31) (bd : BlockId) :
    ArgsFit L.target rmBody.params.toList [.int n, .ptr (.blk bd 0 .whole)] := by
  obtain ⟨p₁, p₂, he, h₁, h₂⟩ := rmBody_params
  rw [he, hT]; exact .int h₁ (by simp only [Fits, ↓reduceIte]; omega) (.ptr h₂ .nil)

/-- The facts of the entry memory the proof uses. -/
theorem rmEntry_facts {n : Int} (h0 : -2 ^ 31 ≤ n) (h1 : n < 2 ^ 31) (m : Mem) (bd : BlockId) :
    Pushed m (rmEntry L u m n bd) 2 ∧ (rmEntry L u m n bd).next = m.next + 2 ∧
      cellVal (rmEntry L u m n bd) m.next 4 true 4 = some n ∧
      ptrCellAt (rmEntry L u m n bd) (m.next + 1) 0 8 = some (.blk bd 0 .whole) := by
  have hf := rmArgs_fit hT h0 h1 bd
  refine ⟨pushArgs_pushed hf m, pushArgs_next hf m, ?_, ?_⟩
  · obtain ⟨p₁, p₂, he, h₁, h₂⟩ := rmBody_params
    have hf' : ArgsFit L.target [p₁, p₂] [.int n, .ptr (.blk bd 0 .whole)] := he ▸ hf
    have h₁' : IntParam L.target p₁ 4 true := hT ▸ h₁
    have := pushArgs_cell (dt := L.declTy u) hf' m 0 (by simp) (x := n) rfl (n := 4) (sg := true) h₁'
    simp only [rmEntry, he]
    simpa using this
  · simpa using (pushArgs_ptr hf m 1 (by simp) rfl).1
end

/-! ### The caller's blocks -/

/-- **`letters`' block** `bl`: live, of 8 bytes aligned to 1, with no
volatile bytes, holding `"IVXLCDM"` and its null, and of a declared
type with a `const` bit (`blockConstFree` false). -/
def LetBlock (bl : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bl = some blk ∧ blk.alive = true ∧ blk.kind = .object true ∧ blk.size = 8 ∧ blk.align = 1 ∧
    blockVolFree blk = true ∧ Mem.getBytes blk 0 8 = lrBytes ∧ blockConstFree blk = false

theorem LetBlock.of_blocks {bl : BlockId} {m m' : Mem} (h : LetBlock bl m) (e : m'.blocks bl = m.blocks bl) :
    LetBlock bl m' := by
  obtain ⟨blk, hb, hr⟩ := h; exact ⟨blk, e.trans hb, hr⟩

/-- **`buf`'s block** `bd`: live, writable, private, of at least 16
bytes, with no volatile bytes, of a declared type with no `const` bit. -/
def BufBlk (bd : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bd = some blk ∧ blk.alive = true ∧ blk.kind = .object true ∧ 16 ≤ blk.size ∧
    blockVolFree blk = true ∧ blk.shared = false ∧ blockConstFree blk = true

theorem BufBlk.of_blocks {bd : BlockId} {m m' : Mem} (h : BufBlk bd m) (e : m'.blocks bd = m.blocks bd) :
    BufBlk bd m' := by
  obtain ⟨blk, hb, hr⟩ := h; exact ⟨blk, e.trans hb, hr⟩

theorem BufBlk.wrIn {bd : BlockId} {m m' : Mem} (h : BufBlk bd m) (hw : WrIn bd m m') : BufBlk bd m' := by
  obtain ⟨blk, hb, ha, hk, hs, hv, hsh, hcf⟩ := h
  obtain ⟨blk', hb', he⟩ := hw.flags hb
  rw [← he] at ha hk hs hv hsh hcf
  exact ⟨blk', hb', ha, hk, hs, hv, hsh, hcf⟩

theorem BufBlk.priv {bd : BlockId} {m : Mem} (h : BufBlk bd m) : ∀ blk, m.blocks bd = some blk → blk.shared = false := by
  obtain ⟨blk, hb, -, -, -, -, hs, -⟩ := h
  intro blk' hb'; rw [hb] at hb'; cases hb'; exact hs

/-- A byte of `buf` is a writable one-byte slot. -/
theorem BufBlk.slot {bd : BlockId} {m : Mem} (h : BufBlk bd m) {i : Nat} (hi : i < 16) : SlotAt m bd i 1 1 := by
  obtain ⟨blk, hb, ha, hk, hs, hv, -, hcf⟩ := h
  exact ⟨blk, hb, ⟨by decide, ha, by simp [Block.isObject, hk], by omega, .inl (Nat.one_dvd _), Nat.one_dvd _, by decide, hv⟩,
    writableBytes_of_blockConstFree (by simp [Block.isWritable, hk]) hcf _ _⟩

/-- **The first bytes of `buf` hold the text `t`**: byte `i` read as a
`char` is the code of `t`'s character `i`. -/
def BufHas (bd : BlockId) (m : Mem) (t : List Char) : Prop :=
  ∀ i (hi : i < t.length), cellValAt m bd i 1 true 1 = some ((t[i]'hi).toNat : Int)

/-! ### Values -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {A : Act} {M : Mem} (hT : L.target = Target.x86_64_linux)
  (hA : RmA u b A)
include hT

omit hT in
theorem pv_cK (k : Int) (l : SrcPos) : pureVal ⟨L, A⟩ M (cK k l) = some k := rfl

include hA in
/-- The value of an `int` local of `roman`'s. -/
theorem pv_rdL {x : String} (hx : x ∈ rmNames) {c : BlockId} (hc : A.locals x = some c) {v : Int}
    (hv : cellVal M c 4 true 4 = some v) (l₁ l₂ : SrcPos) : pureVal ⟨L, A⟩ M (rdL x l₁ l₂) = some v := by
  simp only [pureVal]
  rw [readVal_eq rfl (hA.declVol hx) (by simpa [refBlock] using hc) (access_int hT), hv]

omit hT in
theorem pv_arith {o : ArithOp} {e₁ e₂ : Ast.Expr} {x y : Int} (h₁ : pureVal ⟨L, A⟩ M e₁ = some x)
    (h₂ : pureVal ⟨L, A⟩ M e₂ = some y) (ht₁ : e₁.ty = tInt) (ht₂ : e₂.ty = tInt) (l : SrcPos) :
    pureVal ⟨L, A⟩ M (.mk (.arith o (.signed 32) e₁ e₂ false) tInt .rvalue l) = intArith o true 32 x y := by
  rw [pureVal]; simp [h₁, h₂, ht₁, ht₂, arithIntOf, intTy_tInt]

omit hT in
theorem pv_cmp {o : CmpOp} {e₁ e₂ : Ast.Expr} {x y : Int} (h₁ : pureVal ⟨L, A⟩ M e₁ = some x)
    (h₂ : pureVal ⟨L, A⟩ M e₂ = some y) (ht₁ : e₁.ty = tInt) (ht₂ : e₂.ty = tInt) (l : SrcPos) :
    pureVal ⟨L, A⟩ M (.mk (.cmp o (.signed 32) e₁ e₂ false) tInt .rvalue l) = some (if cmpNum o x y then 1 else 0) := by
  rw [pureVal]; simp [h₁, h₂, ht₁, ht₂, cmpIsInt, intTy_tInt]

/-- `place + k`. -/
theorem pv_placeK (hA : RmA u b A) {p k : Int} (hp : cellVal M (b + 3) 4 true 4 = some p) (hk : FitsSigned 32 (p + k))
    (l : List SrcPos) : pureVal ⟨L, A⟩ M (placeK k l) = some (p + k) := by
  rw [placeK, pv_arith (pv_rdL hT hA (by simp [rmNames]) hA.place hp _ _) (pv_cK k _) rfl rfl]
  exact intArith_add_signed hk

omit hT in
/-- `e op k`, `e` an `int`. -/
theorem pv_cmpK {o : CmpOp} {e : Ast.Expr} {x : Int} (h : pureVal ⟨L, A⟩ M e = some x) (ht : e.ty = tInt) (k : Int)
    (l : List SrcPos) : pureVal ⟨L, A⟩ M (cmpK o e k l) = some (if cmpNum o x k then 1 else 0) :=
  pv_cmp h (pv_cK k _) ht rfl _
end

end TrackerTheorems.Roman
