/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Words.Body
import TrackerTheorems.Words.Model
import TrackerTheorems.Logic.CallVal
import TrackerTheorems.Logic.Bits
import VerifiedCCLogic.Arrays
import VerifiedCCLogic.Rules
import VerifiedCCLogic.IncDec

/-!
# Facts about `checksum`'s body

What `checksum`'s proof assumes of the link (`CkLink`), with which
`bytes_of` is a cast function (`CkLink.castFn`: its body returns its
parameter converted to `const unsigned char *`, C17 6.3.2.3p7); the
activations of `checksum`'s body and of its loop's body, their locals'
blocks and types; what the caller's array of words is (`DataBlock`: an
object of at least 32 bytes aligned to a multiple of 16, word `k` the
`unsigned` `word k` at byte `4 k`); and the values the body computes:

* `argVals_elemP`: `&data[i]`, the argument of `bytes_of`, is the
  pointer `4 i` bytes into the array's block (C17 6.5.3.2p3, 6.5.6p8);
* `ptrVal_castB`: `(const unsigned *)b`, for `b` holding that pointer,
  is the same pointer (6.3.2.3p7: it is aligned for `unsigned`);
* `pureVal_stepE`: `(s << 5 | s >> 27) ^ *w` is `step s (word i)`
  (6.5.7p4–5, 6.5.11, 6.5.12; the `unsigned` arithmetic modulo `2 ^ 32`,
  6.2.5p9, `unsigned` being 32 bits on the x86-64 Linux target).
-/

namespace TrackerTheorems.Words

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Common LeanCFrontend
  LeanCFrontend.Ast

/-! ### The link -/

/-- **What the proof of `checksum` assumes of the link**: unit `u`
defines `bytes_of` and `checksum`, `bytes_of`'s block is `bb`, with
their types and parameter types compatible with themselves (what a call
checks). That the blocks are live is `BoBlock`'s (for the call of
`bytes_of`) and `CkBlock`'s (for `checksum`), which `CkInv` combines. -/
structure CkLink (L : Linked) (u bb : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  defnBo : L.funDefIn u "bytes_of" = some (boDecl, boBody)
  defnCk : L.funDefIn u "checksum" = some (ckDecl, ckBody)
  compatBo : L.CompatTy u u (.function boDecl.type) (.function boFty)
  compatCk : L.CompatTy u u (.function ckDecl.type) (.function ckFty)
  argCompatP : L.CompatTy u u tPcU.ty tPcU.ty
  argCompatI : L.CompatTy u u (.int .int) (.int .int)
  resolveBo : L.resolve u "bytes_of" = some bb

/-- **`bytes_of` is a cast function** (`CastFn`): its body returns its
parameter `w`, a `const unsigned *`, converted to `const unsigned char *`. -/
theorem CkLink.castFn {L : Linked} {u bb : Nat} (hL : CkLink L u bb) :
    CastFn L u "bytes_of" boDecl boBody "w" tPcU tPcUC tcU tcUC where
  target := hL.target
  defn := hL.defnBo
  type := boDecl_type
  compat := hL.compatBo
  argCompat := hL.argCompatP
  hasVol := boBody_hasVolParam
  noret := boDecl_noreturn L
  param := by
    obtain ⟨p₁, h1, h2, h3, h4⟩ := boBody_param
    exact ⟨p₁, h1, hL.target ▸ h2, h3, h4⟩
  vol _ := rfl
  ptr := rfl
  access := by rw [hL.target]; rfl
  tP_ty := rfl
  tR_ty := rfl
  body_eq := boBody_body

/-- `bytes_of`'s block, live, in `m`. -/
abbrev BoBlock (u : Nat) (bb : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bb = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "bytes_of"

/-- **The caller's array of words**: block `bd` an object of at least 32
bytes, aligned to a multiple of 16, live, writable, with no volatile
bytes (`CellAt`), its `unsigned` at byte `4 k` the word `word k`, for
`k < 8`. -/
def DataBlock (bd : BlockId) (m : Mem) : Prop :=
  CellAt m bd 32 16 ∧ ∀ k, k < 8 → cellValAt m bd (4 * k) 4 false 4 = some (word k : Int)

theorem DataBlock.of_blocks {bd : BlockId} {m m' : Mem} (h : DataBlock bd m) (he : m'.blocks bd = m.blocks bd) :
    DataBlock bd m' := by
  obtain ⟨⟨blk, hb, hok⟩, hw⟩ := h
  refine ⟨⟨blk, he.trans hb, hok⟩, fun k hk => ?_⟩
  rw [← hw k hk]; simp only [cellValAt, he]

/-- Word `k < 8` is an `unsigned` (by a case split on `k`, evaluated at
each concrete value). -/
theorem word_lt {k : Nat} (hk : k < 8) : word k < 2 ^ 32 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first | decide | omega

/-- Word `k < 8` is the value `main` stores, `0x9e3779b9u * (k + 1)`
modulo `2 ^ 32` (by evaluation). -/
theorem word_val {k : Nat} (hk : k < 8) : (2654435769 * ((k : Int) + 1)) % 2 ^ 32 = (word k : Int) := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first | decide | omega

/-! ### The activations -/

/-- `checksum`'s activation, its parameters `data` and `n` in the blocks
`b` and `b + 1`. -/
abbrev ckAct (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u ckDecl ckBody) ["data", "n"] b

/-- The activation of `checksum`'s block: `s` and `i` in `b + 2` and
`b + 3`. -/
abbrev ckBAct (u : Nat) (b : BlockId) : Act := bindFrom (ckAct u b) ["s", "i"] (b + 2)

/-- The activation of the loop's body from the loop's `A`: `b` and `w`
in `c` and `c + 1`. -/
abbrev ckIAct (A : Act) (c : BlockId) : Act := bindFrom A ["b", "w"] c

/-- The memory at `checksum`'s entry from the caller's `m`, for the call
`checksum(data, 8)` with `data` the start of block `bd`. -/
abbrev ckEntry (L : Linked) (u : Nat) (m : Mem) (bd : BlockId) : Mem :=
  pushArgs (L.declTy u) m ckBody.params.toList [.ptr (.blk bd 0 .whole), .int 8]

/-- `checksum`'s local `x`. -/
def ckLV (x : String) : LocalVar := ((Act.start 0 ckDecl ckBody).localVar x).get!

/-- **An activation of `checksum`'s block** (between passes of its loop the
activation still maps `b` and `w` to the previous pass's blocks, then
dead; re-entering the loop body rebinds them to fresh blocks, `Act.bind`
replacing the entries, C17 6.2.4p6): of unit
`u`, `checksum`'s, its parameters `data` and `n` in the blocks `b` and
`b + 1`, its locals `s` and `i` in `b + 2` and `b + 3`. -/
structure CkA (u : Nat) (b : BlockId) (A : Act) : Prop where
  unit : A.unit = u
  fn : A.fn = ckDecl
  body : A.body = ckBody
  data : A.locals "data" = some b
  n : A.locals "n" = some (b + 1)
  s : A.locals "s" = some (b + 2)
  i : A.locals "i" = some (b + 3)

section
variable {L : Linked} {u : Nat} {b c : BlockId} {A : Act}

theorem ckA_start : CkA u b (ckBAct u b) where
  unit := rfl
  fn := rfl
  body := rfl
  data := by simp [Act.bind, bindFrom]
  n := by simp [Act.bind, bindFrom]
  s := by simp [Act.bind, bindFrom]
  i := by simp [Act.bind, bindFrom]

theorem CkA.inner (hA : CkA u b A) (c : BlockId) : CkA u b (ckIAct A c) where
  unit := hA.unit
  fn := hA.fn
  body := hA.body
  data := by simp [Act.bind, bindFrom, hA.data]
  n := by simp [Act.bind, bindFrom, hA.n]
  s := by simp [Act.bind, bindFrom, hA.s]
  i := by simp [Act.bind, bindFrom, hA.i]

theorem ckIAct_b : (ckIAct A c).locals "b" = some c := by simp [Act.bind, bindFrom]
theorem ckIAct_w : (ckIAct A c).locals "w" = some (c + 1) := by simp [Act.bind, bindFrom]

theorem CkA.lv_eq (hA : CkA u b A) {x : String} (hx : x = "data" ∨ x = "n" ∨ x = "s" ∨ x = "i" ∨ x = "b" ∨ x = "w") :
    A.localVar x = some (ckLV x) := by
  simp only [Act.localVar, hA.body, ckLV]
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem CkA.declVol (hA : CkA u b A) {x : String}
    (hx : x = "data" ∨ x = "n" ∨ x = "s" ∨ x = "i" ∨ x = "b" ∨ x = "w") :
    VerifiedCC.Logic.declVol ⟨L, A⟩ (.local x) = false := by
  simp only [VerifiedCC.Logic.declVol, hA.lv_eq hx]
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
end

section
variable {L : Linked}

theorem ckLV_s_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (ckLV "s") 4 false := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])
theorem ckLV_i_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (ckLV "i") 4 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])
theorem ckLV_b_ptr (hT : L.target = Target.x86_64_linux) : PtrVar L.target (ckLV "b") := by
  rw [hT]; exact PtrVar.x86 rfl (by intro _ _ _ h; cases h) rfl
theorem ckLV_w_ptr (hT : L.target = Target.x86_64_linux) : PtrVar L.target (ckLV "w") := by
  rw [hT]; exact PtrVar.x86 rfl (by intro _ _ _ h; cases h) rfl

theorem access_tI {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tI = some (.int 4 true, 4) := by
  rw [hT]; rfl
theorem access_tU {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tU = some (.int 4 false, 4) := by
  rw [hT]; rfl
theorem access_tcU {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tcU = some (.int 4 false, 4) := by
  rw [hT]; rfl
theorem access_tPcU {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tPcU = some (.ptr, 8) := by
  rw [hT]; rfl
theorem access_tPcUC {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tPcUC = some (.ptr, 8) := by
  rw [hT]; rfl

theorem convInt_uint (hT : L.target = Target.x86_64_linux) {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 32) :
    convInt L.target .uint x = x := by
  have hw : L.target.intWidth .uint = 32 := by rw [hT]; rfl
  exact convInt_unsigned (by decide) (by rw [hT]; rfl) h0 (by rw [hw]; exact h1)

theorem convInt_int (hT : L.target = Target.x86_64_linux) {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    convInt L.target .int x = x := by
  have hw : L.target.intWidth .int = 32 := by rw [hT]; rfl
  exact convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hw]; decide) (by rw [hw]; simpa using h0)
    (by rw [hw]; simpa using h1)
end

/-! ### The values -/

section
variable {X : Ctx} {m : Mem}

theorem pureVal_opU {o : ArithOp} {a b : Ast.Expr} {l : SrcPos} {x y : Int} (ha : pureVal X m a = some x)
    (hb : pureVal X m b = some y) (hta : intTy a.ty = true) (htb : intTy b.ty = true) :
    pureVal X m (opU o a b l) = intArith o false 32 x y := by
  rw [pureVal]; simp [ha, hb, hta, htb, arithIntOf]

theorem pureVal_rdInt {x : String} {t : QualType} {l₁ l₂ : SrcPos} {bx : BlockId} {n : Nat} {s : Bool} {al : Nat}
    {v : Int} (ht : intTy t = true) (hd : declVol X (.local x) = false) (hb : refBlock X (.local x) = some bx)
    (ha : accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al)) (hc : cellVal m bx n s al = some v) :
    pureVal X m (rdV x t l₁ l₂) = some v := by
  simp only [pureVal]; rw [readVal_eq ht hd hb ha, hc]
end

theorem intArith_shl5 (s : Nat) : intArith .shl false 32 (s : Int) 5 = some ((u32 (s <<< 5) : Nat) : Int) := by
  simp [intArith, wrapU, Nat.shiftLeft_eq]

theorem intArith_shr27 (s : Nat) : intArith .shr false 32 (s : Int) 27 = some ((s >>> 27 : Nat) : Int) := by
  simp [intArith, Nat.shiftRight_eq_div_pow]

theorem rotl_lt (s : Nat) (hs : s < 2 ^ 32) : rotl32 5 s < 2 ^ 32 :=
  Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) (by rw [Nat.shiftRight_eq_div_pow]; omega)

theorem step_lt {s w : Nat} (hs : s < 2 ^ 32) (hw : w < 2 ^ 32) : step s w < 2 ^ 32 :=
  Nat.xor_lt_two_pow (rotl_lt s hs) hw

theorem intArith_rotl {s : Nat} (hs : s < 2 ^ 32) :
    intArith .bitOr false 32 ((u32 (s <<< 5) : Nat) : Int) ((s >>> 27 : Nat) : Int) = some ((rotl32 5 s : Nat) : Int) := by
  simp only [intArith]
  rw [bitOr_nat (Nat.mod_lt _ (by decide)) (by rw [Nat.shiftRight_eq_div_pow]; omega)]; rfl

theorem intArith_step {s w : Nat} (hs : s < 2 ^ 32) (hw : w < 2 ^ 32) :
    intArith .bitXor false 32 ((rotl32 5 s : Nat) : Int) (w : Int) = some ((step s w : Nat) : Int) := by
  simp only [intArith]; rw [bitXor_nat (rotl_lt s hs) hw]; rfl

theorem sumTo_succ (j : Nat) : sumTo (j + 1) = step (sumTo j) (word j) := by
  simp [sumTo, List.range_succ, List.foldl_append]

theorem sumTo_lt : ∀ {j : Nat}, j ≤ 8 → sumTo j < 2 ^ 32
  | 0, _ => by decide
  | j + 1, hj => by rw [sumTo_succ]; exact step_lt (sumTo_lt (by omega)) (word_lt (by omega))

section
variable {L : Linked} {u : Nat} {b c : BlockId} {A : Act} {M : Mem} (hT : L.target = Target.x86_64_linux)
  (hA : CkA u b A)
include hT hA

/-- **`(s << 5 | s >> 27) ^ *w`** is `step s v`, for `s`'s cell holding
`s` and `w`'s the eight fragments of the pointer `4 i` bytes into the
array's block (`ptrCellAt`), whose
word `i` is `v`. -/
theorem pureVal_stepE {s v : Nat} (hs : cellVal M (b + 2) 4 false 4 = some (s : Int)) (hs32 : s < 2 ^ 32)
    {bd : BlockId} {o : Nat} (hw : ptrCellAt M (c + 1) 0 8 = some (.blk bd o .whole))
    (hv : cellValAt M bd o 4 false 4 = some (v : Int)) (hv32 : v < 2 ^ 32) (l lw : List SrcPos) :
    pureVal ⟨L, ckIAct A c⟩ M (stepE l lw) = some ((step s v : Nat) : Int) := by
  have hrs : ∀ l₁ l₂, pureVal ⟨L, ckIAct A c⟩ M (rdV "s" tU l₁ l₂) = some (s : Int) := fun l₁ l₂ =>
    pureVal_rdInt rfl ((hA.inner c).declVol (by simp)) (by simp [refBlock, (hA.inner c).s]) (access_tU hT) hs
  have hshl := pureVal_opU (X := ⟨L, ckIAct A c⟩) (m := M) (o := .shl) (l := l[3]!) (hrs l[0]! l[1]!)
    (show pureVal _ M (cI 5 l[2]!) = some 5 from rfl) rfl rfl
  have hshr := pureVal_opU (X := ⟨L, ckIAct A c⟩) (m := M) (o := .shr) (l := l[7]!) (hrs l[4]! l[5]!)
    (show pureVal _ M (cI 27 l[6]!) = some 27 from rfl) rfl rfl
  rw [intArith_shl5] at hshl
  rw [intArith_shr27] at hshr
  have hor := pureVal_opU (X := ⟨L, ckIAct A c⟩) (m := M) (o := .bitOr) (l := l[8]!) hshl hshr rfl rfl
  rw [intArith_rotl hs32] at hor
  have hpw : ptrVal ⟨L, ckIAct A c⟩ M (rdV "w" tPcU lw[0]! lw[1]!) = some (.blk bd o .whole) :=
    ptrVal_rdLocal rfl ((hA.inner c).declVol (by simp)) (by simp [refBlock, ckIAct_w]) (access_tPcU hT) hw
  have hst : pureVal ⟨L, ckIAct A c⟩ M (starW lw) = some (v : Int) := by
    rw [pureVal_derefInt rfl (by simp [volFree, namedObj, ptrObj]) hpw (access_tcU hT), hv]
  have hx := pureVal_opU (X := ⟨L, ckIAct A c⟩) (m := M) (o := .bitXor) (l := l[9]!) hor hst rfl rfl
  rw [intArith_step hs32 hv32] at hx
  exact hx

/-- **`&data[i]`**, the argument of `bytes_of`, is the pointer `4 i`
bytes into the array's block, for `data`'s cell holding the fragments
of a pointer to the array's start (`ptrCellAt`), `i`'s holding `i < 8`,
and the array's block a live, writable object of at least 32 bytes,
aligned to 16 by its recorded alignment or its fixed address (`CellAt`,
`BlkAligned`; a read-only array is not covered). -/
theorem argVals_elemP {bd : BlockId} {i : Nat} (hd : ptrCellAt M b 0 8 = some (.blk bd 0 .whole))
    (hi : cellVal M (b + 3) 4 true 4 = some (i : Int)) (hi8 : i < 8) (hD : CellAt M bd 32 16) (l : List SrcPos) :
    argVals ⟨L, ckIAct A c⟩ M [elemP l] = some [.ptr (.blk bd (4 * i) .whole)] := by
  obtain ⟨blk, hb, hok⟩ := hD
  have hpd : ptrVal ⟨L, ckIAct A c⟩ M (rdV "data" tPcU l[0]! l[1]!) = some (.blk bd 0 .whole) :=
    ptrVal_rdLocal rfl ((hA.inner c).declVol (by simp)) (by simp [refBlock, (hA.inner c).data]) (access_tPcU hT) hd
  have hri : pureVal ⟨L, ckIAct A c⟩ M (rdV "i" tI l[2]! l[3]!) = some (i : Int) :=
    pureVal_rdInt rfl ((hA.inner c).declVol (by simp)) (by simp [refBlock, (hA.inner c).i]) (access_tI hT) hi
  have hpa := ptrVal_ptrAdd (sz := 4) (pt := tPcU) (cat := .rvalue) (l := l[4]!) hpd hri hb hok.2.1
    (by simp [Block.isObject, hok.2.2.1]) (Nat.zero_le _) (by omega) (by have := hok.2.2.2.1; omega)
  have hel : ptrVal ⟨L, ckIAct A c⟩ M (elemP l) = some (.blk bd (4 * i) .whole) := by
    rw [ptrVal_addrOf, locVal_deref, hpa]; congr 2; omega
  have hpv : pureVal ⟨L, ckIAct A c⟩ M (elemP l) = none := by simp [pureVal]
  simp [argVals, argVal, hpv, hel]

/-- **`(const unsigned *)b`**, for `b`'s cell holding the fragments of
the pointer `4 i` bytes into the array's block (`ptrCellAt`), the
array's block a live, writable object of at least 32 bytes, its recorded
alignment a multiple of 16 (`CellAt`; a read-only array is not covered), is the
same pointer: it is aligned for `unsigned` (C17 6.3.2.3p7). -/
theorem ptrVal_castB {bd : BlockId} {i : Nat} (hb : ptrCellAt M c 0 8 = some (.blk bd (4 * i) .whole))
    (hD : CellAt M bd 32 16) (l : List SrcPos) (f₁ f₂ : Bool) :
    ptrVal ⟨L, ckIAct A c⟩ M (castB l f₁ f₂) = some (.blk bd (4 * i) .whole) := by
  obtain ⟨blk, hbk, hok⟩ := hD
  have ha : ptrAlign L.target (L.prog u) tcU = 4 := by rw [hT]; rfl
  exact ptrVal_castLocal rfl ((hA.inner c).declVol (by simp)) (by simp [refBlock, ckIAct_b]) (access_tPcUC hT) hb rfl rfl hbk hok.2.1
    (by rw [(hA.inner c).unit, ha]; exact Nat.dvd_mul_right 4 i)
    (by rw [(hA.inner c).unit, ha]; exact hok.2.2.2.2.1.mono (by decide))
end

end TrackerTheorems.Words
