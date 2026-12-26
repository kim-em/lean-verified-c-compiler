/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Records.Body
import TrackerTheorems.Records.Model
import TrackerTheorems.Logic.CallVal
import TrackerTheorems.Logic.Bits
import VerifiedCCLogic.Arrays
import VerifiedCCLogic.Lvalue
import VerifiedCCLogic.Rules
import VerifiedCCLogic.IncDec

/-!
# Facts about `checksum`'s body

What `checksum`'s proof assumes of the link (`CkLink`), with which
`bytes_of` is a cast function (`CkLink.castFn`: its body returns its
parameter converted to `const unsigned char *`, C17 6.3.2.3p7); the
layout of `struct rec` in the frozen x86-64 Linux unit (its composite
10: 8 bytes, aligned to 4, `key` at offset 0 and `val` at 4; C17
6.7.2.1p15, p17 give the layout rules, the numbers are the target's);
the activations of
`checksum`'s body and of its loop's body, their locals' blocks and types;
what the caller's array of records is (`RecBlock`: an object of at least
48 bytes aligned to a multiple of 16, record `k`'s members the `unsigned` values `key k` and
`val k` at bytes `8 k` and `8 k + 4`); and the values the body computes:

* `argVals_elemP`: `&recs[i]`, the argument of `bytes_of`, is the
  pointer `8 i` bytes into the array's block (C17 6.5.3.2p3, 6.5.6p8);
* `ptrVal_castB`: `(const struct rec *)b`, for `b` holding that pointer,
  is the same pointer (6.3.2.3p7: it is aligned for `struct rec`);
* `pureVal_rMem`: `r->key` and `r->val` read the members of the record
  `r` points to (6.5.2.3p4);
* `pureVal_stepE`: `(s << 7 | s >> 25) ^ (r->key * 31u + r->val)` is
  `step s k v` (6.5.5p4, 6.5.6p5, 6.5.7p4–5, 6.5.11, 6.5.12, the
  `unsigned` arithmetic modulo `2 ^ 32`, 6.2.5p9, `unsigned` being 32
  bits on the x86-64 Linux target).
-/

namespace TrackerTheorems.Records

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Common LeanCFrontend
  LeanCFrontend.Ast

/-! ### `struct rec` -/

/-- `struct rec`'s member `key`. -/
def recKey : Member := (memberOf program.composites 10 0).get!
/-- `struct rec`'s member `val`. -/
def recVal : Member := (memberOf program.composites 10 1).get!

theorem memberOf_key : memberOf program.composites 10 0 = some recKey := by rfl
theorem memberOf_val : memberOf program.composites 10 1 = some recVal := by rfl
theorem recKey_offset : recKey.offset = 0 := by rfl
theorem recVal_offset : recVal.offset = 4 := by rfl
theorem recKey_vol : recKey.type.quals.volatile = false := by rfl
theorem recVal_vol : recVal.type.quals.volatile = false := by rfl
theorem compSize_rec : compSize program.composites 10 = some 8 := by rfl

/-! ### The link -/

/-- **What the proof of `checksum` assumes of the link**: unit `u` is
`program`, it defines `bytes_of` and `checksum`, `bytes_of`'s block is
`bb`, with their types and parameter types compatible with themselves
(what a call checks). That the blocks are live is `BoBlock`'s (for the call of
`bytes_of`) and `CkBlock`'s (for `checksum`), which `CkInv` combines. -/
structure CkLink (L : Linked) (u bb : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  prog : L.prog u = program
  comps : L.comps u = program.composites
  defnBo : L.funDefIn u "bytes_of" = some (boDecl, boBody)
  defnCk : L.funDefIn u "checksum" = some (ckDecl, ckBody)
  compatBo : L.CompatTy u u (.function boDecl.type) (.function boFty)
  compatCk : L.CompatTy u u (.function ckDecl.type) (.function ckFty)
  argCompatP : L.CompatTy u u tPcR.ty tPcR.ty
  argCompatI : L.CompatTy u u (.int .int) (.int .int)
  resolveBo : L.resolve u "bytes_of" = some bb

/-- **`bytes_of` is a cast function** (`CastFn`): its body returns its
parameter `r`, a `const struct rec *`, converted to
`const unsigned char *`. -/
theorem CkLink.castFn {L : Linked} {u bb : Nat} (hL : CkLink L u bb) :
    CastFn L u "bytes_of" boDecl boBody "r" tPcR tPcUC tcR tcUC where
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

/-- `const struct rec` is aligned to 4. -/
theorem ptrAlign_tcR {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux) (hP : L.prog u = program) :
    ptrAlign L.target (L.prog u) tcR = 4 := by
  rw [hT, hP]; rfl

/-- `bytes_of`'s block, live, in `m`. -/
abbrev BoBlock (u : Nat) (bb : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bb = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "bytes_of"

/-- **The caller's array of records**: block `bd` an object of at least
48 bytes, aligned to a multiple of 16, live, writable, with no volatile
bytes (`CellAt`), the `unsigned` at byte `8 k` the `key k` and at
`8 k + 4` the `val k`, for `k < 6`. -/
def RecBlock (bd : BlockId) (m : Mem) : Prop :=
  CellAt m bd 48 16 ∧ ∀ k, k < 6 → cellValAt m bd (8 * k) 4 false 4 = some (key k : Int) ∧
    cellValAt m bd (8 * k + 4) 4 false 4 = some (val k : Int)

theorem RecBlock.of_blocks {bd : BlockId} {m m' : Mem} (h : RecBlock bd m) (he : m'.blocks bd = m.blocks bd) :
    RecBlock bd m' := by
  obtain ⟨hc, hw⟩ := h
  refine ⟨cellAt_eqB he hc, fun k hk => ?_⟩
  rw [cellValAt_eqB he, cellValAt_eqB he]; exact hw k hk

/-- The `key` of a record `k < 6` is an `unsigned` (by a case split on
`k`, evaluated at each concrete value). -/
theorem key_lt {k : Nat} (hk : k < 6) : key k < 2 ^ 32 := by
  rcases k with _ | _ | _ | _ | _ | _ | k
  all_goals first | decide | omega

/-- A `val` of a record `k < 6` is an `unsigned`. -/
theorem val_lt {k : Nat} (hk : k < 6) : val k < 2 ^ 32 := by
  unfold val; exact Nat.xor_lt_two_pow (by decide) (by omega)

/-- The `key` of a record `k < 6` is the value `main` stores,
`0x9e3779b9u * (k + 1)` modulo `2 ^ 32` (by evaluation). -/
theorem key_val {k : Nat} (hk : k < 6) : (2654435769 * ((k : Int) + 1)) % 2 ^ 32 = (key k : Int) := by
  rcases k with _ | _ | _ | _ | _ | _ | k
  all_goals first | decide | omega

/-! ### The activations -/

/-- `checksum`'s activation, its parameters `recs` and `n` in the blocks
`b` and `b + 1`. -/
abbrev ckAct (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u ckDecl ckBody) ["recs", "n"] b

/-- The activation of `checksum`'s block: `s` and `i` in `b + 2` and
`b + 3`. -/
abbrev ckBAct (u : Nat) (b : BlockId) : Act := bindFrom (ckAct u b) ["s", "i"] (b + 2)

/-- The activation of the loop's body from the loop's `A`: `b` and `r`
in `c` and `c + 1`. -/
abbrev ckIAct (A : Act) (c : BlockId) : Act := bindFrom A ["b", "r"] c

/-- The memory at `checksum`'s entry from the caller's `m`, for the call
`checksum(recs, 6)` with `recs` the start of block `bd`. -/
abbrev ckEntry (L : Linked) (u : Nat) (m : Mem) (bd : BlockId) : Mem :=
  pushArgs (L.declTy u) m ckBody.params.toList [.ptr (.blk bd 0 .whole), .int 6]

/-- `checksum`'s local `x`. -/
def ckLV (x : String) : LocalVar := ((Act.start 0 ckDecl ckBody).localVar x).get!

/-- **An activation of `checksum`'s block** (between passes of its loop the
activation still maps `b` and `r` to the previous pass's blocks, then
dead; re-entering the loop body rebinds them to fresh blocks, `Act.bind`
replacing the entries, C17 6.2.4p6): of unit
`u`, `checksum`'s, its parameters `recs` and `n` in the blocks `b` and
`b + 1`, its locals `s` and `i` in `b + 2` and `b + 3`. -/
structure CkA (u : Nat) (b : BlockId) (A : Act) : Prop where
  unit : A.unit = u
  fn : A.fn = ckDecl
  body : A.body = ckBody
  recs : A.locals "recs" = some b
  n : A.locals "n" = some (b + 1)
  s : A.locals "s" = some (b + 2)
  i : A.locals "i" = some (b + 3)

section
variable {L : Linked} {u : Nat} {b c : BlockId} {A : Act}

theorem ckA_start : CkA u b (ckBAct u b) where
  unit := rfl
  fn := rfl
  body := rfl
  recs := by simp [Act.bind, bindFrom]
  n := by simp [Act.bind, bindFrom]
  s := by simp [Act.bind, bindFrom]
  i := by simp [Act.bind, bindFrom]

theorem CkA.inner (hA : CkA u b A) (c : BlockId) : CkA u b (ckIAct A c) where
  unit := hA.unit
  fn := hA.fn
  body := hA.body
  recs := by simp [Act.bind, bindFrom, hA.recs]
  n := by simp [Act.bind, bindFrom, hA.n]
  s := by simp [Act.bind, bindFrom, hA.s]
  i := by simp [Act.bind, bindFrom, hA.i]

theorem ckIAct_b : (ckIAct A c).locals "b" = some c := by simp [Act.bind, bindFrom]
theorem ckIAct_r : (ckIAct A c).locals "r" = some (c + 1) := by simp [Act.bind, bindFrom]

theorem CkA.lv_eq (hA : CkA u b A) {x : String} (hx : x = "recs" ∨ x = "n" ∨ x = "s" ∨ x = "i" ∨ x = "b" ∨ x = "r") :
    A.localVar x = some (ckLV x) := by
  simp only [Act.localVar, hA.body, ckLV]
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem CkA.declVol (hA : CkA u b A) {x : String}
    (hx : x = "recs" ∨ x = "n" ∨ x = "s" ∨ x = "i" ∨ x = "b" ∨ x = "r") :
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
theorem ckLV_r_ptr (hT : L.target = Target.x86_64_linux) : PtrVar L.target (ckLV "r") := by
  rw [hT]; exact PtrVar.x86 rfl (by intro _ _ _ h; cases h) rfl

theorem access_tI {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tI = some (.int 4 true, 4) := by
  rw [hT]; rfl
theorem access_tU {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tU = some (.int 4 false, 4) := by
  rw [hT]; rfl
theorem access_tcU {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tcU = some (.int 4 false, 4) := by
  rw [hT]; rfl
theorem access_tPcR {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tPcR = some (.ptr, 8) := by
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

theorem rotl_lt (s : Nat) (hs : s < 2 ^ 32) : rotl32 7 s < 2 ^ 32 :=
  Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) (by rw [Nat.shiftRight_eq_div_pow]; omega)

theorem step_lt {s : Nat} (hs : s < 2 ^ 32) (k v : Nat) : step s k v < 2 ^ 32 :=
  Nat.xor_lt_two_pow (rotl_lt s hs) (Nat.mod_lt _ (by decide))

theorem sumTo_succ (j : Nat) : sumTo (j + 1) = step (sumTo j) (key j) (val j) := by
  simp [sumTo, List.range_succ, List.foldl_append]

theorem sumTo_lt : ∀ j : Nat, sumTo j < 2 ^ 32
  | 0 => by decide
  | j + 1 => by rw [sumTo_succ]; exact step_lt (sumTo_lt j) _ _

/-- `(s << 7 | s >> 25)`, `unsigned`: `rotl32 7 s`. -/
theorem intArith_rotl {s : Nat} (hs : s < 2 ^ 32) :
    intArith .bitOr false 32 (((s <<< 7) % 2 ^ 32 : Nat) : Int) ((s >>> 25 : Nat) : Int) =
      some ((rotl32 7 s : Nat) : Int) :=
  intArith_bitOr_u32 (Nat.mod_lt _ (by decide)) (by rw [Nat.shiftRight_eq_div_pow]; omega)

section
variable {L : Linked} {u : Nat} {b c : BlockId} {A : Act} {M : Mem} (hT : L.target = Target.x86_64_linux)
  (hC : L.comps u = program.composites) (hA : CkA u b A)
include hT hC hA

/-- **`r->j`**, for `r`'s cell holding the eight fragments of the pointer
`o` bytes into a live object block (`ptrCellAt`) with the 8 bytes of a
record from there: the member's location is `o` plus its offset (C17
6.5.2.3p4), and its value is what reading the `unsigned` there gives
(`cellValAt`, 6.3.2.1p2; `none` unless the read passes `ReadOK`'s checks,
alignment included, and those bytes are integer bytes). -/
theorem pureVal_rMem {j : Nat} {mb : Member} (hmb : memberOf program.composites 10 j = some mb)
    (hvm : mb.type.quals.volatile = false) (hle : mb.offset ≤ 8) {bd : BlockId} {o : Nat} {blk : Block}
    (hr : ptrCellAt M (c + 1) 0 8 = some (.blk bd o .whole)) (hblk : M.blocks bd = some blk) (hal : blk.alive = true)
    (hobj : blk.isObject = true) (hin : o + 8 ≤ blk.size) (l : List SrcPos) :
    pureVal ⟨L, ckIAct A c⟩ M (rMem j l) = cellValAt M bd (o + mb.offset) 4 false 4 := by
  have hmb' : memberOf (L.comps (ckIAct A c).unit) 10 j = some mb := by rw [(hA.inner c).unit, hC]; exact hmb
  have hpr : ptrVal ⟨L, ckIAct A c⟩ M (rdV "r" tPcR l[0]! l[1]!) = some (.blk bd o .whole) :=
    ptrVal_rdLocal rfl ((hA.inner c).declVol (by simp)) (by simp [refBlock, ckIAct_r]) (access_tPcR hT) hr
  have hloc : locVal ⟨L, ckIAct A c⟩ M (.mk (.member (.mk (.deref (rdV "r" tPcR l[0]! l[1]!) false) tcR .lvalue l[2]!)
      10 j) tcU .lvalue l[3]!) = some (.blk bd (o + mb.offset) .whole) := by
    rw [locVal_member, locVal_deref, hpr]
    exact memberPtr_blk (X := ⟨L, ckIAct A c⟩) hmb' (by rw [(hA.inner c).unit, hC]; exact compSize_rec) hle hblk hal
      hobj hin
  have hvol : volFree ⟨L, ckIAct A c⟩ (.mk (.member (.mk (.deref (rdV "r" tPcR l[0]! l[1]!) false) tcR .lvalue l[2]!)
      10 j) tcU .lvalue l[3]!) = true :=
    volFree_member (by simp [volFree, namedObj, ptrObj]) fun mb' h => by
      rw [hmb'] at h; cases h; exact hvm
  exact pureVal_memberInt rfl hvol hloc (access_tcU hT)

/-- **`(s << 7 | s >> 25) ^ (r->key * 31u + r->val)`** is `step s k v`,
for `s`'s cell holding `s` and `r`'s the eight fragments of the pointer
`o` bytes into a live object block (`ptrCellAt`) whose record there has the members `k` and `v`. -/
theorem pureVal_stepE {s k v : Nat} (hs : cellVal M (b + 2) 4 false 4 = some (s : Int)) (hs32 : s < 2 ^ 32)
    {bd : BlockId} {o : Nat} {blk : Block} (hr : ptrCellAt M (c + 1) 0 8 = some (.blk bd o .whole))
    (hblk : M.blocks bd = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true) (hin : o + 8 ≤ blk.size)
    (hk : cellValAt M bd o 4 false 4 = some (k : Int)) (hv : cellValAt M bd (o + 4) 4 false 4 = some (v : Int))
    (l lk lv : List SrcPos) :
    pureVal ⟨L, ckIAct A c⟩ M (stepE l lk lv) = some ((step s k v : Nat) : Int) := by
  have hrs : ∀ l₁ l₂, pureVal ⟨L, ckIAct A c⟩ M (rdV "s" tU l₁ l₂) = some (s : Int) := fun l₁ l₂ =>
    pureVal_rdInt rfl ((hA.inner c).declVol (by simp)) (by simp [refBlock, (hA.inner c).s]) (access_tU hT) hs
  have hshl := pureVal_opU (X := ⟨L, ckIAct A c⟩) (m := M) (o := .shl) (l := l[3]!) (hrs l[0]! l[1]!)
    (show pureVal _ M (cI 7 l[2]!) = some ((7 : Nat) : Int) from rfl) rfl rfl
  have hshr := pureVal_opU (X := ⟨L, ckIAct A c⟩) (m := M) (o := .shr) (l := l[7]!) (hrs l[4]! l[5]!)
    (show pureVal _ M (cI 25 l[6]!) = some ((25 : Nat) : Int) from rfl) rfl rfl
  rw [intArith_shl_u32 s (by decide)] at hshl
  rw [intArith_shr_u32 s (by decide)] at hshr
  have hor := pureVal_opU (X := ⟨L, ckIAct A c⟩) (m := M) (o := .bitOr) (l := l[8]!) hshl hshr rfl rfl
  rw [intArith_rotl hs32] at hor
  have hrk : pureVal ⟨L, ckIAct A c⟩ M (rMem 0 lk) = some (k : Int) := by
    rw [pureVal_rMem hT hC hA memberOf_key recKey_vol (by rw [recKey_offset]; decide) hr hblk hal hobj hin,
      recKey_offset, Nat.add_zero, hk]
  have hrv : pureVal ⟨L, ckIAct A c⟩ M (rMem 1 lv) = some (v : Int) := by
    rw [pureVal_rMem hT hC hA memberOf_val recVal_vol (by rw [recVal_offset]; decide) hr hblk hal hobj hin,
      recVal_offset, hv]
  have hmul := pureVal_opU (X := ⟨L, ckIAct A c⟩) (m := M) (o := .mul) (l := l[10]!) hrk
    (show pureVal _ M (cU 31 l[9]!) = some 31 from rfl) rfl rfl
  have hadd := pureVal_opU (X := ⟨L, ckIAct A c⟩) (m := M) (o := .add) (l := l[11]!) hmul hrv rfl rfl
  rw [intArith_mul_unsigned] at hmul
  rw [intArith_add_unsigned] at hadd
  have e : (wrapU 32 ((k : Int) * 31) + v) % 2 ^ 32 = ((u32 (u32 (k * 31) + v) : Nat) : Int) := by
    simp only [wrapU, u32]; omega
  rw [e] at hadd
  have hx := pureVal_opU (X := ⟨L, ckIAct A c⟩) (m := M) (o := .bitXor) (l := l[12]!) hor hadd rfl rfl
  rw [intArith_bitXor_u32 (rotl_lt s hs32) (Nat.mod_lt _ (by decide))] at hx
  exact hx

omit hC in
/-- **`&recs[i]`**, the argument of `bytes_of`, is the pointer `8 i`
bytes into the array's block, for `recs`'s cell holding the fragments
of a pointer to the array's start (`ptrCellAt`), `i`'s holding `i < 6`,
and the array's block a live, writable object of at least 48 bytes,
aligned to 16 by its recorded alignment or its fixed address (`CellAt`,
`BlkAligned`; a read-only array is not covered). -/
theorem argVals_elemP {bd : BlockId} {i : Nat} (hd : ptrCellAt M b 0 8 = some (.blk bd 0 .whole))
    (hi : cellVal M (b + 3) 4 true 4 = some (i : Int)) (hi6 : i < 6) (hD : CellAt M bd 48 16) (l : List SrcPos) :
    argVals ⟨L, ckIAct A c⟩ M [elemP l] = some [.ptr (.blk bd (8 * i) .whole)] := by
  obtain ⟨blk, hb, hok⟩ := hD
  have hpd : ptrVal ⟨L, ckIAct A c⟩ M (rdV "recs" tPcR l[0]! l[1]!) = some (.blk bd 0 .whole) :=
    ptrVal_rdLocal rfl ((hA.inner c).declVol (by simp)) (by simp [refBlock, (hA.inner c).recs]) (access_tPcR hT) hd
  have hri : pureVal ⟨L, ckIAct A c⟩ M (rdV "i" tI l[2]! l[3]!) = some (i : Int) :=
    pureVal_rdInt rfl ((hA.inner c).declVol (by simp)) (by simp [refBlock, (hA.inner c).i]) (access_tI hT) hi
  have hpa := ptrVal_ptrAdd (sz := 8) (pt := tPcR) (cat := .rvalue) (l := l[4]!) hpd hri hb hok.2.1
    (by simp [Block.isObject, hok.2.2.1]) (Nat.zero_le _) (by omega) (by have := hok.2.2.2.1; omega)
  have hel : ptrVal ⟨L, ckIAct A c⟩ M (elemP l) = some (.blk bd (8 * i) .whole) := by
    rw [ptrVal_addrOf, locVal_deref, hpa]; congr 2; omega
  have hpv : pureVal ⟨L, ckIAct A c⟩ M (elemP l) = none := by simp [pureVal]
  simp [argVals, argVal, hpv, hel]

omit hC in
/-- **`(const struct rec *)b`**, for `b`'s cell holding the fragments of
the pointer `8 i` bytes into the array's block (`ptrCellAt`), the
array's block a live, writable object of at least 48 bytes, its recorded
alignment a multiple of 16 (`CellAt`; a read-only array is not covered),
is the same pointer: it is aligned for `struct rec` (C17 6.3.2.3p7). -/
theorem ptrVal_castB (hP : L.prog u = program) {bd : BlockId} {i : Nat}
    (hb : ptrCellAt M c 0 8 = some (.blk bd (8 * i) .whole)) (hD : CellAt M bd 48 16) (l : List SrcPos) (f₁ f₂ : Bool) :
    ptrVal ⟨L, ckIAct A c⟩ M (castB l f₁ f₂) = some (.blk bd (8 * i) .whole) := by
  obtain ⟨blk, hbk, hok⟩ := hD
  exact ptrVal_castLocal rfl ((hA.inner c).declVol (by simp)) (by simp [refBlock, ckIAct_b]) (access_tPcUC hT) hb rfl
    rfl hbk hok.2.1
    (by rw [(hA.inner c).unit, ptrAlign_tcR hT hP]; exact Nat.dvd_trans (by decide) (Nat.dvd_mul_right 8 i))
    (by rw [(hA.inner c).unit, ptrAlign_tcR hT hP]; exact hok.2.2.2.2.1.mono (by decide))
end

end TrackerTheorems.Records
