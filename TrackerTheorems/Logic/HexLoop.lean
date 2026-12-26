/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Math.Hex
import TrackerTheorems.Writes
import TrackerTheorems.Logic.PutcharCall
import TrackerTheorems.Logic.Open
import TrackerTheorems.Logic.MemOK
import VerifiedCCLogic.Arrays
import VerifiedCCLogic.Rules

/-!
# A hexadecimal printer's loop

(Sketch; the definition is normative.) The loop that passes to `putchar` the digits of the low `4 n` bits of
an `unsigned` variable `x` in hexadecimal (a call may return `EOF` and
write nothing, C17 7.21.7.3p3, 7.21.7.8p2), most significant digit first, from the table
`static const char hex[] = "0123456789abcdef";`:

    for (i = 4 * (n - 1); i >= 0; i -= 4)
      putchar(hex[(x >> i) & 15u]);

(`hxLoop`: the `for` node with `ForInit.expr`, its first clause the
statement before it in its block, as the frontend gives it; a loop
written `for (; …)` has `ForInit.none`, one written `for (int i = …; …)`
has `ForInit.decl`, and neither is covered), with `n`
read as an `int` with `0 <= n && n <= 8` (an `n` whose type promotes to
an unsigned type, such as a `size_t n = 0`, `unsigned long` on this
target, would make `4 * (n - 1)` unsigned arithmetic, C17 6.2.5p9; an
`unsigned short n` promotes to `int`, 6.3.1.1p2, 6.3.1.8p1, and stays
signed; the theorem takes the counter's initial value `hexI n 0` as a
premise, however it was computed), for `n ≤ 8` (for `n = 0` the counter starts at `-4`,
`hexI 0 0`, the condition is false and no `putchar` call is made, C17
6.8.5.3p1), in any function, its counter `i` an `int` and `x` an
`unsigned`, both local variables with their cells, on the target
`Target.x86_64_linux` (ASCII: `hxBytes` are the table's ASCII codes).

* `hxTable`: `hex`'s block holds the digits (C17 6.7.9p14: the array is
  initialised by the string's characters), passes the decay's check,
  and has no volatile bytes;
* `pureVal_hxDigit`: the argument `hex[(x >> i) & 15u]`, converted to
  `int`, is the code of `hexDigit ((x >>> i) &&& 15)` (C17 6.5.7p5,
  6.5.10p4, 6.5.2.1p2);
* (Sketch; the definition is normative.) `hexLoop_spec`: from an invariant `Inv` the caller chooses, with
  `hinv` projecting its `HexFacts` (after `j` passes, the counter
  `hexI n j`, which is `4 * (n - 1 - j)` in `Int` (so `-4` at `j = n`),
  `x`'s value `v`, the memory sound, a live external function block
  for `putchar` (`.function none "putchar"`) with an
  admissible definition bound if any (`ExtInv`), and `hex` a valid
  table), the loop makes the calls of
  `putchar` (passing it the digits; a call may return `EOF` and write
  nothing) for `hexText (hexShifts n) v` (`Common.Writes`, each
  answered as the contract allows, after any finite number of idle
  steps), then the continuation goes on, or the environment idles for
  ever or breaks its contract during a call.

`hexShifts 8 = shifts8`, so for `n = 8` the text is `hex8 v`.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem TrackerTheorems.Run TrackerTheorems.Common
  LeanCFrontend LeanCFrontend.Ast

/-! ### The loop's parts -/

/-- `int`. -/
abbrev hxI : QualType := .mk (.int .int) {} none
/-- `unsigned`. -/
abbrev hxU : QualType := .mk (.int .uint) {} none
/-- `const char`. -/
abbrev hxCC : QualType := .mk (.int .char) { const := true } none
/-- `char`. -/
abbrev hxC : QualType := .mk (.int .char) {} none
/-- `const char[17]`, `hex`'s type. -/
abbrev hxHex : QualType := .mk (.array hxCC (.fixed 17)) {} none
/-- `const char *`. -/
abbrev hxPCC : QualType := .mk (.pointer hxCC) {} none
/-- `putchar`'s type, `int (int)`, with a prototype. -/
abbrev hxPcFty : FunType := .mk hxI [hxI] false true

/-- The rvalue of the local `x` of an unqualified type `t` (the loop's
`int` and `unsigned`; for a qualified `t` the lvalue conversion's type
would drop the qualifiers, C17 6.3.2.1p2, and this form is not it). -/
abbrev hxRd (x : String) (t : QualType) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) false false []) t .rvalue l₂

/-- `i >= 0`. -/
abbrev hxCond (iv : String) (l : List SrcPos) : Expr :=
  .mk (.cmp .ge (.signed 32) (hxRd iv hxI l[0]! l[1]!) (.mk (.intConst 0) hxI .rvalue l[2]!) false) hxI .rvalue l[3]!

/-- `i -= 4`. -/
abbrev hxStep (iv : String) (l : List SrcPos) : Expr :=
  .mk (.compoundAssign .sub (.signed 32) (.mk (.var (.local iv)) hxI .lvalue l[0]!)
    (.mk (.intConst 4) hxI .rvalue l[1]!) hxI .usualArith .assign false) hxI .rvalue l[2]!

/-- `(x >> i) & 15u`. -/
abbrev hxIdx (x iv : String) (l : List SrcPos) : Expr :=
  .mk (.arith .bitAnd (.unsigned 32)
    (.mk (.arith .shr (.unsigned 32) (hxRd x hxU l[0]! l[1]!) (hxRd iv hxI l[2]! l[3]!) false) hxU .rvalue l[4]!)
    (.mk (.intConst 15) hxU .rvalue l[5]!) false) hxU .rvalue l[6]!

/-- `hex`, decayed to a pointer to its first element. -/
abbrev hxDecay (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .arrayDecay (.mk (.var (.global "hex" none)) hxHex .lvalue l₁) false false []) hxPCC .rvalue l₂

/-- `hex[(x >> i) & 15u]`, converted to `int`: the argument of the
loop's call of `putchar`. -/
abbrev hxDigit (x iv : String) (l : List SrcPos) : Expr :=
  .mk (.conv .assign
    (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (hxDecay l[0]! l[1]!) (hxIdx x iv (l.drop 6)) 1 false) hxPCC
      .rvalue l[2]!) true) hxCC .lvalue l[3]!) false false []) hxC .rvalue l[4]!) false false []) hxI .rvalue l[5]!

/-- **The loop** `for (i = …; i >= 0; i -= 4) putchar(hex[(x >> i) & 15u]);`
as the frontend leaves it after it extracts the expression first clause
`i = …` into the statement before the loop in its block: the `for` node
with `ForInit.expr` (C17 6.8.5.3p1). A source loop with no first clause,
`for (; i >= 0; i -= 4)`, is given `ForInit.none` instead, and one whose
first clause declares the counter, `for (int i = 28; i >= 0; i -= 4)`,
`ForInit.decl`; neither is this node. -/
abbrev hxLoop (x iv : String) (gnT gT : QualType) (lc ls ld : List SrcPos) (d e f : SrcPos) : Stmt :=
  .for (some (hxCond iv lc)) (some (hxStep iv ls))
    (.expr (call1E (.global "putchar" none) gnT d gT e (hxDigit x iv ld) hxPcFty false hxI .rvalue f)) .expr

/-! ### The digits -/

/-- The shifts of an `n`-digit printer's loop, `4 (n - 1), …, 4, 0`
(`hexShifts 0 = []`). -/
def hexShifts (n : Nat) : List Nat := (List.range n).map fun j => 4 * (n - 1 - j)

theorem hexShifts_eight : hexShifts 8 = shifts8 := by decide

/-- The counter's value before pass `j` of an `n`-digit loop. -/
abbrev hexI (n j : Nat) : Int := 4 * ((n : Int) - 1 - j)

/-- The digit pass `j` passes to `putchar`, for `j < n` (natural subtraction
saturates beyond). -/
def hexAtN (n v j : Nat) : Char := hexDigit ((v >>> (4 * (n - 1 - j))) &&& 15)

/-- The digits of the loop's first `j` passes, for `j ≤ n`. -/
def hexPreN (n v j : Nat) : List Char := (List.range j).map (hexAtN n v)

theorem hexPreN_succ (n v j : Nat) : hexPreN n v (j + 1) = hexPreN n v j ++ [hexAtN n v j] := by
  simp [hexPreN, List.range_succ]

theorem hexText_eq (n v : Nat) : hexText (hexShifts n) v = hexPreN n v n := by
  simp [hexText, hexShifts, hexPreN, hexAtN, List.map_map, Function.comp_def]

theorem hexPreN_prefix (n v : Nat) {j k : Nat} (h : j ≤ k) : ∃ rest, hexPreN n v k = hexPreN n v j ++ rest := by
  induction k with
  | zero => obtain rfl : j = 0 := by omega
            exact ⟨[], by simp⟩
  | succ k ih =>
    by_cases e : j = k + 1
    · subst e; exact ⟨[], by simp⟩
    · obtain ⟨rest, hr⟩ := ih (by omega)
      exact ⟨rest ++ [hexAtN n v k], by rw [hexPreN_succ, hr, List.append_assoc]⟩

/-! ### `hex` -/

/-- **`hex`'s block holds the digits**: live, an object of at least 17
bytes, passing the decay's check for `const char[17]`, with no volatile
bytes, byte `d < 16` the code of `hexDigit d`. -/
def hxTable (bh : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bh = some blk ∧ DecayOK blk 17 1 ∧ VerifiedCC.Logic.blockVolFree blk = true ∧
    ∀ d, d < 16 → blk.contents d = .int (BitVec.ofNat 8 (hexDigit d).toNat)

theorem hxTable.of_blocks {bh : BlockId} {m m' : Mem} (h : hxTable bh m) (he : m'.blocks bh = m.blocks bh) :
    hxTable bh m' := by
  obtain ⟨blk, hb, hrest⟩ := h
  exact ⟨blk, he.trans hb, hrest⟩

/-- The bytes of `"0123456789abcdef"`, its terminating null included, in
the ASCII execution character set of `Target.x86_64_linux` (C17 5.2.1
leaves the codes to the implementation). -/
def hxBytes : List AByte :=
  ([48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102, 0] : List Nat).map
    fun c => .int (BitVec.ofNat 8 c)

/-- The table's digits, as bytes. -/
theorem hxBytes_digit : ∀ d, d < 16 →
    hxBytes.getD d .undef = .int (BitVec.ofNat 8 (hexDigit d).toNat) ∧
      intOfBytes true [BitVec.ofNat 8 (hexDigit d).toNat] = ((hexDigit d).toNat : Int) ∧
      (hexDigit d).toNat < 128 ∧ BitVec.ofInt 32 ((hexDigit d).toNat : Int) = charArg (hexDigit d) := by
  decide

/-- **A live object block of 17 bytes with no volatile bytes, holding
`hxBytes`**, is a table (`hxTable`); the bytes alone do not make one (a
dead block may still hold them). -/
theorem hxTable_of {bh : BlockId} {m : Mem} {blk : Block} (hb : m.blocks bh = some blk) (ha : blk.alive = true)
    (hk : blk.isObject = true) (hs : blk.size = 17) (hv : VerifiedCC.Logic.blockVolFree blk = true)
    (hc : ∀ d, d < 17 → blk.contents d = hxBytes.getD d .undef) : hxTable bh m :=
  ⟨blk, hb, ⟨ha, hk, by rw [hs]; exact Nat.le_refl _, .inl (by simp)⟩, hv, fun d hd => by
    rw [hc d (by omega)]; exact (hxBytes_digit d hd).1⟩

theorem decayExtent_hxHex {L : Linked} (hT : L.target = Target.x86_64_linux) (a : Act) (M : Mem) (l : SrcPos) :
    decayExtent L a M (.mk (.var (.global "hex" none)) hxHex .lvalue l) = (0, 1) := by
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog a.unit) (k := .char) (q := { const := true }) (an := none)
    (n := 17) (sz := 1) (al := 1) (by rw [hT]; rfl) (by rw [hT]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]; rfl

/-! ### The values -/

/-- **The variables of the loop** in the activation `a`: the counter
`iv` bound to the block `bi` and the value `x` to the block `bv`,
neither declared `volatile`. Their access types, `int` and `unsigned`,
come from the loop's AST constructors, not from this structure. -/
structure HexVars (L : Linked) (a : Act) (x iv : String) (bv bi : BlockId) : Prop where
  bi : refBlock ⟨L, a⟩ (.local iv) = some bi
  bv : refBlock ⟨L, a⟩ (.local x) = some bv
  voli : declVol ⟨L, a⟩ (.local iv) = false
  volv : declVol ⟨L, a⟩ (.local x) = false

section
variable {L : Linked} {a : Act} {x iv : String} {bv bi : BlockId} {M : Mem}
  (hT : L.target = Target.x86_64_linux) (hx : HexVars L a x iv bv bi)
include hT hx

theorem hx_accessI : accessOf L.target (L.enums a.unit) hxI = some (.int 4 true, 4) := by rw [hT]; rfl
theorem hx_accessU : accessOf L.target (L.enums a.unit) hxU = some (.int 4 false, 4) := by rw [hT]; rfl

theorem pureVal_hxRdI {y : Int} (hc : cellVal M bi 4 true 4 = some y) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, a⟩ M (hxRd iv hxI l₁ l₂) = some y := by
  simp only [pureVal]
  rw [readVal_eq rfl hx.voli hx.bi (hx_accessI hT hx), hc]

theorem pureVal_hxRdU {v : Nat} (hc : cellVal M bv 4 false 4 = some (v : Int)) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, a⟩ M (hxRd x hxU l₁ l₂) = some (v : Int) := by
  simp only [pureVal]
  rw [readVal_eq rfl hx.volv hx.bv (hx_accessU hT hx), hc]

theorem pureVal_hxCond {y : Int} (hc : cellVal M bi 4 true 4 = some y) (l : List SrcPos) :
    pureVal ⟨L, a⟩ M (hxCond iv l) = some (if 0 ≤ y then 1 else 0) := by
  rw [pureVal, pureVal_hxRdI hT hx hc]
  simp (config := { decide := true }) [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, pureVal, QualType.ty, QualType.quals]
end

/-- The low four bits of `x`, through `unsigned` arithmetic. -/
theorem hx_bitAnd15 (x : Nat) : (BitVec.ofInt 32 (x : Int) &&& BitVec.ofInt 32 15).toNat = x &&& 15 := by
  have e : BitVec.ofInt 32 (x : Int) = BitVec.ofNat 32 x := by simp
  rw [e, BitVec.toNat_and, BitVec.toNat_ofNat]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hj : j < 32
  · simp [hj]
  · have : (15 : Nat) < 2 ^ j := Nat.lt_of_lt_of_le (by decide : (15 : Nat) < 2 ^ 32) (Nat.pow_le_pow_right (by decide)
      (by omega))
    simp [hj, Nat.testBit_lt_two_pow this]

section
variable {L : Linked} {a : Act} {x iv : String} {bv bi : BlockId} {M : Mem}
  (hT : L.target = Target.x86_64_linux) (hx : HexVars L a x iv bv bi)
include hT hx

theorem pureVal_hxIdx {v i : Nat} (hv : cellVal M bv 4 false 4 = some (v : Int))
    (hi : cellVal M bi 4 true 4 = some (i : Int)) (hi32 : i < 32) (l : List SrcPos) :
    pureVal ⟨L, a⟩ M (hxIdx x iv l) = some (((v >>> i) &&& 15 : Nat) : Int) := by
  have hshr : pureVal ⟨L, a⟩ M (.mk (.arith .shr (.unsigned 32) (hxRd x hxU l[0]! l[1]!) (hxRd iv hxI l[2]! l[3]!)
      false) hxU .rvalue l[4]!) = some ((v >>> i : Nat) : Int) := by
    rw [pureVal, pureVal_hxRdU hT hx hv, pureVal_hxRdI hT hx hi]
    simp only [intTy, Ast.Expr.ty, QualType.ty, QualType.quals, arithIntOf, intArith]
    have : ¬ ((i : Int) < 0 ∨ (32 : Int) ≤ i) := by omega
    simp (config := { decide := true }) [this, Nat.shiftRight_eq_div_pow]
  rw [pureVal, hshr]
  simp only [intTy, Ast.Expr.ty, QualType.ty, QualType.quals, arithIntOf, pureVal]
  simp (config := { decide := true }) only [intArith, ↓reduceIte, hx_bitAnd15]

theorem hx_convInt {y : Int} (h0 : -2 ^ 31 ≤ y) (h1 : y < 2 ^ 31) : convInt L.target .int y = y :=
  have hw : L.target.intWidth .int = 32 := by rw [hT]; rfl
  convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hw]; decide) (by rw [hw]; simpa using h0)
    (by rw [hw]; simpa using h1)

/-- **The argument of the loop's call**: `hex[(x >> i) & 15u]`, as an
`int`, is the code of the digit `hexDigit ((v >>> i) &&& 15)`, for `x`
holding `v` and `0 ≤ i < 32`, in a unit whose `hex` is a `const
char[17]` resolving to a table (`hxTable`). -/
theorem pureVal_hxDigit {P : Program} {g : GlobalVar} {bh : BlockId} (hu : L.units[a.unit]? = some P)
    (hg : P.globals.toList.find? (·.symbol == "hex") = some g) (hgt : g.type = hxHex)
    (hres : L.resolve a.unit "hex" = some bh) (hh : hxTable bh M) {v i : Nat}
    (hv : cellVal M bv 4 false 4 = some (v : Int)) (hi : cellVal M bi 4 true 4 = some (i : Int)) (hi32 : i < 32)
    (l : List SrcPos) :
    pureVal ⟨L, a⟩ M (hxDigit x iv l) = some ((hexDigit ((v >>> i) &&& 15)).toNat : Int) := by
  obtain ⟨blk, hb, hok, hvol, hc⟩ := hh
  have hd : (v >>> i) &&& 15 < 16 := Nat.lt_succ_of_le (Nat.and_le_right)
  obtain ⟨-, hint, hlt, -⟩ := hxBytes_digit _ hd
  have hsz := hok.2.2.1
  have hrd := pureVal_globalElem (X := ⟨L, a⟩) (m := M) (sz := 1) (sb := true) (el := hxCC) (t := hxHex)
    (pt := hxPCC) (pt' := hxPCC) (ty := hxC) (cat := .rvalue) (f₁ := false) (f₂ := false) (f₃ := false) (f₄ := false) (rp := []) (rp₂ := [])
    (n := 1) (sg := true) (al := 1) (l := l[0]!) (l₁ := l[1]!) (l₂ := l[2]!) (l₃ := l[3]!) (l₄ := l[4]!)
    hu hg hgt rfl rfl rfl hres hb (by rw [decayExtent_hxHex hT]; exact ⟨hok.1, hok.2.1, Nat.zero_le _, hok.2.2.2⟩)
    (pureVal_hxIdx hT hx hv hi hi32 (l.drop 6)) (by omega) (by omega) rfl (by rw [hT]; rfl)
  have hcell := cellValAt_oneByte (s := true) hb hok.1 hok.2.1 (k := (v >>> i) &&& 15) (by omega) hvol (hc _ hd)
  have e : ((((v >>> i) &&& 15 : Nat) : Int) * (1 : Nat)).toNat = (v >>> i) &&& 15 := by omega
  rw [e, hcell, hint] at hrd
  rw [pureVal]
  · rw [hrd]
    simp only [intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, Option.map_some]
    simp (config := { decide := true }) [hx_convInt hT hx (y := ((hexDigit ((v >>> i) &&& 15)).toNat : Int))
      (by omega) (by omega)]
  · intro _ _ _ h; cases h
  · intro _ _ _ _ h; cases h
  · intro _ _ _ _ _ h; cases h
end

/-! ### The loop -/

/-- **What the loop needs of its unit and environment**: the target;
the unit's `hex` a `const char[17]`, resolving to `bh`; `putchar`
resolving to `bc`, with its contract, never declared `noreturn`, and
some definition of it agreeing with the calls; every contract's
precondition true. -/
structure HexLink (L : Linked) (E : EnvSpec) (u bc bh : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  hex : ∃ P g, L.units[u]? = some P ∧ P.globals.toList.find? (·.symbol == "hex") = some g ∧ g.type = hxHex
  resolvePc : L.resolve u "putchar" = some bc
  resolveHex : L.resolve u "hex" = some bh
  contract : E.contract "putchar" = Libc.putchar
  noret : ¬ ∃ d ∈ L.funDecls ⟨none, "putchar"⟩, d.2.noreturn = true
  d₀ : ∃ d, PutDef L E u hxPcFty d
  pre : E.PreTrue

/-- **The invariant's facts the loop reads**, after `j` passes of an
`n`-digit loop passing `v`'s digits to `putchar`: the memory sound, any fixed definition of
`putchar` one the calls agree with (`ExtInv`); the counter's cell
`bi` holding `hexI n j`; `x`'s cell `bv` holding `v`; `bc` a live external function block
for `putchar` (`.function none "putchar"`, not a unit-defined one);
`hex` a table. -/
structure HexFacts (L : Linked) (E : EnvSpec) (u bc bh bv bi n v j : Nat) (M : Mem) : Prop where
  ok : MemOK M
  ext : ExtInv L E u hxPcFty M
  ci : cellVal M bi 4 true 4 = some (hexI n j)
  cv : cellVal M bv 4 false 4 = some (v : Int)
  pc : ∃ blk, M.blocks bc = some blk ∧ blk.alive = true ∧ blk.kind = .function none "putchar"
  table : hxTable bh M

section
variable {L : Linked} {E : EnvSpec} {u bc bh : Nat} {P : List Event → Prop} {W Q : State × List Event → Prop}

/-- (Sketch; the definition is normative.) **The loop makes the calls of `putchar` for the digits**: for an
`n`-digit loop (`n ≤ 8`; for `n = 0` no call) passing `v`'s digits, from
the variable `x`, to `putchar`, with
the counter `iv` (`HexVars`) in an activation of unit `u`, and an
invariant `Inv` the caller chooses, holding after `j` passes the facts
the loop reads (`hinv`) and kept by a pass (`hstep`: the call of
`putchar`, which may fix its definition, then the store of
`hexI n (j + 1)` to the counter): from `Inv j M`, `j ≤ n`, with the
calls for `pre` and the first `j` digits made (`evs`), and the traces of
the calls of `full = pre ++ hexText (hexShifts n) v ++ rest` in progress
allowed (`P`), every state waiting in a call of `putchar` allowed (`W`),
the loop makes the calls for the rest of the digits, and the
continuation `hk` goes on from `Inv n` once every call has returned;
a call may first idle any finite number of steps and then return, after
which the loop goes on (`Reach.wait`); `hk` is not reached when the
environment instead idles in a call for ever (each state waiting there
allowed by `W`) or breaks its contract. -/
theorem hexLoop_spec (hL : HexLink L E u bc bh) (hW : ∀ c, PutW c → W c) {a : Act} (ha : a.unit = u) (hod : a.outDest = none)
    {x iv : String} {bv bi : BlockId} (hx : HexVars L a x iv bv bi) {n v : Nat} (hn : n ≤ 8)
    (Inv : Nat → Mem → Prop) (hinv : ∀ j M, Inv j M → HexFacts L E u bc bh bv bi n v j M)
    (hstep : ∀ j M hh t knr y, j < n → Inv j M → ExtCallOK L E M u "putchar" hxPcFty [.int .int] [.int y] hh t knr →
      Inv (j + 1) (storeMem (M.recordExt "putchar" hh ⟨u, hxPcFty, [.int .int], [.int y]⟩) bi 4 (hexI n (j + 1))))
    {stk : List Frame} {K : Cont} {gnT gT : QualType} {lc ls ld : List SrcPos} {d e f : SrcPos} (log : List Event)
    {pre rest : List Char} (hP : ∀ p, WritesPre (pre ++ hexText (hexShifts n) v ++ rest) p → P (log ++ p))
    (hk : ∀ evs M, Writes (pre ++ hexText (hexShifts n) v) evs → Inv n M →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K a stk M, log ++ evs)) :
    ∀ k j, j + k = n → ∀ M evs, Inv j M → Writes (pre ++ hexPreN n v j) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (hxLoop x iv gnT gT lc ls ld d e f) K a stk M, log ++ evs) := by
  haveI := hL.pre
  have hT := hL.target
  obtain ⟨d₀, hd₀⟩ := hL.d₀
  obtain ⟨Pg, g, hu, hg, hgt⟩ := hL.hex
  subst ha
  intro k
  induction k with
  | zero =>
    intro j hj M evs hi hw
    obtain rfl : j = n := by omega
    have hf := hinv _ _ hi
    have hw' : Writes (pre ++ hexText (hexShifts j) v) evs := by rw [hexText_eq]; exact hw
    have hP₀ : P (log ++ evs) := hP evs ((WritesPre.done hw').append rest)
    refine reach_of_rule (fun h => exec_for (pureVal_hxCond hT hx hf.ci lc) (fun h1 => by simp [hexI] at h1; omega)
      (fun _ => h)) hP₀ (hk evs M hw' hi)
  | succ k ih =>
    intro j hj M evs hi hw
    have hf := hinv _ _ hi
    obtain ⟨rest', hrest⟩ := hexPreN_prefix n v (show j + 1 ≤ n by omega)
    rw [hexPreN_succ n v j] at hrest
    have hfull : pre ++ hexText (hexShifts n) v ++ rest = (pre ++ hexPreN n v j) ++ [hexAtN n v j] ++ (rest' ++ rest) := by
      rw [hexText_eq, hrest]; simp
    have hPl : ∀ p, WritesPre [hexAtN n v j] p → P (log ++ evs ++ p) := fun p hp => by
      rw [List.append_assoc]; refine hP _ ?_
      rw [hfull, List.append_assoc]; exact (hp.append _).prepend hw
    have hP₀ : P (log ++ evs) := by simpa using hPl [] ⟨[], [hexAtN n v j], [], rfl, .nil, .inl rfl⟩
    have hci : cellVal M bi 4 true 4 = some ((4 * (n - 1 - j) : Nat) : Int) := by
      rw [hf.ci]; congr 1; simp only [hexI]; omega
    refine reach_of_rule (fun h => exec_for (pureVal_hxCond hT hx hf.ci lc) (fun _ => h)
      (fun h0 => by simp [hexI] at h0; omega)) hP₀ ?_
    refine only_exprS.reach hP₀ ?_
    obtain ⟨blkc, hbc, halc, hkc⟩ := hf.pc
    have hdig := pureVal_hxDigit hT hx hu hg hgt hL.resolveHex hf.table hf.cv hci (by omega) ld
    refine Exec.reach (exec_call1 notAsm_discard (show refBlock ⟨L, a⟩ (.global "putchar" none) = some bc
      from hL.resolvePc) hdig _ .src) hP₀ ?_
    rintro _ ⟨fpa, -, rfl⟩
    have hch := (hxBytes_digit ((v >>> (4 * (n - 1 - j))) &&& 15) (Nat.lt_succ_of_le Nat.and_le_right)).2.2.2
    refine reach_putchar hW hL.contract hL.noret notAsm_discard ⟨blkc, hbc, halc, hkc⟩ rfl
      (by rw [hT]; rfl) (by rw [hT]; rfl) rfl (by rw [hT]; rfl) (hf.ext.callOK hd₀ rfl _) hf.ok.envClosed hf.ok.sharedResolved hP₀ ?_ ?_ hod
    · intro sp
      rw [hch]
      have := hPl _ (WritesPre.call (sp := sp) (ch := hexAtN n v j) Writes.nil)
      simp only [List.nil_append] at this
      exact this
    intro sp hh t' knr rv ops hxc hr
    rw [hch] at hr ⊢
    have hw' : Writes (pre ++ hexPreN n v (j + 1)) (evs ++ [.extCall "putchar" [.mk 32 (charArg (hexAtN n v j))] sp,
        .extRet (some (.mk 32 rv)) ops]) := by
      rw [hexPreN_succ, ← List.append_assoc]; exact hw.append (Writes.single hr)
    have hPb : P (log ++ evs ++ [.extCall "putchar" [.mk 32 (charArg (hexAtN n v j))] sp,
        .extRet (some (.mk 32 rv)) ops]) := by
      have := hPl _ (WritesPre.done (Writes.single (sp := sp) hr))
      simpa only [List.append_assoc] using this
    have hcpd : Cpd ⟨L, a⟩ (M.recordExt "putchar" hh (ExtCallOK.record hxc)) (.mk (.var (.local iv)) hxI .lvalue ls[0]!)
        (.mk (.intConst 4) hxI .rvalue ls[1]!) .sub (.signed 32) hxI .usualArith .assign bi 4 true 4
        ((4 * (n - 1 - j) : Nat) : Int) 4 ((4 * (n - 1 - j) : Nat) - 4 : Int) .int :=
      ⟨⟨.local iv, hxI, ls[0]!, rfl, hx.bi, rfl, hx.voli, hx_accessI hT hx, rfl⟩, hci, rfl, ⟨rfl, rfl⟩,
        ⟨.int, true, 32, rfl, rfl, by
          rw [hx_convInt hT hx (by omega) (by omega)]; exact intArith_sub_signed ⟨by omega, by omega⟩⟩⟩
    refine reach_of_rule (fun h => only_discardV.exec (exec_nullForCompound hcpd h)) hPb ?_
    rw [hx_convInt hT hx (by omega) (by omega),
      show (((4 * (n - 1 - j) : Nat) : Int) - 4) = hexI n (j + 1) by simp only [hexI]; omega]
    have := ih (j + 1) (by omega) _ _ (hstep j M hh t' knr _ (by omega) hi hxc) hw'
    simp only [List.append_assoc] at this ⊢; exact this
end

end VerifiedCC.Logic
