/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Examples.Regress

/-! A sweep of the shapes the `Limits` section of `VCG.Tactic` lists as
handled: concrete instances of the arithmetic, symbolic ones with their
facts as hypotheses (beside an unrelated hypothesis), and side
conditions, reads and array reads with an unrelated hypothesis of the
same head (a `SameFn`, a block's alignment, an `IntsAt` of another
block, a read of another local) that the tactic must pass over.
Conditionals are symbolic only. -/

set_option linter.unusedVariables false

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### Arithmetic, concrete -/

-- concrete, computed
example : ∃ z, intArith .add true 32 3 4 = some z := ⟨_, by c_val⟩
example : ∃ z, intArith .sub true 32 3 4 = some z := ⟨_, by c_val⟩
example : ∃ z, intArith .mul true 32 3 4 = some z := ⟨_, by c_val⟩
example : ∃ z, intArith .div true 32 (-7) 2 = some z := ⟨_, by c_val⟩
example : ∃ z, intArith .rem true 32 (-7) 2 = some z := ⟨_, by c_val⟩
example : ∃ z, intArith .shl true 32 3 4 = some z := ⟨_, by c_val⟩
example : ∃ z, intArith .shr true 32 (-8) 1 = some z := ⟨_, by c_val⟩
example : ∃ z, intArith .bitAnd true 32 (-8) 5 = some z := ⟨_, by c_val⟩
example : ∃ z, intArith .bitOr true 32 (-8) 5 = some z := ⟨_, by c_val⟩
example : ∃ z, intArith .bitXor true 32 (-8) 5 = some z := ⟨_, by c_val⟩
example : ∃ z, intArith .add false 32 3 4 = some z := ⟨_, by c_val⟩
example : ∃ z, intArith .sub false 32 3 4 = some z := ⟨_, by c_val⟩
example : ∃ z, intArith .mul false 32 3 4 = some z := ⟨_, by c_val⟩
example : ∃ z, intArith .div false 32 7 2 = some z := ⟨_, by c_val⟩
example : ∃ z, intArith .rem false 32 7 2 = some z := ⟨_, by c_val⟩
example : ∃ z, intArith .shl false 32 3 4 = some z := ⟨_, by c_val⟩
example : ∃ z, intArith .shr false 32 8 1 = some z := ⟨_, by c_val⟩
example : ∃ z, intUnary .neg true 32 5 = some z := ⟨_, by c_val⟩
example : ∃ z, intUnary .bitNot true 32 5 = some z := ⟨_, by c_val⟩
example : ∃ z, intUnary .neg false 32 5 = some z := ⟨_, by c_val⟩
-- concrete, given
example : intArith .add true 32 3 4 = some 7 := by c_val
example : intArith .sub true 32 3 4 = some (-1) := by c_val
example : intArith .mul true 32 3 (-4) = some (-12) := by c_val
example : intArith .div true 32 (-7) 2 = some (-3) := by c_val
example : intArith .rem true 32 (-7) 2 = some (-1) := by c_val
example : intArith .shl true 32 (-3) 4 = some (-48) := by c_val
example : intArith .shr true 32 (-8) 1 = some (-4) := by c_val
example : intArith .bitAnd true 32 (-8) 5 = some 0 := by c_val
example : intArith .bitOr true 32 (-8) 5 = some (-3) := by c_val
example : intArith .bitXor true 32 (-8) 5 = some (-3) := by c_val
example : intArith .sub false 32 3 4 = some 4294967295 := by c_val
example : intArith .mul false 32 65536 65536 = some 0 := by c_val
example : intArith .div false 32 7 2 = some 3 := by c_val
example : intArith .rem false 32 7 2 = some 1 := by c_val
example : intArith .shr false 32 8 1 = some 4 := by c_val
example : intUnary .neg true 32 5 = some (-5) := by c_val
example : intUnary .bitNot true 32 5 = some (-6) := by c_val
example : intUnary .bitNot false 32 0 = some 4294967295 := by c_val
example (L : Linked) (hT : L.target = .x86_64_linux) : convInt L.target .int 5 = 5 := by c_val
example (L : Linked) (hT : L.target = .x86_64_linux) : convInt L.target .uint (-1) = 4294967295 := by c_val
example : wrapInt true 4 5 = 5 := by c_val
example : wrapInt false 4 5 = 5 := by c_val
example : wrapInt false 1 256 = 0 := by c_val
example : wrapInt true 1 128 = -128 := by c_val

/-! ### Arithmetic, symbolic -/

-- symbolic, facts as hypotheses, an unrelated earlier hypothesis of the same head
section
variable (x y w : Int) (_hw : w < 0)
include _hw
example (h0 : 0 ≤ x) (h1 : x < 100) (h2 : -5 ≤ y) (h3 : y < 100) : intArith .add true 32 x y = some (x + y) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) (h2 : -5 ≤ y) (h3 : y < 100) : ∃ z, intArith .add true 32 x y = some z := ⟨_, by c_val⟩
example (h0 : 0 ≤ x) (h1 : x < 100) (h2 : -5 ≤ y) (h3 : y < 100) : intArith .add true 32 x y = some (y + x) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) (h2 : -5 ≤ y) (h3 : y < 100) : intArith .sub true 32 x y = some (x - y) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) : intArith .mul true 32 x 3 = some (x * 3) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) : intArith .mul true 32 3 x = some (3 * x) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) (h2 : 0 ≤ y) (h3 : y < 100) : intArith .add false 32 x y = some (x + y) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 4294967296) : ∃ z, intArith .add false 32 x 1 = some z := ⟨_, by c_val⟩
example (h0 : 0 ≤ x) (h1 : x < 4294967296) : intArith .add false 32 x 1 = some ((x + 1) % 2 ^ 32) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) (h2 : 0 < y) : intArith .div false 32 x y = some (x / y) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) (h2 : 0 < y) : intArith .rem false 32 x y = some (x % y) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) : intArith .div true 32 x 3 = some (x.tdiv 3) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) : intArith .rem true 32 x 3 = some (x.tmod 3) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) : intArith .div true 32 x 3 = some (x / 3) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) : intArith .shl true 32 x 2 = some (x * 4) := by c_val
example (h0 : -100 ≤ x) (h1 : x < 100) : intArith .shl true 32 x 2 = some (x * 4) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) : intArith .shl false 32 x 2 = some (x * 4) := by c_val
example (h0 : 0 ≤ y) (h1 : y < 31) (h2 : (2 : Int) ^ y.toNat < 2 ^ 31) : intArith .shl true 32 1 y = some (2 ^ y.toNat) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) : intArith .shr true 32 x 1 = some (x / 2) := by c_val
example (h0 : -100 ≤ x) (h1 : x < 100) : intArith .shr true 32 x 1 = some (x / 2) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) : intArith .shr false 32 x 1 = some (x / 2) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) : ∃ z, intArith .bitAnd true 32 x 255 = some z := ⟨_, by c_val⟩
example (h0 : 0 ≤ x) (h1 : x < 100) : ∃ z, intArith .bitAnd false 32 x 255 = some z := ⟨_, by c_val⟩
example (h0 : 0 ≤ x) (h1 : x < 100) : intArith .bitAnd false 32 x 255 = some ((x.toNat &&& 255 : Nat) : Int) := by c_val
example (h0 : -100 ≤ x) (h1 : x < 100) : intUnary .neg true 32 x = some (-x) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) : intUnary .neg false 32 x = some ((-x) % 2 ^ 32) := by c_val
example (h0 : -100 ≤ x) (h1 : x < 100) : ∃ z, intUnary .bitNot true 32 x = some z := ⟨_, by c_val⟩
example (h0 : -100 ≤ x) (h1 : x < 100) : intUnary .bitNot true 32 x = some (-x - 1) := by c_val
example (L : Linked) (hT : L.target = .x86_64_linux) (h0 : -100 ≤ x) (h1 : x < 100) : convInt L.target .int x = x := by c_val
example (L : Linked) (hT : L.target = .x86_64_linux) (h0 : 0 ≤ x) (h1 : x < 100) : convInt L.target .uchar x = x := by c_val
example (L : Linked) (hT : L.target = .x86_64_linux) (h0 : 0 ≤ x) (h1 : x < 100) : convInt L.target .ulong x = x := by c_val
example (L : Linked) (hT : L.target = .x86_64_linux) (h0 : -100 ≤ x) (h1 : x < 100) : ∃ z, convInt L.target .long x = z := ⟨_, by c_val⟩
example (h0 : -100 ≤ x) (h1 : x < 100) : wrapInt true 4 x = x := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) : wrapInt false 4 x = x := by c_val
example (h : 0 ≤ x ∧ x < 100) : intArith .add true 32 x 1 = some (x + 1) := by c_val
-- unsigned subtraction and multiplication in range
example (h0 : 10 ≤ x) (h1 : x < 100) : intArith .sub false 32 x 3 = some (x - 3) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) : intArith .mul false 32 x 3 = some (x * 3) := by c_val
end
section
variable (x y w : Int) (_hw : w < 0)
include _hw
example (h0 : 0 ≤ x) (h1 : x < 100) : intArith .bitOr false 32 x 256 = some ((x.toNat ||| 256 : Nat) : Int) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) : intArith .bitXor true 32 x 256 = some ((x.toNat ^^^ 256 : Nat) : Int) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) : ∃ z, intArith .bitOr true 32 x y = some z := ⟨_, by c_val⟩
example (h0 : 0 ≤ x) (h1 : x < 100) : intUnary .bitNot false 32 x = some (4294967295 - x) := by c_val
example (h0 : 0 ≤ x) (h1 : x < 100) : ∃ z, intUnary .bitNot false 32 x = some z := ⟨_, by c_val⟩
example : intArith .bitOr false 32 12 3 = some 15 := by c_val
example : intArith .bitXor true 32 12 5 = some 9 := by c_val
example : intUnary .bitNot true 32 (-1) = some 0 := by c_val
end

/-! ### Side conditions from hypotheses -/

-- SameFn facts, symbolic: from a hypothesis, through block bindings, past a later unrelated SameFn
example (A B C D : Act) (_h : SameFn A B) (x : String) (lv : LocalVar) (_hL : A.localVar x = some lv)
    (_bad : SameFn C D) : B.localVar x = some lv := by c_side
example (L : Linked) (A B C D : Act) (_h : SameFn A B) (x : String) (_hv : declVol ⟨L, A⟩ (.local x) = false)
    (_bad : SameFn C D) : declVol ⟨L, B⟩ (.local x) = false := by c_side
example (L : Linked) (A B C D : Act) (bb : BlockId) (_h : SameFn A B) (_hres : L.resolve A.unit "g" = some bb)
    (_bad : SameFn C D) : L.resolve B.unit "g" = some bb := by c_side
example (L : Linked) (A B C D : Act) (bb : BlockId) (xs : List String) (b : BlockId) (_h : SameFn A B)
    (_hres : L.resolve A.unit "g" = some bb) (_bad : SameFn C D) : L.resolve (bindFrom B xs b).unit "g" = some bb := by c_side
example (L : Linked) (A B C D : Act) (xs : List String) (b : BlockId) (x : String) (_h : SameFn A B)
    (_hv : declVol ⟨L, A⟩ (.local x) = false) (_bad : SameFn C D) :
    declVol ⟨L, bindFrom B xs b⟩ (.local x) = false := by c_side
-- alignment: concrete, symbolic, shadowed by a later one for another block
example (m : Mem) (b : BlockId) (hal : ∀ blk, m.blocks b = some blk → 16 ∣ blk.align) :
    ∀ blk, m.blocks b = some blk → 4 ∣ blk.align := by c_side
example (m : Mem) (b b' : BlockId) (hal : ∀ blk, m.blocks b = some blk → 16 ∣ blk.align)
    (_hal' : ∀ blk, m.blocks b' = some blk → 1 ∣ blk.align) :
    ∀ blk, m.blocks b = some blk → 4 ∣ blk.align := by c_side
example (m : Mem) (b b' : BlockId) (d : Nat) (hd : 4 ∣ d) (hal : ∀ blk, m.blocks b = some blk → d ∣ blk.align)
    (_hal' : ∀ blk, m.blocks b' = some blk → 1 ∣ blk.align) :
    ∀ blk, m.blocks b = some blk → 4 ∣ blk.align := by c_side
-- through the frame, with another block's IntsAt and alignment later
example (L : Linked) (A : Act) (S : List Scope) (m₀ M : Mem) (b b' : BlockId) (f : Nat → Int)
    (hF : Fr L m₀ A S M) (hA : IntsAt m₀ b 0 4 true 3 f) (hal : ∀ blk, m₀.blocks b = some blk → 16 ∣ blk.align)
    (_hA' : IntsAt m₀ b' 0 4 true 3 f) (_hal' : ∀ blk, m₀.blocks b' = some blk → 1 ∣ blk.align) :
    ∀ blk, M.blocks b = some blk → 4 ∣ blk.align := by c_side
example (L : Linked) (A : Act) (S : List Scope) (m₀ M : Mem) (b b' : BlockId) (f : Nat → Int)
    (hF : Fr L m₀ A S M) (hA : IntsAt m₀ b 0 4 true 3 f) (_hA' : IntsAt m₀ b' 0 4 true 3 f) :
    IntsAt M b 0 4 true 3 f := by c_side
-- Fits / ranges
example (d e : Int) (_e : e < 0) (hd : 0 ≤ d ∧ d ≤ 1) : Fits true 1 (d + 126) := by c_side
example (d : Int) (hd0 : -5 ≤ d) (hd1 : d ≤ 1) : Fits true 4 (d + 1) := by c_side
example : Fits false 1 255 := by c_side
-- c_ret with an unrelated SameFn later
example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (d : FunctionDecl) (A₀ A C D : Act) (b : BlockId) (m₀ M : Mem) (S : List Scope)
    (hA : SameFn A₀ A) (hfn : A₀.fn = d) (hF : Fr L m₀ (bindFrom A ["x"] b) S M) (_bad : SameFn C D)
    (hsc : k.scopes = scopes S)
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), a'.fn = d → Keeps m₀ (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret (.int 3) k a' stk m₂)) :
    Exec L E log Q (.ret (.int 3) k (bindFrom A ["x"] b) stk M) := by
  c_ret hk
  rfl

/-! ### Reads, operators and conversions in a frame -/

abbrev swU : QualType := .mk (.int .uint) {} none
abbrev swRdI (x : String) (l : SrcPos) : Ast.Expr := .mk (.conv .lvalue (.mk (.var (.local x)) rgI .lvalue l) false false []) rgI .rvalue l
abbrev swC (v : Int) (l : SrcPos) : Ast.Expr := .mk (.intConst v) rgI .rvalue l

section
variable {L : Linked} {A : Act} {S : List Scope} {m₀ M : Mem} {l : SrcPos} {s t : Slot} {z y : Int}
  (hT : L.target = .x86_64_linux)
  (hF : Fr L m₀ A S M) (hl : look S "x" = some s) (hlay : s.lay = .int 4 true 4) (hv : s.v = .int z)
  (hlo : LayOK L A rgI (.int 4 true 4))

include hT hF hl hlay hv hlo
-- a read, symbolic value
example : pureVal ⟨L, A⟩ M (swRdI "x" l) = some z := by c_val
-- arithmetic over it, range given
example (h0 : 0 ≤ z) (h1 : z < 100) : pureVal ⟨L, A⟩ M (.mk (.arith .add (.signed 32) (swRdI "x" l) (swC 1 l) false) rgI .rvalue l) = some (z + 1) := by c_val
-- the bounds spelled `≥` and `>`
example (h0 : z ≥ 0) (h1 : 100 > z) : pureVal ⟨L, A⟩ M (.mk (.arith .add (.signed 32) (swRdI "x" l) (swC 1 l) false) rgI .rvalue l) = some (z + 1) := by c_val
example (h0 : 0 ≤ z) (h1 : z < 100) : ∃ r, pureVal ⟨L, A⟩ M (.mk (.arith .mul (.signed 32) (swRdI "x" l) (swC 3 l) false) rgI .rvalue l) = some r := ⟨_, by c_val⟩
example : pureVal ⟨L, A⟩ M (.mk (.cmp .lt (.signed 32) (swRdI "x" l) (swC 5 l) false) rgI .rvalue l) = some (if cmpNum .lt z 5 then 1 else 0) := by c_val
example (h : z < 5) : pureVal ⟨L, A⟩ M (.mk (.cmp .lt (.signed 32) (swRdI "x" l) (swC 5 l) false) rgI .rvalue l) = some 1 := by c_val
example (h : z = 0) : pureVal ⟨L, A⟩ M (.mk (.logNot (swRdI "x" l)) rgI .rvalue l) = some 1 := by c_val
example (h0 : -100 ≤ z) (h1 : z < 100) : pureVal ⟨L, A⟩ M (.mk (.unary .neg (.signed 32) (swRdI "x" l)) rgI .rvalue l) = some (-z) := by c_val
example (h0 : -100 ≤ z) (h1 : z < 100) : pureVal ⟨L, A⟩ M (.mk (.unary .bitNot (.signed 32) (swRdI "x" l)) rgI .rvalue l) = some (-z - 1) := by c_val
example (h0 : 0 ≤ z) (h1 : z < 100) : pureVal ⟨L, A⟩ M (.mk (.conv .usualArith (swRdI "x" l) false false []) swU .rvalue l) = some z := by c_val
example (h0 : -100 ≤ z) (h1 : z < 0) : pureVal ⟨L, A⟩ M (.mk (.conv .usualArith (swRdI "x" l) false false []) swU .rvalue l) = some (z + 4294967296) := by c_val
example (h0 : 0 ≤ z) (h1 : z < 100) : pureVal ⟨L, A⟩ M (.mk (.arith .shl (.signed 32) (swRdI "x" l) (swC 2 l) false) rgI .rvalue l) = some (z * 4) := by c_val
example (h0 : 0 ≤ z) (h1 : z < 100) : pureVal ⟨L, A⟩ M (.mk (.arith .bitAnd (.signed 32) (swRdI "x" l) (swC 7 l) false) rgI .rvalue l) = some ((z.toNat &&& 7 : Nat) : Int) := by c_val
example (h0 : 0 ≤ z) (h1 : z < 100) : pureVal ⟨L, A⟩ M (.mk (.arith .div (.signed 32) (swRdI "x" l) (swC 2 l) false) rgI .rvalue l) = some (z.tdiv 2) := by c_val
-- integer conversions to `_Bool` (C17 6.3.1.2p1): synthetic `.conv .assign` nodes, checking
-- `intConvKind`; the frontend emits `.toBool` for these conversions
example (h : z = 0) : pureVal ⟨L, A⟩ M (.mk (.conv .assign (swRdI "x" l) false false []) (.mk (.int .bool) {} none) .rvalue l) = some 0 := by c_val
example (h : 0 < z) : pureVal ⟨L, A⟩ M (.mk (.conv .assign (swRdI "x" l) false false []) (.mk (.int .bool) {} none) .rvalue l) = some 1 := by c_val
-- an unrelated later read fact for another local
example (hl' : look S "y" = some t) (hlay' : t.lay = .int 4 true 4) (hv' : t.v = .int y) (h0 : 0 ≤ z) (h1 : z < 100)
    (h2 : 0 ≤ y) (h3 : y < 100) :
    pureVal ⟨L, A⟩ M (.mk (.arith .add (.signed 32) (swRdI "x" l) (swRdI "y" l) false) rgI .rvalue l) = some (z + y) := by c_val
end

/-! ### Arrays and conditionals -/

abbrev swRd (x : String) (t : QualType) (l : SrcPos) : Ast.Expr := .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l) false false []) t .rvalue l
abbrev swG (i : Ast.Expr) (l : SrcPos) : Ast.Expr := .mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay
        (.mk (.var (.global "g" none)) rgA3 .lvalue l) false false []) rgPI .rvalue l)
        i 4 false) rgPI .rvalue l) true) rgI .lvalue l) false false []) rgI .rvalue l
abbrev swP (i : Ast.Expr) (l : SrcPos) : Ast.Expr := .mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (swRd "p" rgPI l)
        i 4 false) rgPI .rvalue l) true) rgI .lvalue l) false false []) rgI .rvalue l

section
variable {L : Linked} {A : Act} {S : List Scope} {m₀ M : Mem} {l : SrcPos} {s t : Slot} {z : Int} {P : Program}
  {gv : GlobalVar} {b b' : BlockId} {f f' : Nat → Int}
  (hT : L.target = .x86_64_linux)
  (hF : Fr L m₀ A S M) (hl : look S "i" = some s) (hlay : s.lay = .int 4 true 4) (hv : s.v = .int z)
  (hlo : LayOK L A rgI (.int 4 true 4)) (hz0 : 0 ≤ z) (hz1 : z < 3)
include hT hF hl hlay hv hlo hz0 hz1

-- g[i], symbolic index, a later IntsAt and alignment of another block
example (hu : L.units[A.unit]? = some P)
    (hres : L.resolve A.unit "g" = some b) (hA : IntsAt m₀ b 0 4 true 3 f)
    (hg : P.globals.toList.find? (·.symbol == "g") = some gv) (hgt : gv.type = rgA3)
    (hal : ∀ blk, m₀.blocks b = some blk → 16 ∣ blk.align)
    (_hA' : IntsAt m₀ b' 0 4 true 3 f') (_hal' : ∀ blk, m₀.blocks b' = some blk → 1 ∣ blk.align) :
    pureVal ⟨L, A⟩ M (swG (swRd "i" rgI l) l) = some (f z.toNat) := by
  c_val
-- p[i], p a local pointer to b, IntsAt in M; another block's IntsAt later
example (hlp : look S "p" = some t) (hlayp : t.lay = .ptr) (hvp : t.v = .ptr (.blk b 0 .whole))
    (hlop : LayOK L A rgPI .ptr) (hA : IntsAt M b 0 4 true 3 f) (_hA' : IntsAt M b' 0 4 true 3 f') :
    pureVal ⟨L, A⟩ M (swP (swRd "i" rgI l) l) = some (f z.toNat) := by
  c_val
example (hlp : look S "p" = some t) (hlayp : t.lay = .ptr) (hvp : t.v = .ptr (.blk b 0 .whole))
    (hlop : LayOK L A rgPI .ptr) (hA : IntsAt m₀ b 0 4 true 3 f) (_hA' : IntsAt m₀ b' 0 4 true 3 f') :
    pureVal ⟨L, A⟩ M (swP (.mk (.intConst 1) rgI .rvalue l) l) = some (f 1) := by
  c_val
-- a conditional in CS
example : CS ⟨L, A⟩ M (if z ≠ 0 then 5 else 7) (.src (.mk (.cond (swRd "i" rgI l) (.mk (.intConst 5) rgI .rvalue l)
    (.mk (.intConst 7) rgI .rvalue l)) rgI .rvalue l)) := by c_val
example (h : z = 0) : CS ⟨L, A⟩ M 7 (.src (.mk (.cond (swRd "i" rgI l) (.mk (.intConst 5) rgI .rvalue l)
    (.mk (.intConst 7) rgI .rvalue l)) rgI .rvalue l)) := by c_val
-- arithmetic over a conditional (`CS.asrc`), the result computed and given
example : ∃ r, CS ⟨L, A⟩ M r (.src (.mk (.arith .add (.signed 32) (swC 2 l) (.mk (.cond (swRd "i" rgI l)
    (.mk (.intConst 5) rgI .rvalue l) (.mk (.intConst 7) rgI .rvalue l)) rgI .rvalue l) false) rgI .rvalue l)) :=
  ⟨_, by c_val⟩
example (h : z = 0) : CS ⟨L, A⟩ M 9 (.src (.mk (.arith .add (.signed 32) (swC 2 l) (.mk (.cond (swRd "i" rgI l)
    (.mk (.intConst 5) rgI .rvalue l) (.mk (.intConst 7) rgI .rvalue l)) rgI .rvalue l) false) rgI .rvalue l)) := by
  c_val
end

end VerifiedCC.Logic.VCG.Examples
