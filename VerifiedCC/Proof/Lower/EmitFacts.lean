/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.AtomPins
import VerifiedCC.Proof.Lower.BfPins
import VerifiedCC.Proof.Lower.SELow
import VerifiedCC.Proof.Lower.LinChecks
import VerifiedCC.Proof.Lower.CodeFunc
import VerifiedCC.Proof.Common.CompatSig

import VerifiedCC.Proof.Lower.VlaTyped
/-!
# The symbols and calls of the lowered code

For emission's totality (`Emit.total'`: `NamesOk.refs`, and the
`unitChecks` clauses `callResolved`, `callDeclared`, `callArgsOk`): the
code the lowering of a `Typed` function produces refers only to symbols
the unit declares, by their linkage (`SymGood`: `refOf s ln` with
`C.declLinkage P s = some ln`) and only to symbols its definitions
use (`s ∈ C.usedSyms P`), or to the internal object of one of its string
literals (`P.strings`, by its symbol); and every call is a direct call of a function
the unit declares, through a prototyped type compatible with the
declaration's, or an indirect call (fn-ptr F3a) with at most
`Slice.maxCallArgs` arguments, at the signature of its call type (`Slice.callType`:
that type, extended by the trailing arguments' types for a variadic
one; `CallGood`).

`lowR_good` (expressions, by induction on `LowRAt X fl`) and
`lowS_good` (statements, by induction on `LowSAt fl`, `Lower.retMem`'s
`return x;` included) state it at the flag `fl`, with the typing at `fl`, by `Lc.Stmt.Every` (`LinChecks.lean`);
the shipped `lower` takes `fl = true`.

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend

/-! ### The predicates -/

/-- Every symbol an expression names satisfies `G`. -/
def ESyms (G : SymRef → Prop) : {t : Sty} → IR.Expr t → Prop
  | _, .sym g => G g
  | _, .bin _ a b => ESyms G a ∧ ESyms G b
  | _, .shift _ a b => ESyms G a ∧ ESyms G b
  | _, .cmp _ a b => ESyms G a ∧ ESyms G b
  | _, .un _ a => ESyms G a
  | _, .lnot a => ESyms G a
  | _, .conv a => ESyms G a
  | _, .fneg a | _, .ftruth a | _, .itof a | _, .ftoi a => ESyms G a
  | _, .fcmp _ a b => ESyms G a ∧ ESyms G b
  | _, .temp _ | _, .const _ | _, .slot _ | _, .null | _, .fconst _ => True

section
open BitOps

theorem esyms_c64 {G : SymRef → Prop} (v : Nat) : ESyms G (c64 v) := trivial

theorem esyms_popE {G : SymRef → Prop} {x : U64} (hx : ESyms G x) : ∀ n, ESyms G (popE x n)
  | 0 => trivial
  | n + 1 => by simp only [popE, bitAt, c64, ESyms]; exact ⟨esyms_popE hx n, ⟨hx, trivial⟩, trivial⟩

theorem esyms_clzE {G : SymRef → Prop} {x : U64} (hx : ESyms G x) : ∀ n, ESyms G (clzE x n)
  | 0 => trivial
  | n + 1 => by simp only [clzE, c64, ESyms]; exact ⟨esyms_clzE hx n, ⟨hx, trivial⟩⟩

theorem esyms_ctzE {G : SymRef → Prop} {x : U64} (hx : ESyms G x) : ∀ n, ESyms G (ctzE x n)
  | 0 => trivial
  | n + 1 => by simp only [ctzE, c64, ESyms]; exact ⟨esyms_ctzE hx n, ⟨⟨hx, trivial⟩, trivial⟩⟩

theorem esyms_bswapE {G : SymRef → Prop} : ∀ {x : U64} (_ : ESyms G x) (n : Nat), ESyms G (bswapE x n)
  | _, _, 0 => trivial
  | x, hx, n + 1 => by
    have h' : ESyms G (.shift .shr x (c64 8) : U64) := by simp only [c64, ESyms]; exact ⟨hx, trivial⟩
    simp only [bswapE, c64, ESyms]; exact ⟨⟨⟨hx, trivial⟩, trivial⟩, esyms_bswapE h' n⟩

/-- The lowered byte swap or bit count names the operand's symbols. -/
theorem esyms_bitExpr {G : SymRef → Prop} {b : Builtin} {w s} {v : IR.Expr (.int w s)} {r : IR.AExpr}
    (h : bitExpr? b v = some r) (hv : ESyms G v) : ESyms G r.2 := by
  unfold bitExpr? at h
  split at h
  · cases h
    have hl : ESyms G (lowBits v) := by simp only [lowBits, c64, ESyms]; exact ⟨hv, trivial⟩
    simp only [ESyms]
    cases b <;> first
      | exact esyms_popE hl _ | exact esyms_clzE hl _ | exact esyms_ctzE hl _
      | exact esyms_bswapE hl _ | exact trivial
  · cases h
end

/-- Every symbol an instruction names (its expressions', a direct call's
callee) satisfies `G`. -/
def ISyms (G : SymRef → Prop) : IR.Instr → Prop
  | .set _ e => ESyms G e
  | .load _ p _ _ => ESyms G p
  | .store p v _ => ESyms G p ∧ ESyms G v
  | .init p v _ => ESyms G p ∧ ESyms G v
  | .ptrAdd _ p k _ _ => ESyms G p ∧ ESyms G k
  | .ptrCmp _ _ p q => ESyms G p ∧ ESyms G q
  | .ptrDiff _ p q _ => ESyms G p ∧ ESyms G q
  | .ptrAddDyn _ p k _ st => ESyms G p ∧ ESyms G k ∧ ESyms G st
  | .ptrDiffDyn _ p q st => ESyms G p ∧ ESyms G q ∧ ESyms G st
  | .aload _ p _ _ _ => ESyms G p
  | .astore p v _ _ | .armw _ _ p v _ _ _ => ESyms G p ∧ ESyms G v
  | .afence _ | .asfence _ => True
  | .vaStart p | .vaEnd p => ESyms G p
  | .vaArg _ p _ => ESyms G p
  | .ptrToInt _ p => ESyms G p
  | .intToPtr _ e => ESyms G e
  | .ptrTruth _ p => ESyms G p
  | .copy d s _ _ | .vaCopy d s => ESyms G d ∧ ESyms G s
  | .bfload _ p _ _ => ESyms G p
  | .bfstore p v _ _ _ => ESyms G p ∧ ESyms G v
  | .call _ f _ args => (match f with
      | .direct g => G g
      | .indirect p => ESyms G p) ∧ ∀ a ∈ args, ESyms G a.2
  | .farith _ _ a b => ESyms G a ∧ ESyms G b
  | .fconv _ a => ESyms G a
  | .vload _ p _ _ => ESyms G p
  | .vstore p v _ => ESyms G p ∧ ESyms G v

/-- A symbol of unit `P` by its linkage, used by its definitions (`S`),
or the internal symbol of one of its string literals (`Lower.strGlobal`). -/
def SymGood (P : Ast.Program) (S : List String) (r : SymRef) : Prop :=
  (∃ s ln, r = refOf s ln ∧ C.declLinkage P s = some ln ∧ s ∈ S) ∨ ∃ d ∈ P.strings.toList, r = ⟨d.symbol, true⟩

/-- A call is a direct call of a function `d` the unit declares (the first
of that symbol), used by the unit's definitions (`S`), through a type
`fty` compatible with `d`'s declared type (`C.funCompatIn` within the unit, `C.EnumCmp.within`: an enumerated type compatible with its integer type, C17 6.7.2.2p4) and
with `Slice.CallDefOK` (both prototyped, `d` a definition whose entry
type, `Slice.defType`, is compatible with the call's, or `d` a
declaration without a prototype called with no argument through an
`fty` without one and with no parameter list), two separate
conditions, at the signature of the type
it passes its arguments `args` as (`Slice.callType`: `fty`'s, or for a
variadic `fty` or one without a prototype, extended by the trailing
arguments, all of them without a prototype), its trailing arguments' C
types aside (`Sig.vaTys`); or an indirect call (fn-ptr F3a) at the
signature, with floating types (fn-ptr F3c), of a call type (for a
variadic `fty`, since fn-ptr F3d, extended by the trailing arguments)
with at most `Slice.maxCallArgs` parameters of class INTEGER and
`Slice.maxSseArgs` of class SSE (`Typed.calleeCompat`, and
`Typed.callArity` for a variadic one), its trailing arguments' C types
and the variadic mark aside too (`Sig.vaTys`, `Sig.va`). A call's type is `Typed.funTypeOk` with floats at the volatile flag
`vol` of the typing its expression was lowered at. -/
def CallGood (P : Ast.Program) (S : List String) (i : IR.Instr) (vol : Bool := false) : Prop :=
  match i with
  | .call _ (.indirect _) sig _ => ∃ fty args, sigOf? P.enums Target.x86_64_linux (Slice.callType fty args) true = some { sig with vaTys := [], va := false } ∧
      Slice.intCount (Slice.callType fty args).params ≤ Slice.maxCallArgs ∧
      Slice.sseCount (Slice.callType fty args).params ≤ Slice.maxSseArgs ∧
      Typed.funTypeOk P.enums (Slice.callType fty args) true vol = true
  | .call dst (.direct g) sig _ => ∃ s ln d fty args, g = refOf s ln ∧ C.declLinkage P s = some ln ∧ s ∈ S ∧
      P.functions.toList.find? (·.symbol == s) = some d ∧
        C.funCompatIn (· == ·) (C.EnumCmp.within P.enums) d.type fty = true ∧
      Slice.CallDefOK d fty args ∧ sigOf? P.enums Target.x86_64_linux (Slice.callType fty args) true = some { sig with vaTys := [], va := false } ∧
      dst.map (·.1) = sig.ret ∧ Typed.callArity fty args = true ∧
      Typed.funTypeOk P.enums (Slice.callType fty args) true vol = true
  | _ => True

/-- What the lowered code's instructions satisfy. -/
def IGood (P : Ast.Program) (S : List String) (vol : Bool := false) (i : IR.Instr) : Prop :=
  ISyms (SymGood P S) i ∧ CallGood P S i vol

/-- What its conditions satisfy. -/
def CGood (P : Ast.Program) (S : List String) {w : Bits} {s : Bool} (c : IR.Expr (.int w s)) : Prop :=
  ESyms (SymGood P S) c

/-- What its returned values satisfy. -/
def RGood (P : Ast.Program) (S : List String) (v : Option AExpr) : Prop := ∀ e, v = some e → ESyms (SymGood P S) e.2

/-- Code of good statements. -/
def CodeGood (P : Ast.Program) (S : List String) (code : List St) (vol : Bool := false) : Prop :=
  ∀ st ∈ code, st.Every (IGood P S vol) (CGood P S) (RGood P S)

section
variable {P : Ast.Program} {S : List String} {vo : Bool}

theorem CodeGood.nil : CodeGood P S [] vo := fun _ h => nomatch h

theorem CodeGood.append {a b : List St} (ha : CodeGood P S a vo) (hb : CodeGood P S b vo) : CodeGood P S (a ++ b) vo := by
  intro st h; rcases List.mem_append.1 h with h | h
  · exact ha st h
  · exact hb st h

theorem CodeGood.one {st : St} (h : st.Every (IGood P S vo) (CGood P S) (RGood P S)) : CodeGood P S [st] vo := by
  intro st' h'; rw [List.mem_singleton] at h'; subst h'; exact h

theorem CodeGood.cons {st : St} {code : List St} (h : st.Every (IGood P S vo) (CGood P S) (RGood P S))
    (hc : CodeGood P S code vo) : CodeGood P S (st :: code) vo := by
  intro st' h'; rcases List.mem_cons.1 h' with rfl | h'
  · exact h
  · exact hc st' h'

theorem CodeGood.instr {i : IR.Instr} (hs : ISyms (SymGood P S) i) (hc : CallGood P S i vo) :
    CodeGood P S [.instr i] vo := CodeGood.one ⟨hs, hc⟩

theorem CodeGood.seq {code : List St} (h : CodeGood P S code vo) :
    (seqList code).Every (IGood P S vo) (CGood P S) (RGood P S) := Lc.every_seqList h

end

@[simp] theorem esyms_constOf {G : SymRef → Prop} {w : Bits} {s : Bool} {v : Int} :
    ESyms G (constOf w s v) = True := rfl

/-! ### Typing facts -/

theorem argList_expr {Y : Typed.Ctx} {fl vo am bf : Bool} : ∀ {es : List Ast.Expr} {qs : List QualType},
    Typed.argList Y es qs fl false vo am bf = true → ∀ e ∈ es, Typed.expr Y e fl false vo am bf = true
  | [], [], _ => fun _ h => nomatch h
  | e :: es, q :: qs, h => by
    have h' : Typed.expr Y e fl false vo am bf = true ∧ Typed.argList Y es qs fl false vo am bf = true := by
      cases fl <;> cases vo <;> simp only [Typed.argList, Bool.and_eq_true] at h <;> exact ⟨h.1.1.1, h.2⟩
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact h'.1
    · exact argList_expr h'.2 e' he'
  | [], _ :: _, h => by cases fl <;> simp [Typed.argList] at h
  | _ :: _, [], h => by cases fl <;> simp [Typed.argList] at h

theorem funTypeOk_prototyped {es : Array EnumInfo} {f : FunType} {fl : Bool} (h : Typed.funTypeOk es f fl = true) :
    f.prototyped = true := by
  cases fl <;> simp only [Typed.funTypeOk, Bool.and_eq_true] at h <;> exact h.1.1.2

/-- A function type `Typed` takes at either flag it takes with the floats slice. -/
theorem funTypeOk_atTrue {es : Array EnumInfo} {f : FunType} {fl vo : Bool} (h : Typed.funTypeOk es f fl vo = true) :
    Typed.funTypeOk es f true vo = true := by
  cases fl
  · simp only [Typed.funTypeOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨⟨h.1.1, fun q hq => .inl (h.1.2 q hq)⟩, h.2.elim (fun h => .inl (.inl h)) .inr⟩
  · exact h

theorem callee_direct {Y : Typed.Ctx} {fn : Ast.Expr} (h : Typed.callee Y fn = true) :
    ∃ f, directOf fn = some f ∧ (C.declLinkage Y.P f).isSome = true := by
  unfold Typed.callee at h
  split at h
  · exact ⟨_, rfl, h⟩
  · cases h

theorem exprArrRefs_toList (a : Array Ast.Expr) : C.exprArrRefs a = C.exprListRefs a.toList := by
  cases a; rfl

theorem exprListRefs_mem {S : List String} : ∀ {es : List Ast.Expr}, (∀ s ∈ C.exprListRefs es, s ∈ S) →
    ∀ e ∈ es, ∀ s ∈ C.exprRefs e, s ∈ S
  | [], _ => fun _ h => nomatch h
  | e :: es, h => by
    intro e' he' s hs
    simp only [C.exprListRefs, List.mem_append] at h
    rcases List.mem_cons.1 he' with rfl | he'
    · exact h s (.inl hs)
    · exact exprListRefs_mem (fun s hs => h s (.inr hs)) e' he' s hs

theorem calleeCompat_of {Y : Typed.Ctx} {fty : FunType} {fn : Ast.Expr} {f : String} {args : Array Ast.Expr}
    (h : Typed.calleeCompat Y fty fn = true ∧ Slice.unprotoCallOk Y.P.functions fn fty args = true)
    (hd : directOf fn = some f) :
    ∃ d, Y.P.functions.toList.find? (·.symbol == f) = some d ∧
      C.funCompatIn (· == ·) (C.EnumCmp.within Y.P.enums) d.type fty = true ∧
      Slice.CallDefOK d fty args := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := directOf_some hd
  obtain ⟨h, hu⟩ := h
  simp only [Typed.calleeCompat] at h
  split at h
  · exact ⟨_, ‹_›, h, Slice.callDefOK_of hu ‹_›⟩
  · cases h

/-- A call through a pointer to a function (fn-ptr F3a, F3c) is through a
type with at most `Slice.maxCallArgs` named parameters, at most
`Slice.maxSseArgs` of them of class SSE; since fn-ptr F3d the type may
be variadic. -/
theorem calleeCompat_indirect {Y : Typed.Ctx} {fty : FunType} {fn : Ast.Expr}
    (h : Typed.calleeCompat Y fty fn = true) (hd : directOf fn = none) :
    fty.params.length ≤ Slice.maxCallArgs ∧ Slice.sseCount fty.params ≤ Slice.maxSseArgs := by
  unfold Typed.calleeCompat at h
  split at h
  · simp [directOf] at hd
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.2, h.2⟩

/-- The bounds of a call through a pointer to a function at its call type
(`Slice.callType`): for a non-variadic prototyped type, the type's own
(`calleeCompat_indirect`); for a variadic one (fn-ptr F3d), the
per-class counts `Typed.callArity` asks; for one without a prototype
(fn-ptr F3e), the arguments' types, pointers (`Slice.unprotoIndirectOk`),
at most `Slice.maxCallArgs` of them and none of class SSE. -/
theorem indirect_callType_bounds {fty : FunType} {args : Array Ast.Expr}
    (hn : fty.params.length ≤ Slice.maxCallArgs) (hs : Slice.sseCount fty.params ≤ Slice.maxSseArgs)
    (hpro : fty.prototyped = true ∨ Slice.unprotoIndirectOk fty args = true) (ha : Typed.callArity fty args = true) :
    Slice.intCount (Slice.callType fty args).params ≤ Slice.maxCallArgs ∧
      Slice.sseCount (Slice.callType fty args).params ≤ Slice.maxSseArgs := by
  cases hp : fty.prototyped
  · obtain ⟨-, hn₀, hsz, hpa⟩ := Slice.unprotoIndirectOk_facts (hpro.resolve_left (by simp [hp]))
    rw [Slice.callType_params_unproto hp hn₀]
    have hnone : ∀ a ∈ args.toList, Slice.sseTy a.ty = false := fun a h => by
      obtain ⟨t, q, w, he, -⟩ := hpa a h
      obtain ⟨n, ⟨c, qs, w'⟩, cat, l⟩ := a
      simp only [Ast.Expr.ty, QualType.ty] at he
      subst he
      rfl
    have h0 : Slice.sseCount (args.toList.map (·.ty)) = 0 := by
      simp only [Slice.sseCount, List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_map]
      rintro _ ⟨a, ha', rfl⟩
      simp [hnone a ha']
    refine ⟨Nat.le_trans (List.length_filter_le _ _) (by simpa using hsz), by rw [h0]; exact Nat.zero_le _⟩
  cases hv : fty.variadic
  · rw [Slice.callType_of_not_variadic hv hp]
    exact ⟨Nat.le_trans (List.length_filter_le _ _) hn, hs⟩
  · simp only [Typed.callArity, hv, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ha.1.2

/-! ### Small relations -/

section
variable {P : Ast.Program} {S : List String} {vo : Bool}

theorem RGood.none : RGood P S none := fun _ h => nomatch h

theorem RGood.of {v : AExpr} (h : ESyms (SymGood P S) v.2) : RGood P S (some v) := by
  intro e he; cases he; exact h

theorem RGood.temp {t : Sty} {x : Temp t} : RGood P S (some ⟨t, .temp x⟩) := RGood.of trivial

theorem RGood.get {v : AExpr} (h : RGood P S (some v)) : ESyms (SymGood P S) v.2 := h v rfl

theorem condR_good {fl : Bool} {v : AExpr} {n cc cv n'} (h : CondRAt fl v n cc cv n')
    (hv : ESyms (SymGood P S) v.2) : CodeGood P S cc vo ∧ ESyms (SymGood P S) cv.2.2 := by
  cases h
  · exact ⟨CodeGood.nil, hv⟩
  · refine ⟨CodeGood.cons ?_ CodeGood.nil, trivial⟩
    exact ⟨hv, trivial⟩
  · exact ⟨CodeGood.nil, hv⟩

theorem truthR_good {fl : Bool} {x : Temp .cint} {v : AExpr} {st} (h : TruthRAt x fl v st)
    (hv : ESyms (SymGood P S) v.2) : st.Every (IGood P S vo) (CGood P S) (RGood P S) := by
  cases h
  · exact ⟨⟨hv, trivial⟩, trivial⟩
  · exact ⟨hv, trivial⟩
  · exact ⟨hv, trivial⟩

theorem fltConvR_good {v : AExpr} {t n st} (h : FltConvR v t n st) (hv : ESyms (SymGood P S) v.2) :
    st.Every (IGood P S vo) (CGood P S) (RGood P S) := by
  cases h <;> exact ⟨hv, trivial⟩

theorem arithR_good {op : ArithOp} {a b r : AExpr} (h : ArithR op a b r) (ha : ESyms (SymGood P S) a.2)
    (hb : ESyms (SymGood P S) b.2) : ESyms (SymGood P S) r.2 := by
  cases h
  · exact ⟨ha, hb⟩
  · exact ⟨ha, hb⟩

theorem ptrAddR_good {p : IR.Expr .ptr} {scale : Nat} {v : AExpr} {sub n cx x n'} (h : PtrAddR p scale v sub n cx x n')
    (hp : ESyms (SymGood P S) p) (hv : ESyms (SymGood P S) v.2) : CodeGood P S cx vo ∧ ESyms (SymGood P S) x := by
  cases h
  · exact ⟨CodeGood.cons ⟨hv, trivial⟩ (CodeGood.cons ⟨⟨hp, trivial⟩, trivial⟩ CodeGood.nil), trivial⟩
  · exact ⟨CodeGood.cons ⟨hv, trivial⟩ (CodeGood.cons ⟨trivial, trivial⟩
      (CodeGood.cons ⟨⟨hp, trivial⟩, trivial⟩ CodeGood.nil)), trivial⟩

theorem offR_good {base : IR.Expr .ptr} {off n c a n'} (h : OffR base off n c a n') (hb : ESyms (SymGood P S) base) :
    CodeGood P S c vo ∧ ESyms (SymGood P S) a := by
  cases h
  · exact ⟨CodeGood.nil, hb⟩
  · refine ⟨CodeGood.cons ?_ CodeGood.nil, trivial⟩
    exact ⟨⟨hb, trivial⟩, trivial⟩

theorem setsFrom_good : ∀ (n : Nat) (es : List AExpr), (∀ e ∈ es, ESyms (SymGood P S) e.2) →
    CodeGood P S (Overflow.setsFrom n es) vo
  | _, [], _ => CodeGood.nil
  | n, ⟨t, e⟩ :: es, h => by
    simp only [Overflow.setsFrom]
    exact CodeGood.cons ⟨h ⟨t, e⟩ (by simp), trivial⟩
      (setsFrom_good (n + 1) es (fun e' he' => h e' (List.mem_cons_of_mem _ he')))

theorem ovfSets_good {o : OverflowOp} {wa sa wb sb} {ea : IR.Expr (.int wa sa)} {eb : IR.Expr (.int wb sb)}
    {wk sk n es} (h : Overflow.sets o ea eb wk sk n = some es) (ha : ESyms (SymGood P S) ea)
    (hb : ESyms (SymGood P S) eb) : ∀ e ∈ es, ESyms (SymGood P S) e.2 := by
  cases o <;> simp only [Overflow.sets, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp_all [Overflow.fit, Overflow.lowOf, Overflow.highOf, Overflow.lo32, Overflow.hi32, ESyms, BitOps.c64]

end

/-! ### Expressions -/

section
variable {X : ECtx} {Y : Typed.Ctx} {S : List String} {vo : Bool}

/-- **The lowered code of a `Typed` expression** names only good symbols
and makes only good calls, at either flag `fl`. -/
theorem lowR_good (hT : X.T = Target.x86_64_linux) (hY : Y.P.view = X.P) {fl am bf : Bool} {e n code r n'}
    (h : LowRAt X fl e n code r n') :
    Typed.expr Y e fl false vo am bf = true → (∀ s ∈ C.exprRefs e, s ∈ S) → CodeGood Y.P S code vo ∧ RGood Y.P S r := by
  have hYl : ∀ s, X.P.linkage s = C.declLinkage Y.P s := fun s => by rw [← hY]; rfl
  have hYs : X.P.strings = Y.P.strings := by rw [← hY]; rfl
  have hYe : X.P.enums = Y.P.enums := by rw [← hY]; rfl
  apply LowRAt.rec
    (motive_1 := fun fl e _ code r _ _ => Typed.expr Y e fl false vo am bf = true → (∀ s ∈ C.exprRefs e, s ∈ S) →
      CodeGood Y.P S code vo ∧ RGood Y.P S r)
    (motive_2 := fun fl fn _ code c _ _ => (Typed.callee Y fn || Typed.expr Y fn fl false vo am bf && Typed.isFnPtrE Y.P.enums fn vo) = true →
      (∀ s ∈ C.exprRefs fn, s ∈ S) → CodeGood Y.P S code vo ∧ match c with
        | .direct g => ∃ s ln, g = refOf s ln ∧ directOf fn = some s ∧ X.P.linkage s = some ln ∧ s ∈ S
        | .indirect p => ESyms (SymGood Y.P S) p ∧ directOf fn = none)
    (motive_3 := fun fl e _ code a _ _ => Typed.lvalue Y e fl false vo am bf = true → (∀ s ∈ C.exprRefs e, s ∈ S) →
      CodeGood Y.P S code vo ∧ ESyms (SymGood Y.P S) a)
    (motive_4 := fun fl es _ code vs _ _ => (∀ e ∈ es, Typed.expr Y e fl false vo am bf = true) →
      (∀ s ∈ C.exprListRefs es, s ∈ S) → CodeGood Y.P S code vo ∧ ∀ v ∈ vs, ESyms (SymGood Y.P S) v.2) (t := h)
  case intConst => intros; exact ⟨CodeGood.nil, RGood.of (by simp)⟩
  case sizeofType => intros; exact ⟨CodeGood.nil, RGood.of (by simp)⟩
  case alignofType => intros; exact ⟨CodeGood.nil, RGood.of (by simp)⟩
  case vlaSizeof | vlaBoundExpr | vmPtrAdd | vmPtrDiff | vmPtrCompound | vmPtrIncDec =>
    -- At `vla := false` only until VLA PRs 6a/7b: `CallGood`'s `funTypeOk` refuses variably modified parameters.
    intros; exact (typed_not_vlaNode ‹Typed.expr Y _ _ false vo am bf = true› (by simp [VlaNode])).elim
  case vload =>
    intro fl e ty c l n code a n₁ t al _ _ _ hL hs hal _ _ ih ht hr
    have := ih (by typed_op ht) hr
    exact ⟨this.1.append (CodeGood.one ⟨this.2, trivial⟩), RGood.temp⟩
  case vassign =>
    intro fl lv rv ty c l n cl a n₁ t cr v n₂ al hL hs hR hal _ _ ihl ihr ht hr
    obtain ⟨g₁, g₂⟩ := expr_assignScalar ht (styOf?_noComp hs) (fun _ => hL.not_bf)
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := ihl g₁ (fun s hs => hr s (.inl hs))
    have h2 := ihr g₂ (fun s hs => hr s (.inr hs))
    exact ⟨(h1.1.append h2.1).append (CodeGood.one ⟨⟨h1.2, h2.2.get⟩, trivial⟩), RGood.of h2.2.get⟩
  case vcompound =>
    intro fl op k lv rv ct tc fc ty c l n cl a n₁ cr vr n₂ wl sl wc sc al er _ hL hR hs hs' hal hk har _ ihl ihr ht hr
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := ihl (by typed_op ht) (fun s hs => hr s (.inl hs))
    have h2 := ihr (by typed_op ht) (fun s hs => hr s (.inr hs))
    have he := arithR_good har trivial h2.2.get
    refine ⟨(h1.1.append h2.1).append ?_, RGood.temp⟩
    exact CodeGood.cons ⟨h1.2, trivial⟩ (CodeGood.cons ⟨trivial, trivial⟩ (CodeGood.cons ⟨he, trivial⟩
      (CodeGood.cons ⟨trivial, trivial⟩ (CodeGood.cons ⟨⟨h1.2, trivial⟩, trivial⟩ CodeGood.nil))))
  case vptrCompound =>
    intro fl lv i sz sub ty c l n cl a n₁ ci vi n₂ al cx x n₃ hL hI hal hX _ _ ihl ihi ht hr
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := ihl (by typed_op ht) (fun s hs => hr s (.inl hs))
    have h2 := ihi (by typed_op ht) (fun s hs => hr s (.inr hs))
    have h3 := ptrAddR_good (vo := vo) hX trivial h2.2.get
    refine ⟨CodeGood.append (CodeGood.append (CodeGood.append (h1.1.append h2.1) ?_) h3.1) ?_, RGood.of h3.2⟩
    · exact CodeGood.one ⟨h1.2, trivial⟩
    · exact CodeGood.one ⟨⟨h1.2, h3.2⟩, trivial⟩
  case vincDec =>
    intro fl pre inc lv k ct ty c l n cl a n₁ wl sl wc sc al _ hL hs hs' hal hk _ ihl ht hr
    have h1 := ihl (by typed_op ht) hr
    refine ⟨h1.1.append ?_, by cases pre <;> exact RGood.temp⟩
    exact CodeGood.cons ⟨h1.2, trivial⟩ (CodeGood.cons ⟨trivial, trivial⟩ (CodeGood.cons ⟨⟨trivial, by simp⟩, trivial⟩
      (CodeGood.cons ⟨trivial, trivial⟩ (CodeGood.cons ⟨⟨h1.2, trivial⟩, trivial⟩ CodeGood.nil))))
  case vptrIncDec =>
    intro fl pre inc lv sz ty c l n cl a n₁ al hL hal _ _ ihl ht hr
    have h1 := ihl (by typed_op ht) hr
    refine ⟨h1.1.append ?_, RGood.of trivial⟩
    exact CodeGood.cons ⟨h1.2, trivial⟩ (CodeGood.cons ⟨⟨trivial, by simp⟩, trivial⟩
      (CodeGood.cons ⟨⟨h1.2, trivial⟩, trivial⟩ CodeGood.nil))
  -- The atomic nodes (A5-4): the object's address and the operand.
  case aload =>
    intro fl obj o ty c l n code a n₁ t al lk _ _ _ ih ht hr
    cases am
    · exact (typed_atomic (by trivial) ht).elim
    have h1 := ih (by typed_op ht) hr
    exact ⟨h1.1.append (CodeGood.one ⟨h1.2, trivial⟩), RGood.temp⟩
  case astore =>
    intro fl obj val o ty c l n cl a n₁ t al lk cr v n₂ _ _ _ _ ihl ihr ht hr
    cases am
    · exact (typed_atomic (by trivial) ht).elim
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := ihl (by typed_op ht) (fun s hs => hr s (.inl hs))
    have h2 := ihr (by typed_op ht) (fun s hs => hr s (.inr hs))
    refine ⟨(h1.1.append h2.1).append (CodeGood.one ⟨⟨h1.2, h2.2.get⟩, trivial⟩), ?_⟩
    unfold storeRes; split
    · exact RGood.none
    · exact RGood.of h2.2.get
  case axchg =>
    intro fl obj val o ty c l n cl a n₁ t al lk cr v n₂ _ _ _ ihl ihr ht hr
    cases am
    · exact (typed_atomic (by trivial) ht).elim
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := ihl (by typed_op ht) (fun s hs => hr s (.inl hs))
    have h2 := ihr (by typed_op ht) (fun s hs => hr s (.inr hs))
    exact ⟨(h1.1.append h2.1).append (CodeGood.one ⟨⟨h1.2, h2.2.get⟩, trivial⟩), RGood.temp⟩
  case armwOld =>
    intro fl op k ct tc fc obj val o ty c l n cl a n₁ cr wv sv ev n₂ w s al lk rop wc sc _ _ _ _ _ _ _ _ ihl ihr ht hr
    cases am
    · exact (typed_atomic (by trivial) ht).elim
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := ihl (by typed_op ht) (fun s hs => hr s (.inl hs))
    have h2 := ihr (by typed_op ht) (fun s hs => hr s (.inr hs))
    exact ⟨(h1.1.append h2.1).append (CodeGood.cons ⟨h2.2.get, trivial⟩
      (CodeGood.one ⟨⟨h1.2, trivial⟩, trivial⟩)), RGood.temp⟩
  case armwNew =>
    intro fl op k ct tc fc obj val o ty c l n cl a n₁ cr wv sv ev n₂ w s al lk rop wc sc er _ _ _ _ _ _ _ _ har ihl ihr ht hr
    cases am
    · exact (typed_atomic (by trivial) ht).elim
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := ihl (by typed_op ht) (fun s hs => hr s (.inl hs))
    have h2 := ihr (by typed_op ht) (fun s hs => hr s (.inr hs))
    have he := arithR_good har trivial h2.2.get
    exact ⟨(h1.1.append h2.1).append (CodeGood.cons ⟨h2.2.get, trivial⟩ (CodeGood.cons ⟨⟨h1.2, trivial⟩, trivial⟩
      (CodeGood.cons ⟨trivial, trivial⟩ (CodeGood.cons ⟨he, trivial⟩ (CodeGood.one ⟨trivial, trivial⟩))))), RGood.temp⟩
  case afence => intros; exact ⟨CodeGood.one ⟨trivial, trivial⟩, RGood.none⟩
  case asfence => intros; exact ⟨CodeGood.one ⟨trivial, trivial⟩, RGood.none⟩
  -- The bit-field accesses (BF-4b): through the structure's address, as
  -- their ordinary twins.
  case bfload =>
    intro fl x c' i bty c₀ l₀ cf fe rp ty c l n code a n₁ lay sz w s hL hacc ih ht hr
    cases bf
    · exact (typed_bf (by simp [BfNode, isBfDesig]) ht).elim
    have h' := bf_typed (by simp [BfNode, isBfDesig]) ht
    simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, typed_lvalue_bf (by rfl : isBfDesig (.mk (.bitField x c' i) bty c₀ l₀) = true),
      Bool.false_eq_true, false_or] at h'
    have := ih (bfLvalue_lvalue h'.1.1) (by simpa [C.exprRefs, C.nodeRefs] using hr)
    exact ⟨this.1.append (CodeGood.one ⟨this.2, trivial⟩), RGood.temp⟩
  case bfassign =>
    intro fl x c' i bty c₀ l₀ rv ty c l n cl a n₁ cr n₂ lay sz w s v hL hacc hR ihl ihr ht hr
    cases bf
    · exact (typed_bf (by simp [BfNode, isBfDesig]) ht).elim
    obtain ⟨-, -, -, -, hsty, -⟩ := bfAcc_spec hacc
    have h' := bf_typed (by simp [BfNode, isBfDesig]) ht
    simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, typed_lvalue_bf (by rfl : isBfDesig (.mk (.bitField x c' i) bty c₀ l₀) = true),
      Bool.false_eq_true, false_or] at h'
    have g₂ : Typed.expr Y rv fl false vo am true = true := by
      rcases h'.2 with h | h
      · exact h.1.1.2
      · obtain ⟨_, _, _, _, _, _, _, _, -, hk, -⟩ := aggAssignOk_spec h
        simp only [Ast.Expr.ty] at hk; rw [hk, styOf?_comp] at hsty; cases hsty
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := ihl (bfLvalue_lvalue h'.1) (fun s hs => hr s (.inl (by simpa [C.exprRefs, C.nodeRefs] using hs)))
    have h2 := ihr g₂ (fun s hs => hr s (.inr hs))
    exact ⟨(h1.1.append h2.1).append (CodeGood.cons ⟨⟨h1.2, h2.2.get⟩, trivial⟩ (CodeGood.one ⟨h1.2, trivial⟩)),
      RGood.temp⟩
  case bfcompound =>
    intro fl op k x c' i bty c₀ l₀ rv ct tc fc fe ty c l n cl a n₁ cr vr n₂ lay sz w s wc sc er hL hacc hR hst hk har ihl ihr ht hr
    cases bf
    · exact (typed_bf (by simp [BfNode, isBfDesig]) ht).elim
    have h' := bf_typed (by simp [BfNode, isBfDesig]) ht
    simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, typed_lvalue_bf (by rfl : isBfDesig (.mk (.bitField x c' i) bty c₀ l₀) = true),
      Bool.false_eq_true, false_or] at h'
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := ihl (bfLvalue_lvalue h'.1.1.1.1.1.1.1.1.2) (fun s hs => hr s (.inl (by simpa [C.exprRefs, C.nodeRefs] using hs)))
    have h2 := ihr h'.1.1.1.1.1.2 (fun s hs => hr s (.inr hs))
    have he := arithR_good har trivial h2.2.get
    refine ⟨(h1.1.append h2.1).append ?_, RGood.temp⟩
    exact CodeGood.cons ⟨h1.2, trivial⟩ (CodeGood.cons ⟨trivial, trivial⟩ (CodeGood.cons ⟨he, trivial⟩
      (CodeGood.cons ⟨trivial, trivial⟩ (CodeGood.cons ⟨⟨h1.2, trivial⟩, trivial⟩ (CodeGood.one ⟨h1.2, trivial⟩)))))
  case bfincDec =>
    intro fl pre inc x c' i bty c₀ l₀ k ct fe ty c l n cl a n₁ lay sz w s wc sc hL hacc hst hk ihl ht hr
    cases bf
    · exact (typed_bf (by simp [BfNode, isBfDesig]) ht).elim
    have h' := bf_typed (by simp [BfNode, isBfDesig]) ht
    simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, typed_lvalue_bf (by rfl : isBfDesig (.mk (.bitField x c' i) bty c₀ l₀) = true),
      Bool.false_eq_true, false_or] at h'
    have h1 := ihl (bfLvalue_lvalue h'.1.1.1.1.1.2) (by simpa [C.exprRefs, C.nodeRefs] using hr)
    refine ⟨h1.1.append ?_, by cases pre <;> exact RGood.temp⟩
    exact CodeGood.cons ⟨h1.2, trivial⟩ (CodeGood.cons ⟨trivial, trivial⟩ (CodeGood.cons ⟨⟨trivial, by simp⟩, trivial⟩
      (CodeGood.cons ⟨trivial, trivial⟩ (CodeGood.cons ⟨⟨h1.2, trivial⟩, trivial⟩ (CodeGood.one ⟨h1.2, trivial⟩)))))
  case load =>
    intro fl e ty c l n code a n₁ t al _ _ _ hL hs hal _ _ ih ht hr
    have := ih (by typed_op ht) hr
    exact ⟨this.1.append (CodeGood.one ⟨this.2, trivial⟩), RGood.temp⟩
  case arrayDecay =>
    intro fl e ty c l n code a n₁ _ _ _ hL ih ht hr
    have := ih (by typed_op ht) hr
    exact ⟨this.1, RGood.of this.2⟩
  case funDecay =>
    intro fl e ty c l n code a n₁ _ _ _ hL ih ht hr
    have := ih (by typed_op ht) hr
    exact ⟨this.1, RGood.of this.2⟩
  case toVoid =>
    intro fl e ty c l n code r n₁ _ _ _ hR ih ht hr
    exact ⟨(ih (by typed_op ht) hr).1, RGood.none⟩
  case nullPtr =>
    intro fl e ty c l n code r n₁ _ _ _ hR hn ih ht hr
    exact ⟨(ih (by typed_op ht) hr).1, RGood.of trivial⟩
  case nullKeep =>
    intro fl e ty c l n code p n₁ _ _ _ hR ih ht hr
    exact ih (by typed_op ht) hr
  case ptrPtr =>
    intro fl e ty c l n code p n₁ _ _ _ hR ih ht hr
    exact ih (by typed_op ht) hr
  case ptrToInt =>
    intro fl e ty c l n code p n₁ w s _ _ _ hR hs ih ht hr
    have := ih (by typed_op ht) hr
    exact ⟨this.1.append (CodeGood.one ⟨this.2.get, trivial⟩), RGood.temp⟩
  case intToPtr =>
    intro fl e ty c l n code w s v n₁ _ _ _ hR ih ht hr
    have := ih (by typed_op ht) hr
    exact ⟨this.1.append (CodeGood.one ⟨this.2.get, trivial⟩), RGood.temp⟩
  case convInt =>
    intro fl k e ty c l n code w s v n₁ w' s' _ _ _ hk hR hs ih ht hr
    have he : Typed.expr Y e fl false vo am bf = true := by
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> typed_op ht
    have := ih he hr
    exact ⟨this.1.append (CodeGood.one ⟨this.2.get, trivial⟩), RGood.temp⟩
  case convPtr =>
    intro fl k e ty c l n code p n₁ _ _ _ hk hR hs ih ht hr
    have he : Typed.expr Y e fl false vo am bf = true := by
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> typed_op ht
    exact ih he hr
  case unary =>
    intro fl op k e ty c l n code w s v n₁ hR hk ih ht hr
    have := ih (by cases op <;> typed_op ht) hr
    exact ⟨this.1.append (CodeGood.one ⟨this.2.get, trivial⟩), RGood.temp⟩
  case builtin =>
    intro fl b e ty c l n code w s v n₁ r _ _ hR hb ih ht hr
    have hnv : b ≠ .vaStart ∧ b ≠ .vaEnd := by
      constructor <;> rintro rfl <;> simp [Compile.BitOps.bitExpr?, Compile.BitOps.widthOf] at hb
    have := ih (by
      rcases expr_node ht with h' | ⟨rfl, h'⟩
      · rw [node'_bit hnv] at h'; simp only [Bool.and_eq_true] at h'; exact h'.1
      · simp +decide [Typed.nodeF] at h')
      (fun s hs => hr s (by simpa [C.exprRefs, C.nodeRefs, C.exprArrRefs, C.exprListRefs] using hs))
    exact ⟨this.1.append (CodeGood.one ⟨esyms_bitExpr hb this.2.get, trivial⟩), RGood.temp⟩
  case overflow =>
    intro fl o a b p ty c l n ca wa sa ea wb sb eb ep n₁ k pq wk sk al es _ _ _ hA _ _ hs iha ht hr
    have hn : Typed.expr Y a fl false vo am bf = true ∧ Typed.expr Y b fl false vo am bf = true ∧ Typed.expr Y p fl false vo am bf = true := by
      rcases expr_node ht with h' | ⟨rfl, h'⟩
      · simp only [Typed.node', Bool.and_eq_true, and_assoc] at h'
        exact ⟨h'.1, h'.2.1, h'.2.2.1⟩
      · simp [Typed.nodeF] at h'
    have h2 := iha (by simp [hn.1, hn.2.1, hn.2.2])
      (fun s hs => hr s (by simpa [C.exprRefs, C.nodeRefs, C.exprArrRefs] using hs))
    have g₁ := h2.2 ⟨_, ea⟩ (by simp)
    have g₂ := h2.2 ⟨_, eb⟩ (by simp)
    have g₃ := h2.2 ⟨_, ep⟩ (by simp)
    exact ⟨h2.1.append ((setsFrom_good _ _ (ovfSets_good hs g₁ g₂)).append
      (CodeGood.one ⟨⟨g₃, trivial⟩, trivial⟩)), RGood.temp⟩
  case memcpyLen => intros; exact ⟨CodeGood.nil, RGood.of (esyms_constOf ▸ trivial)⟩
  case memcpy =>
    intro fl d s k ty c l n ca pd ps v n₁ _ _ _ hA iha ht hr
    have hn : Typed.expr Y d fl false vo am bf = true ∧ Typed.expr Y s fl false vo am bf = true ∧ Typed.expr Y k fl false vo am bf = true := by
      rcases expr_node ht with h' | ⟨rfl, h'⟩
      · simp only [Typed.node', Bool.and_eq_true, and_assoc] at h'
        exact ⟨h'.1, h'.2.1, h'.2.2.1⟩
      · simp [Typed.nodeF] at h'
    have h2 := iha (by simp [hn.1, hn.2.1, hn.2.2])
      (fun s hs => hr s (by simpa [C.exprRefs, C.nodeRefs, C.exprArrRefs] using hs))
    have g₁ := h2.2 ⟨_, pd⟩ (by simp)
    have g₂ := h2.2 ⟨_, ps⟩ (by simp)
    exact ⟨h2.1.append (CodeGood.one ⟨⟨g₁, g₂⟩, trivial⟩), RGood.of g₁⟩
  case vaCopy =>
    intro fl d s ty c l n ca pd ps n₁ _ _ hA iha ht hr
    have hn : Typed.expr Y d fl false vo am bf = true ∧ Typed.expr Y s fl false vo am bf = true := by
      rcases expr_node ht with h' | ⟨rfl, h'⟩
      · simp only [Typed.node', Bool.and_eq_true] at h'
        exact ⟨h'.1.1.1.1, h'.1.1.2⟩
      · simp [Typed.nodeF] at h'
    have h2 := iha (by simp [hn.1, hn.2])
      (fun s hs => hr s (by simpa [C.exprRefs, C.nodeRefs, C.exprArrRefs] using hs))
    have g₁ := h2.2 ⟨_, pd⟩ (by simp)
    have g₂ := h2.2 ⟨_, ps⟩ (by simp)
    exact ⟨h2.1.append (CodeGood.one ⟨⟨g₁, g₂⟩, trivial⟩), RGood.none⟩
  case vaStart | vaEnd =>
    intro fl e ty c l n code p n₁ _ _ hR ih ht hr
    have := ih (by typed_op ht)
      (fun s hs => hr s (by simpa [C.exprRefs, C.nodeRefs, C.exprArrRefs, C.exprListRefs] using hs))
    exact ⟨this.1.append (CodeGood.one ⟨this.2.get, trivial⟩), RGood.none⟩
  case vaArg =>
    intro fl e ty c l n code p n₁ t _ _ _ ih ht hr
    have := ih (by typed_op ht)
      (fun s hs => hr s (by simpa [C.exprRefs, C.nodeRefs] using hs))
    exact ⟨this.1.append (CodeGood.one ⟨this.2.get, trivial⟩), RGood.temp⟩
  case unreachable => intros; exact ⟨CodeGood.nil, RGood.none⟩
  case trap => intros; exact ⟨CodeGood.one trivial, RGood.none⟩
  case logNot =>
    intro fl e ty c l n code v n₁ cc cv n₂ hR hc ih ht hr
    have := ih (by typed_op ht) hr
    have hc' := condR_good (vo := vo) hc this.2.get
    exact ⟨(this.1.append hc'.1).append (CodeGood.one ⟨hc'.2, trivial⟩), RGood.temp⟩
  case toBool =>
    intro fl e ty c l n code v n₁ cc cv n₂ _ _ _ hR hc ih ht hr
    have := ih (by typed_op ht) hr
    have hc' := condR_good (vo := vo) hc this.2.get
    exact ⟨(this.1.append hc'.1).append (CodeGood.one ⟨⟨hc'.2, trivial⟩, trivial⟩), RGood.temp⟩
  case arith =>
    intro fl op k a b ty c l n ca va n₁ cb vb n₂ r _ hA hB hk har iha ihb ht hr
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := iha (by typed_op ht) (fun s hs => hr s (.inl hs))
    have h2 := ihb (by typed_op ht) (fun s hs => hr s (.inr hs))
    exact ⟨(h1.1.append h2.1).append (CodeGood.one ⟨arithR_good har h1.2.get h2.2.get, trivial⟩), RGood.temp⟩
  case cmpPtr =>
    intro fl op a b ty c l n ca pa n₁ cb pb n₂ _ hA hB iha ihb ht hr
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := iha (by typed_op ht) (fun s hs => hr s (.inl hs))
    have h2 := ihb (by typed_op ht) (fun s hs => hr s (.inr hs))
    exact ⟨(h1.1.append h2.1).append (CodeGood.one ⟨⟨h1.2.get, h2.2.get⟩, trivial⟩), RGood.temp⟩
  case cmpInt =>
    intro fl op k a b ty c l n ca w s ea n₁ cb eb n₂ _ hk hA hB iha ihb ht hr
    have hab : Typed.expr Y a fl false vo am bf = true ∧ Typed.expr Y b fl false vo am bf = true := by
      rcases expr_node ht with h' | ⟨rfl, h'⟩
      · exact node_cmp h'
      · simp_all [Typed.nodeF]
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := iha hab.1 (fun s hs => hr s (.inl hs))
    have h2 := ihb hab.2 (fun s hs => hr s (.inr hs))
    exact ⟨(h1.1.append h2.1).append (CodeGood.one ⟨⟨h1.2.get, h2.2.get⟩, trivial⟩), RGood.temp⟩
  case ptrAdd =>
    intro fl p i sz sub ty c l n cp vp n₁ ci vi n₂ cx x n₃ hP hI hX ihp ihi ht hr
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := ihp (by typed_op ht) (fun s hs => hr s (.inl hs))
    have h2 := ihi (by typed_op ht) (fun s hs => hr s (.inr hs))
    have h3 := ptrAddR_good (vo := vo) hX h1.2.get h2.2.get
    exact ⟨(h1.1.append h2.1).append h3.1, RGood.of h3.2⟩
  case ptrDiff =>
    intro fl a b sz ty c l n ca pa n₁ cb pb n₂ hA hB _ iha ihb ht hr
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := iha (by typed_op ht) (fun s hs => hr s (.inl hs))
    have h2 := ihb (by typed_op ht) (fun s hs => hr s (.inr hs))
    exact ⟨(h1.1.append h2.1).append (CodeGood.one ⟨⟨h1.2.get, h2.2.get⟩, trivial⟩), RGood.temp⟩
  case logAnd =>
    intro fl a b ty c l n ca va n₁ cc cv n₂ cb vb n₃ sb hA hC hB hT iha ihb ht hr
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := iha (by typed_op ht) (fun s hs => hr s (.inl hs))
    have h2 := ihb (by typed_op ht) (fun s hs => hr s (.inr hs))
    have hc := condR_good (vo := vo) hC h1.2.get
    refine ⟨(h1.1.append hc.1).append (CodeGood.one ⟨hc.2, ?_, show IGood _ _ _ _ from ⟨by simp [ISyms], trivial⟩⟩), RGood.temp⟩
    exact CodeGood.seq (h2.1.append (CodeGood.one (truthR_good (vo := vo) hT h2.2.get)))
  case logOr =>
    intro fl a b ty c l n ca va n₁ cc cv n₂ cb vb n₃ sb hA hC hB hT iha ihb ht hr
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := iha (by typed_op ht) (fun s hs => hr s (.inl hs))
    have h2 := ihb (by typed_op ht) (fun s hs => hr s (.inr hs))
    have hc := condR_good (vo := vo) hC h1.2.get
    refine ⟨(h1.1.append hc.1).append (CodeGood.one ⟨hc.2, show IGood _ _ _ _ from ⟨by simp [ISyms], trivial⟩, ?_⟩), RGood.temp⟩
    exact CodeGood.seq (h2.1.append (CodeGood.one (truthR_good (vo := vo) hT h2.2.get)))
  case condVoid =>
    intro fl cnd a b ty c l n cc vc n₁ ct cv n₂ ca ra n₃ cb rb n₄ hv hC hCR hA hB ihc iha ihb ht hr
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h0 := ihc (by typed_op ht) (fun s hs => hr s (.inl (.inl hs)))
    have h1 := iha (by typed_op ht) (fun s hs => hr s (.inl (.inr hs)))
    have h2 := ihb (by typed_op ht) (fun s hs => hr s (.inr hs))
    have hc := condR_good (vo := vo) hCR h0.2.get
    exact ⟨(h0.1.append hc.1).append (CodeGood.one ⟨hc.2, CodeGood.seq h1.1, CodeGood.seq h2.1⟩), RGood.none⟩
  case condVal =>
    intro fl cnd a b ty c l n cc vc n₁ ct cv n₂ t ca ea n₃ cb eb n₄ hv hC hCR hs hA hB ihc iha ihb ht hr
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h0 := ihc (by typed_op ht) (fun s hs => hr s (.inl (.inl hs)))
    have h1 := iha (by typed_op ht) (fun s hs => hr s (.inl (.inr hs)))
    have h2 := ihb (by typed_op ht) (fun s hs => hr s (.inr hs))
    have hc := condR_good (vo := vo) hCR h0.2.get
    exact ⟨(h0.1.append hc.1).append (CodeGood.one ⟨hc.2,
      CodeGood.seq (h1.1.append (CodeGood.one ⟨h1.2.get, trivial⟩)),
      CodeGood.seq (h2.1.append (CodeGood.one ⟨h2.2.get, trivial⟩))⟩), RGood.temp⟩
  case comma =>
    intro fl a b ty c l n ca ra n₁ cb rb n₂ hA hB iha ihb ht hr
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := iha (by typed_op ht) (fun s hs => hr s (.inl hs))
    have h2 := ihb (by typed_op ht) (fun s hs => hr s (.inr hs))
    exact ⟨h1.1.append h2.1, h2.2⟩
  case addrOf =>
    intro fl e ty c l n code a n₁ hL ih ht hr
    have := ih (by typed_op ht) hr
    exact ⟨this.1, RGood.of this.2⟩
  case assign =>
    intro fl lv rv ty c l n cl a n₁ t cr v n₂ al hL hs hR hal _ ihl ihr ht hr
    obtain ⟨g₁, g₂⟩ := expr_assignScalar ht (styOf?_noComp hs) (fun _ => hL.not_bf)
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := ihl g₁ (fun s hs => hr s (.inl hs))
    have h2 := ihr g₂ (fun s hs => hr s (.inr hs))
    exact ⟨(h1.1.append h2.1).append (CodeGood.one ⟨⟨h1.2, h2.2.get⟩, trivial⟩), RGood.of h2.2.get⟩
  case assignAgg =>
    intro _ lv rv e cf fe _ rty c' l' ty c l n cl a n₁ ce b n₂ k sz hrv hk hL hE hsz ihl ihe ht hr
    subst hrv
    obtain ⟨g₁, g₂, -⟩ := expr_assignAgg ht hk
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := ihl g₁ (fun s hs => hr s (.inl hs))
    have h2 := ihe g₂ (fun s hs => hr s (.inr hs))
    exact ⟨(h1.1.append h2.1).append (CodeGood.one ⟨⟨h1.2, h2.2⟩, trivial⟩), RGood.none⟩
  case compound =>
    intro fl op k lv rv ct tc fc ty c l n cl a n₁ cr vr n₂ wl sl wc sc al er _ hL hR hs hs' hal hk har ihl ihr ht hr
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := ihl (by typed_op ht) (fun s hs => hr s (.inl hs))
    have h2 := ihr (by typed_op ht) (fun s hs => hr s (.inr hs))
    have he := arithR_good har trivial h2.2.get
    refine ⟨(h1.1.append h2.1).append ?_, RGood.temp⟩
    exact CodeGood.cons ⟨h1.2, trivial⟩ (CodeGood.cons ⟨trivial, trivial⟩ (CodeGood.cons ⟨he, trivial⟩
      (CodeGood.cons ⟨trivial, trivial⟩ (CodeGood.cons ⟨⟨h1.2, trivial⟩, trivial⟩ CodeGood.nil))))
  case ptrCompound =>
    intro fl lv i sz sub ty c l n cl a n₁ ci vi n₂ al cx x n₃ hL hI hal hX ihl ihi ht hr
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := ihl (by typed_op ht) (fun s hs => hr s (.inl hs))
    have h2 := ihi (by typed_op ht) (fun s hs => hr s (.inr hs))
    have h3 := ptrAddR_good (vo := vo) hX trivial h2.2.get
    refine ⟨CodeGood.append (CodeGood.append (CodeGood.append (h1.1.append h2.1) ?_) h3.1) ?_, RGood.of h3.2⟩
    · exact CodeGood.one ⟨h1.2, trivial⟩
    · exact CodeGood.one ⟨⟨h1.2, h3.2⟩, trivial⟩
  case incDec =>
    intro fl pre inc lv k ct ty c l n cl a n₁ wl sl wc sc al _ hL hs hs' hal hk ihl ht hr
    have h1 := ihl (by typed_op ht) hr
    refine ⟨h1.1.append ?_, by cases pre <;> exact RGood.temp⟩
    exact CodeGood.cons ⟨h1.2, trivial⟩ (CodeGood.cons ⟨trivial, trivial⟩ (CodeGood.cons ⟨⟨trivial, by simp⟩, trivial⟩
      (CodeGood.cons ⟨trivial, trivial⟩ (CodeGood.cons ⟨⟨h1.2, trivial⟩, trivial⟩ CodeGood.nil))))
  case ptrIncDec =>
    intro fl pre inc lv sz ty c l n cl a n₁ al hL hal ihl ht hr
    have h1 := ihl (by typed_op ht) hr
    refine ⟨h1.1.append ?_, RGood.of trivial⟩
    exact CodeGood.cons ⟨h1.2, trivial⟩ (CodeGood.cons ⟨⟨trivial, by simp⟩, trivial⟩
      (CodeGood.cons ⟨⟨h1.2, trivial⟩, trivial⟩ CodeGood.nil))
  case callVoid =>
    intro fl fn args fty _ ty c l n cc callee n₁ ca vs n₂ sig hC hA hsig hret ihc iha ht hr
    have hn := (expr_node ht).resolve_right (by rintro ⟨-, h'⟩; simp [Typed.nodeF] at h')
    simp only [Typed.node', Bool.and_eq_true] at hn
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    obtain ⟨hcc, hcl⟩ := ihc hn.1.1.1.1.1 (fun s hs => hr s (.inl hs))
    have h2 := iha (argList_expr hn.1.2) (fun s hs => hr s (.inr (by rw [exprArrRefs_toList]; exact hs)))
    have hcm := hn.2
    refine ⟨(hcc.append h2.1).append (CodeGood.instr ?_ ?_), RGood.none⟩
    all_goals cases callee with
    | direct g =>
      obtain ⟨s, ln, rfl, hd, hl, hs⟩ := hcl
      obtain ⟨d, hfd, hcomp, hdef⟩ := calleeCompat_of hcm hd
      first
        | exact ⟨.inl ⟨s, ln, rfl, hYl s ▸ hl, hs⟩, h2.2⟩
        | exact ⟨s, ln, d, fty, args, rfl, hYl s ▸ hl, hs, hfd, hcomp, hdef,
            hYe ▸ hT ▸ sigOf?_atTrue (sigOf?_call hsig _ _), hret.symm, hn.1.1.2, funTypeOk_atTrue hn.1.1.1.1.2⟩
    | indirect p =>
      obtain ⟨hp, hd⟩ := hcl
      obtain ⟨hn', hns⟩ := calleeCompat_indirect hcm.1 hd
      have hpro := unprotoCallOk_indirect hcm.2 hd
      have hb := indirect_callType_bounds hn' hns hpro hn.1.1.2
      first
        | exact ⟨hp, h2.2⟩
        | exact ⟨fty, args, hYe ▸ hT ▸ sigOf?_atTrue (sigOf?_call hsig _ _), hb.1, hb.2,
            funTypeOk_atTrue hn.1.1.1.1.2⟩
  case callVal =>
    intro fl fn args fty _ ty c l n cc callee n₁ ca vs n₂ sig t hC hA hsig hret ihc iha ht hr
    have hn := (expr_node ht).resolve_right (by rintro ⟨-, h'⟩; simp [Typed.nodeF] at h')
    simp only [Typed.node', Bool.and_eq_true] at hn
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    obtain ⟨hcc, hcl⟩ := ihc hn.1.1.1.1.1 (fun s hs => hr s (.inl hs))
    have h2 := iha (argList_expr hn.1.2) (fun s hs => hr s (.inr (by rw [exprArrRefs_toList]; exact hs)))
    have hcm := hn.2
    refine ⟨(hcc.append h2.1).append (CodeGood.instr ?_ ?_), RGood.temp⟩
    all_goals cases callee with
    | direct g =>
      obtain ⟨s, ln, rfl, hd, hl, hs⟩ := hcl
      obtain ⟨d, hfd, hcomp, hdef⟩ := calleeCompat_of hcm hd
      first
        | exact ⟨.inl ⟨s, ln, rfl, hYl s ▸ hl, hs⟩, h2.2⟩
        | exact ⟨s, ln, d, fty, args, rfl, hYl s ▸ hl, hs, hfd, hcomp, hdef,
            hYe ▸ hT ▸ sigOf?_atTrue (sigOf?_call hsig _ _), hret.symm, hn.1.1.2, funTypeOk_atTrue hn.1.1.1.1.2⟩
    | indirect p =>
      obtain ⟨hp, hd⟩ := hcl
      obtain ⟨hn', hns⟩ := calleeCompat_indirect hcm.1 hd
      have hpro := unprotoCallOk_indirect hcm.2 hd
      have hb := indirect_callType_bounds hn' hns hpro hn.1.1.2
      first
        | exact ⟨hp, h2.2⟩
        | exact ⟨fty, args, hYe ▸ hT ▸ sigOf?_atTrue (sigOf?_call hsig _ _), hb.1, hb.2,
            funTypeOk_atTrue hn.1.1.1.1.2⟩
  case fconst32 => intros; exact ⟨CodeGood.nil, RGood.of trivial⟩
  case fconst64 => intros; exact ⟨CodeGood.nil, RGood.of trivial⟩
  case fltConv =>
    intro k e ty c l n code v n₁ t st _ _ _ hk hR hs hb hst ih ht hr
    have he : Typed.expr Y e true false vo am bf = true := by
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> typed_op ht
    have := ih he hr
    exact ⟨this.1.append (CodeGood.one (fltConvR_good hst this.2.get)), RGood.temp⟩
  case fneg =>
    intro k e ty c l n code f x n₁ hR hk ih ht hr
    have := ih (by typed_op ht) hr
    exact ⟨this.1.append (CodeGood.one ⟨this.2.get, trivial⟩), RGood.temp⟩
  case farith =>
    intro op k a b ty c l n ca f ea n₁ cb eb n₂ o _ hA hB hk ho iha ihb ht hr
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := iha (by typed_op ht) (fun s hs => hr s (.inl hs))
    have h2 := ihb (by typed_op ht) (fun s hs => hr s (.inr hs))
    exact ⟨(h1.1.append h2.1).append (CodeGood.one ⟨⟨h1.2.get, h2.2.get⟩, trivial⟩), RGood.temp⟩
  case fcmp =>
    intro op k a b ty c l n ca f ea n₁ cb eb n₂ _ hk hA hB hc iha ihb ht hr
    have hab : Typed.expr Y a true false vo am bf = true ∧ Typed.expr Y b true false vo am bf = true := by
      rcases expr_node ht with h' | ⟨-, h'⟩
      · exact node_cmp h'
      · simp_all [Typed.nodeF]
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := iha hab.1 (fun s hs => hr s (.inl hs))
    have h2 := ihb hab.2 (fun s hs => hr s (.inr hs))
    exact ⟨(h1.1.append h2.1).append (CodeGood.one ⟨⟨h1.2.get, h2.2.get⟩, trivial⟩), RGood.temp⟩
  case fcompound =>
    intro op k lv rv ct tc fc ty c l n cl a n₁ cr f er n₂ tl al o y z _ hL hR hs hs' hb hal hk ho hy hz ihl ihr ht hr
    simp only [C.exprRefs, C.nodeRefs, List.mem_append] at hr
    have h1 := ihl (by typed_op ht) (fun s hs => hr s (.inl hs))
    have h2 := ihr (by typed_op ht) (fun s hs => hr s (.inr hs))
    refine ⟨(h1.1.append h2.1).append ?_, RGood.temp⟩
    exact CodeGood.cons ⟨h1.2, trivial⟩ (CodeGood.cons (fltConvR_good hy trivial)
      (CodeGood.cons ⟨⟨trivial, h2.2.get⟩, trivial⟩ (CodeGood.cons (fltConvR_good hz trivial)
        (CodeGood.cons ⟨⟨h1.2, trivial⟩, trivial⟩ CodeGood.nil))))
  case fincDec =>
    intro pre inc lv k ct ty c l n cl a n₁ f al _ hL hs hs' hal hk ihl ht hr
    have h1 := ihl (by typed_op ht) hr
    refine ⟨h1.1.append ?_, by cases pre <;> exact RGood.temp⟩
    exact CodeGood.cons ⟨h1.2, trivial⟩ (CodeGood.cons ⟨⟨trivial, by cases f <;> trivial⟩, trivial⟩
      (CodeGood.cons ⟨⟨h1.2, trivial⟩, trivial⟩ CodeGood.nil))
  case direct =>
    intro _ fn f n ln hd hl ht hr
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := directOf_some hd
    exact ⟨CodeGood.nil, f, ln, rfl, hd, hl, hr f (by simp [C.exprRefs, C.nodeRefs])⟩
  case indirect =>
    intro _ fn n code p n₁ hd hR ih ht hr
    rcases Bool.or_eq_true_iff.1 ht with ht | ht
    · obtain ⟨f, hf, -⟩ := callee_direct ht
      rw [hf] at hd; cases hd
    · have := ih (Bool.and_eq_true_iff.1 ht).1 hr
      exact ⟨this.1, this.2.get, hd⟩
  case «local» =>
    intro _ x ty c l n s hs ht hr
    exact ⟨CodeGood.nil, trivial⟩
  case global =>
    intro _ g ty c l n ln hl ht hr
    exact ⟨CodeGood.nil, .inl ⟨g, ln, rfl, hYl g ▸ hl, hr g (by simp [C.exprRefs, C.nodeRefs])⟩⟩
  case str =>
    intro _ s ty c l n _ hs _ _
    rw [hYs, ← Array.any_toList] at hs
    obtain ⟨d, hd, he⟩ := List.any_eq_true.1 hs
    exact ⟨CodeGood.nil, .inr ⟨d, hd, by rw [beq_iff_eq.1 he]⟩⟩
  case deref =>
    intro fl e ty c l n code p n₁ _ hR ih ht hr
    simp only [Typed.lvalue, Bool.and_eq_true] at ht
    have := ih ht.1 hr
    exact ⟨this.1, this.2.get⟩
  case member =>
    intro _ e c i ty cat l n code p n₁ mb hL hmb ih ht hr
    simp only [Typed.lvalue, Bool.and_eq_true] at ht
    have := ih ht.1.1 hr
    exact ⟨this.1.append (CodeGood.instr ⟨this.2, by simp⟩ trivial), trivial⟩
  case nil => intro _ n _ _; exact ⟨CodeGood.nil, fun _ h => nomatch h⟩
  case cons =>
    intro _ e es n c v n₁ cs vs n₂ hR hA ihr iha ht hr
    simp only [C.exprListRefs, List.mem_append] at hr
    have h1 := ihr (ht e (by simp)) (fun s hs => hr s (.inl hs))
    have h2 := iha (fun e' he' => ht e' (List.mem_cons_of_mem _ he')) (fun s hs => hr s (.inr hs))
    refine ⟨h1.1.append h2.1, fun v' hv' => ?_⟩
    rcases List.mem_cons.1 hv' with rfl | hv'
    · exact h1.2.get
    · exact h2.2 v' hv'

end

/-! ### Statements -/

section
variable {E : ECtx} {Y : Typed.Ctx} {S : List String} {ret : QualType}

theorem zeroL_good {vo : Bool} {base : IR.Expr .ptr} {es : Nat} (hb : ESyms (SymGood Y.P S) base) :
    ∀ {k n cs n'}, ZeroL base es k n cs n' → CodeGood Y.P S cs vo := by
  intro k n cs n' h
  cases h with
  | one => exact CodeGood.one ⟨⟨hb, by simp [ESyms, constOf]⟩, trivial⟩
  | mk =>
  refine CodeGood.cons ⟨by simp [ISyms, ESyms, constOf], trivial⟩ (CodeGood.one ?_)
  simp only [Lc.Stmt.Every, zeroBody]
  exact ⟨⟨by simp [CGood, ESyms, constOf], trivial, trivial⟩, ⟨⟨hb, trivial⟩, trivial⟩,
    ⟨by simp [ISyms, ESyms, constOf], trivial⟩, ⟨by simp [ISyms, ESyms, constOf], trivial⟩⟩

theorem strSt_good {vo : Bool} {s : SlotId} : ∀ {off bs n cs n'}, StrSt s off bs n cs n' → CodeGood Y.P S cs vo := by
  intro off bs n cs n' h
  induction h with
  | nil => exact CodeGood.nil
  | @cons off bs n w co a n₁ cs n₂ _ _ hO _ ih =>
    have h2 := offR_good (vo := vo) hO (P := Y.P) (S := S) trivial
    exact (h2.1.append (CodeGood.instr (i := .init a (constOf w false (C.natOfBytes (bs.take (pieceLen bs.length)) : Nat)) 1)
      ⟨h2.2, by simp [ESyms, constOf]⟩ trivial)).append ih

theorem strFill_good {vo : Bool} {s : SlotId} {o w count M n cs n'} (h : StrFill s o w count M n cs n') : CodeGood Y.P S cs vo := by
  cases h with
  | none => exact CodeGood.nil
  | some _ hO hZ =>
    have h2 := offR_good (vo := vo) hO (P := Y.P) (S := S) trivial
    exact h2.1.append (zeroL_good h2.2 hZ)

theorem stepListRefs_cons_store {path : Array SubobjectStep} {e : Ast.Expr} {st : List InitStep} :
    C.stepListRefs (.store path e :: st) = C.exprRefs e ++ C.stepListRefs st := rfl

theorem stepListRefs_append : ∀ l₁ l₂ : List InitStep, C.stepListRefs (l₁ ++ l₂) = C.stepListRefs l₁ ++ C.stepListRefs l₂
  | [], _ => rfl
  | .store _ e :: l, l₂ => by
    show C.exprRefs e ++ C.stepListRefs (l ++ l₂) = (C.exprRefs e ++ C.stepListRefs l) ++ _
    rw [stepListRefs_append l l₂, List.append_assoc]
  | .zero _ :: l, l₂ => stepListRefs_append l l₂
  | .string _ _ _ :: l, l₂ => stepListRefs_append l l₂

theorem lowI_good {vo : Bool} (hT : E.T = Target.x86_64_linux) (hY : Y.P.view = E.P) {fl : Bool} {X : SCtx} (hX : X.E = E)
    {s ty i n st n'} (h : LowIAt fl X s ty i n st n') (ht : Typed.initStep Y ty i fl false vo = true)
    (hr : ∀ x ∈ (match i with | .store _ e => C.exprRefs e | _ => []), x ∈ S) :
    st.Every (IGood Y.P S vo) (CGood Y.P S) (RGood Y.P S) := by
  subst hX
  cases h with
  | store hsub hs hal hR hO =>
    have hse : Typed.expr Y ‹Ast.Expr› fl false vo = true := initStep_store_expr ht
    have h1 := lowR_good hT hY hR hse hr
    have h2 := offR_good (vo := vo) hO (P := Y.P) (S := S) trivial
    -- The initialising store, `init` or (into a volatile subobject) `vstore`.
    refine CodeGood.seq ((h1.1.append h2.1).append (CodeGood.one ?_))
    unfold initInstr; split <;> exact ⟨⟨h2.2, h1.2.get⟩, trivial⟩
  | zero hsub hz hO hZ =>
    have h2 := offR_good (vo := vo) hO (P := Y.P) (S := S) trivial
    exact CodeGood.seq (h2.1.append (zeroL_good h2.2 hZ))
  | string _ _ hst hf => exact CodeGood.seq ((strSt_good hst).append (strFill_good hf))

theorem lowIs_good {vo : Bool} (hT : E.T = Target.x86_64_linux) (hY : Y.P.view = E.P) {fl : Bool} {X : SCtx} (hX : X.E = E)
    {s ty} : ∀ {is n sts n'}, LowIsAt fl X s ty is n sts n' → (∀ i ∈ is, Typed.initStep Y ty i fl false vo = true) →
      (∀ x ∈ C.stepListRefs is, x ∈ S) → CodeGood Y.P S sts vo := by
  intro is n sts n' h
  induction h with
  | nil => intros; exact CodeGood.nil
  | @cons i is n st n₁ sts n₂ hI _ ih =>
    intro ht hr
    refine CodeGood.cons (lowI_good hT hY hX hI (ht i (by simp)) ?_) (ih (fun j hj => ht j (by simp [hj])) ?_)
    · intro x hx
      cases i with
      | store path e => exact hr x (by rw [stepListRefs_cons_store]; exact List.mem_append_left _ hx)
      | _ => cases hx
    · intro x hx
      cases i with
      | store path e => exact hr x (by rw [stepListRefs_cons_store]; exact List.mem_append_right _ hx)
      | _ => exact hr x (by simpa [C.stepListRefs] using hx)
  | @zrun path zs is _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hO hZ _ ih =>
    intro ht hr
    have h2 := offR_good (vo := vo) hO (P := Y.P) (S := S) trivial
    refine CodeGood.cons (CodeGood.seq (h2.1.append (zeroL_good h2.2 hZ))) (ih (fun j hj => ht j (by simp [hj])) ?_)
    intro x hx
    apply hr x
    show x ∈ C.stepListRefs (zs ++ is)
    rw [stepListRefs_append]; exact List.mem_append_right _ hx

theorem condS_good {vo : Bool} (hT : E.T = Target.x86_64_linux) (hY : Y.P.view = E.P) {fl : Bool} {X : SCtx} (hX : X.E = E)
    {c n sc cv n'} (h : CondSAt fl X c n sc cv n') (ht : Typed.expr Y c fl false vo = true) (hr : ∀ x ∈ C.exprRefs c, x ∈ S) :
    sc.Every (IGood Y.P S vo) (CGood Y.P S) (RGood Y.P S) ∧ ESyms (SymGood Y.P S) cv.2.2 := by
  subst hX
  cases h with
  | mk hR hC =>
    have h1 := lowR_good hT hY hR ht hr
    have h2 := condR_good (vo := vo) hC h1.2.get
    exact ⟨CodeGood.seq (h1.1.append h2.1), h2.2⟩

theorem testS_good {vo : Bool} (hT : E.T = Target.x86_64_linux) (hY : Y.P.view = E.P) {fl : Bool} {X : SCtx} (hX : X.E = E)
    {c n t n'} (h : TestSAt fl X c n t n') (ht : Typed.expr Y c fl false vo = true) (hr : ∀ x ∈ C.exprRefs c, x ∈ S) :
    t.Every (IGood Y.P S vo) (CGood Y.P S) (RGood Y.P S) := by
  cases h with
  | mk hc =>
    have := condS_good hT hY hX hc ht hr
    exact ⟨this.1, this.2, trivial, trivial⟩

theorem stmtArrRefs_toList (a : Array Ast.Stmt) : C.stmtArrRefs a = C.stmtListRefs a.toList := by
  cases a; rfl

/-- **The lowered code of a `Typed` statement** names only good symbols
and makes only good calls, at either flag `fl`. -/
theorem lowS_good {vo : Bool} (hT : E.T = Target.x86_64_linux) (hY : Y.P.view = E.P)
    {fl : Bool} {X : SCtx} {st n st' n'} (h : LowSAt fl X st n st' n') :
    X.E = E → X.vars = Y.vars → Typed.stmt Y ret st fl false vo = true → (∀ x ∈ C.stmtRefs st, x ∈ S) →
      st'.Every (IGood Y.P S vo) (CGood Y.P S) (RGood Y.P S) := by
  apply LowSAt.rec
    (motive_1 := fun X st _ st' _ _ => X.E = E → X.vars = Y.vars → Typed.stmt Y ret st fl false vo = true →
      (∀ x ∈ C.stmtRefs st, x ∈ S) → st'.Every (IGood Y.P S vo) (CGood Y.P S) (RGood Y.P S))
    (motive_2 := fun X step _ st _ _ => X.E = E → (∀ e, step = some e → Typed.expr Y e fl false vo = true) →
      (∀ x ∈ C.optRefs step, x ∈ S) → st.Every (IGood Y.P S vo) (CGood Y.P S) (RGood Y.P S))
    (motive_3 := fun X ss _ sts _ _ => X.E = E → X.vars = Y.vars → Typed.stmtList Y ret ss fl false vo = true →
      (∀ x ∈ C.stmtListRefs ss, x ∈ S) → CodeGood Y.P S sts vo) (t := h)
  case callMem =>
    intro X e fn args fty n code p n₁ hms _ _ _ ht _
    rw [typed_stmt_memStmt? ht] at hms; cases hms
  case assignMem =>
    intro X e lv k fn args fty n cl a n₁ code p n₂ sz hms _ _ _ _ _ _ _ ht _
    rw [typed_stmt_memStmt? ht] at hms; cases hms
  case expr =>
    intro X e n code r n₁ _ hR hE _ ht hr
    subst hE
    rw [Typed.stmt] at ht
    split at ht
    · next hv => rw [lowR_view_none hR] at hv; cases hv
    · simp only [Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false] at ht
      exact CodeGood.seq (lowR_good hT hY hR ht hr).1
  case stmtExpr =>
    intro X e body n sts n₁ hv _ _ ih hE hvv ht hr
    rw [Typed.stmt] at ht
    split at ht
    · next body' hv' =>
      rw [hv] at hv'; cases hv'
      simp only [Bool.and_eq_true, stmts_toList] at ht
      exact CodeGood.seq (ih hE hvv ht.2 (by
        intro x hx; apply hr; rw [C.stmtRefs, view_refs hv, stmtArrRefs_toList]; exact hx))
    · next hn => rw [hv] at hn; cases hn
  case init =>
    intro X x steps n s lv sts n₁ hs hlv hI hE hv ht hr
    simp only [Typed.stmt] at ht
    have hty : Y.varTy x = some lv.type := by
      simp only [Typed.Ctx.varTy, ← hv, hlv, Option.map_some]
    rw [hty] at ht
    simp only [List.all_eq_true] at ht
    have hr' : ∀ x ∈ C.stepListRefs (C.initPre lv.type steps), x ∈ S := by
      intro x hx; apply hr; obtain ⟨l⟩ := steps
      unfold C.initPre at hx
      have : x ∈ C.stepListRefs l := by split at hx <;> simpa [C.stepListRefs] using hx
      exact this
    exact CodeGood.seq (lowIs_good hT hY hE hI ht hr')
  case block =>
    intro X xs body n ss sts n₁ hm hL ih hE hv ht hr
    simp only [Typed.stmt, Bool.and_eq_true, stmts_toList] at ht
    exact CodeGood.seq (ih hE hv ht.2 (by intro x hx; apply hr; simp only [C.stmtRefs, stmtArrRefs_toList]; exact hx))
  case ite =>
    intro X c t e n sc cv n₁ st n₂ se n₃ hC hT' hE' iht ihe hE hv ht hr
    have hh := stmt_ite ht
    simp only [C.stmtRefs, List.mem_append] at hr
    have h1 := condS_good hT hY hE hC hh.1 (fun x hx => hr x (.inl (.inl hx)))
    exact ⟨h1.1, h1.2, iht hE hv hh.2.1 (fun x hx => hr x (.inl (.inr hx))),
      ihe hE hv hh.2.2 (fun x hx => hr x (.inr hx))⟩
  case «while» =>
    intro X c body n test n₁ b n₂ hTe hB ih hE hv ht hr
    have hh := stmt_while ht
    simp only [C.stmtRefs, List.mem_append] at hr
    exact ⟨testS_good hT hY hE hTe hh.1 (fun x hx => hr x (.inl hx)),
      ih hE hv hh.2.2 (fun x hx => hr x (.inr hx))⟩
  case doWhile =>
    intro X body c n b n₁ test n₂ hB hTe ih hE hv ht hr
    have hh := stmt_doWhile ht
    simp only [C.stmtRefs, List.mem_append] at hr
    exact ⟨ih hE hv hh.2.2 (fun x hx => hr x (.inl hx)), testS_good hT hY hE hTe hh.1 (fun x hx => hr x (.inr hx))⟩
  case forTest =>
    intro X c step body n test n₁ b n₂ st n₃ _ hTe hB hSt ihb ihs hE hv ht hr
    obtain ⟨h1, h2, h3⟩ := stmt_for ht
    simp only [C.stmtRefs, C.optRefs, List.mem_append] at hr
    exact ⟨testS_good hT hY hE hTe (h1 _ rfl).1 (fun x hx => hr x (.inl (.inl hx))),
      ihb hE hv h3 (fun x hx => hr x (.inr hx)), ihs hE h2 (fun x hx => hr x (.inl (.inr hx)))⟩
  case forNone =>
    intro X step body n b n₂ st n₃ _ hB hSt ihb ihs hE hv ht hr
    obtain ⟨-, h2, h3⟩ := stmt_for ht
    simp only [C.stmtRefs, C.optRefs, List.mem_append] at hr
    exact ⟨trivial, ihb hE hv h3 (fun x hx => hr x (.inr hx)), ihs hE h2 (fun x hx => hr x (.inl (.inr hx)))⟩
  case brk => intros; trivial
  case cont => intros; trivial
  case retSome =>
    intro X e n code r n₁ hne hR hE _ ht hr
    subst hE
    have := lowR_good hT hY hR (stmt_ret ht hne) hr
    exact ⟨CodeGood.seq this.1, this.2⟩
  case retMem =>
    -- `return x;` in memory: the slot of `x`, and `resTemp`, name no symbol.
    intro X v xt xc xl fc fe rp ty c l k n code a n₁ m _ _ _ hl _ _ _ _
    cases hl
    simp [Lc.Stmt.Every, seqList, IGood, ISyms, CallGood, ESyms, RGood]
  case retNone => intros; exact RGood.none
  case null => intros; trivial
  case switch =>
    intro X e body n sc v n₁ b n₂ hV hB ih hE hv ht hr
    simp only [Typed.stmt, Bool.and_eq_true] at ht
    simp only [C.stmtRefs, List.mem_append] at hr
    cases hV with
    | mk hR =>
      subst hE
      have h1 := lowR_good hT hY hR ht.1.1.1 (fun x hx => hr x (.inl hx))
      have hx : ESyms (SymGood Y.P S) _ := h1.2 _ rfl
      exact ⟨CodeGood.seq h1.1, ⟨⟨hx, hx⟩, fun lo hi => ⟨⟨hx, trivial⟩, hx, trivial⟩⟩,
        ih rfl hv ht.1.2 (fun x hx => hr x (.inr hx))⟩
  case case =>
    intro X lo hi t n b n₁ l hB ih hE hv ht hr
    rw [Typed.stmt] at ht
    exact ih hE hv ht hr
  case dflt =>
    intro X t n b n₁ l hB ih hE hv ht hr
    rw [Typed.stmt] at ht
    exact ih hE hv ht hr
  case label =>
    intro X lb t n b n₁ l _ hB ih hE hv ht hr
    rw [Typed.stmt] at ht
    exact ih hE hv ht hr
  case goto =>
    intros; trivial
  case vlaBound | vmDecl | vmStatic =>
    -- At `vla := false` only until VLA PRs 6a/7b, with `lowR_good` (`CallGood`'s `funTypeOk`).
    intros; exact (typed_not_vlaStmt ‹Typed.stmt Y _ _ _ false vo = true› (by simp [VlaStmt])).elim
  case some =>
    intro X e n code r n₁ hR hE ht hr
    subst hE
    exact CodeGood.seq (lowR_good hT hY hR (ht _ rfl) (by simpa [C.optRefs] using hr)).1
  case none => intros; trivial
  case nil => intros; exact CodeGood.nil
  case cons =>
    intro X s ss n st n₁ sts n₂ hS hL ihs ihl hE hv ht hr
    simp only [Typed.stmtList, Bool.and_eq_true] at ht
    simp only [C.stmtListRefs, List.mem_append] at hr
    exact CodeGood.cons (ihs hE hv ht.1 (fun x hx => hr x (.inl hx))) (ihl hE hv ht.2 (fun x hx => hr x (.inr hx)))

end

end VerifiedCC.Proof.Lower
