/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsCharMember

/-!
# Member accesses through a converted pointer (`C.MemberRepr`, #599 C1)

A member access whose structure or union is reached through a converted
pointer is flagged by the syntax (`lvRepr`, `memberBaseCast`). The access
rules record `MemberRepr m b off e` instead, which clears the flag of a
member path (`memberPath`) where the block's declared type is the path's
first composite, the block has its size, the path has at most one
element step, and it leads to a scalar
of the access's type at the offset (`pathAt`), or where the block has no
declared type (docs/C-SEMANTICS.md, *Byte accesses through a member*, `c17-171`).
These tests check the flag against particular block layouts:

* the expat shape, `((const struct ne *)enc)->type[i]` for a declared
  `struct ne { int minBytes; unsigned char type[256]; }`: cleared at
  elements 7 and 255 (`expat_member_repr`, `expat_last_element`), kept at
  a byte of `minBytes` (`expat_mismatch`);
* the union back-cast, `((union u *)&g.i)->c` for a declared `union u g`:
  cleared (`backcast_member_repr`), so a byte read with a pending store to
  `g.i` in its designator does not clash (`backcast_pending_wide_ok`, a
  `WriteClash` fixture), and so do its assignment, compound assignment
  and increment (`backcast_assign_pending_wide_ok`,
  `backcast_compound_pending_wide_ok`, `backcast_incdec_pending_wide_ok`,
  `backcast_fcompound_pending_wide_ok`),
  and the volatile load, store, compound assignment and increment, in
  storage with no declared type (`vback_load_pending_wide_ok`,
  `vback_store_pending_wide_ok`, `vback_compound_pending_wide_ok`,
  `vback_incdec_pending_wide_ok`);
* kept where the aggregate is absent, `((struct pt *)&g.i)->c` in the
  same `union u` (`absent_aggregate_repr`), for one past a scalar member,
  `*(&g.c + 1)` (`scalar_one_past_repr`), and for an element past its
  member array, `((union v *)&h.i)->s.a[1]`, whose bytes are `h.s.b`'s
  (`element_past_array_repr`; `h.s.a[0]` and `h.s.b` are cleared,
  `element_in_array_member_repr`, `next_member_repr`), and for an index
  after an index, `*(((union v *)&h.i)->s.a + 2 - 2)` (`nested_index_repr`);
* kept where the path's first composite is a member of the declared
  object, whose instance the offset does not determine: in a declared
  `struct pair { union w x, y; } p`, `((union w *)&p.y.i)->a[-4]` at
  `p.x.a[0]`'s byte (`other_instance_repr`) and `((union w *)&p.x.i +
  1)->c` at `p.y.c`'s (`one_past_root_repr`); where a path restarts after
  a rejected step, `(((union z *)&k.i)->arr + 2 - 2)->b`
  (`restart_after_index_repr`); where the path's composite is another
  union of the same layout, `((union q *)&g2.i)->d` (`other_union_repr`);
  and where the block is larger than its declared type
  (`oversized_block_repr`);
* kept for a path with two element steps (`a[0][2]` at `a[1][0]`'s byte,
  `two_index_repr`; also the in-bounds `a[1][0]`, an interim limit), and
  where the pointer a path starts from is not tied to an object by the
  syntax (`ptrRoot`): `((union u *)(&g.c + 2 - 2))->c` (`arith_root_repr`),
  `((union w *)&((struct fake *)&g2.i)->first)->c` (`fake_root_repr`);
* cleared for the direct decay `*((union v *)&h.i)->s.a` and for
  `*&((union u *)&g.i)->c` (`decay_member_repr`, `deref_addr_repr`);
* a raw dereference keeps `lvRepr`'s flag (`raw_deref_repr`);
* kept where the address or decay of a member is taken over a base that
  is no root, formed without a load: `((union U5 *)&(&g5.s + 2 - 2)->b)->c`,
  `((union U5 *)&f()->b)->c` and their array-decay forms
  (`arith_addr_root_repr`, `call_addr_root_repr`, `arith_decay_root_repr`,
  `call_decay_root_repr`); `((union U5 *)&g5.s.b)->c` is cleared
  (`direct_addr_root_repr`), as are the decay of a real member array, an
  identity cast in the chain and a compound literal's member
  (`direct_decay_root_repr`, `cast_chain_root_repr`, `lit_addr_root_repr`);
  kept for the decay of a flagged member (`fake_decay_root_repr`) and
  through a zero-length array (`zero_len_addr_root_repr`,
  `zero_len_decay_root_repr`); and, a completeness limit, over a member of
  an array element, `((union z *)k.arr[0].a)->i` (`elem_member_root_repr`);
* at the leaf, an offset inside a multibyte member and an access type
  other than the member's keep the flag (`leaf_interior_repr`,
  `leaf_type_repr`);
* admitted, `c17-171` case (c): a root from a pointer read from an
  object, however formed, is cleared: `((union u *)&p->b)->c`,
  `((union u *)p->b)->c` for a `p` converted from `&g.i`, and
  `((union u *)p)->c` for `p = &((struct F *)&g.i)->b`
  (`loaded_addr_root_repr`, `loaded_decay_root_repr`,
  `stored_fake_root_repr`), while the inline `fake_root_repr` stays flagged;
* in `malloc`ed storage, with no declared type, and in storage whose
  declared type is not available, the flag is cleared
  (`untyped_member_repr`, `unknown_member_repr`).
-/

namespace VerifiedCC.C.SemTestsMemberRepr

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (T intTy blk0 mem1)
open VerifiedCC.C.SemTestsStructs (X ex unionObj union_pun_low_byte charTy uTy)

def ucharTy : QualType := .mk (.int .uchar) {} none
def pTy (t : QualType) : QualType := .mk (.pointer t) {} none
def rv (n : ExprNode) (t : QualType) : Ast.Expr := .mk n t .rvalue default

/-! ### The expat shape -/

def neArrTy : QualType := .mk (.array ucharTy (.fixed 256)) {} none

def neComp : Composite :=
  { tag := some "ne", isUnion := false,
    members := #[{ name := some "minBytes", type := intTy, offset := 0, align := 4 },
      { name := some "type", type := neArrTy, offset := 4, align := 1 }],
    size := 260, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def neTy : QualType := .mk (.composite 0) {} none

/-- A declared `struct ne` object. -/
def neMem : Mem :=
  mem1 (blk0 (.declared { target := T, unit := 0, comps := #[neComp], enums := #[], type := neTy })
    260 4 (.object true) .unit none false)

/-- `((const struct ne *)enc)->type[i]`, `enc` a `const void *` read from
its parameter (`conv .lvalue`), the aggregate and the element `const`
(C17 6.5.2.3p4, 6.7.3p9; the array type itself unqualified) and `i` read
through an lvalue conversion, as the frontend gives them. -/
def cucharTy : QualType := .mk (.int .uchar) { const := true } none
def cneTy : QualType := .mk (.composite 0) { const := true } none
def cneArrTy : QualType := .mk (.array cucharTy (.fixed 256)) {} none
def expatE : Ast.Expr :=
  let cvoidP := pTy (.mk .void { const := true } none)
  let enc := rv (.conv .lvalue (ex (.var (.local "enc")) cvoidP) false false []) cvoidP
  let cast := rv (.conv .pointerToPointer enc true false []) (pTy cneTy)
  let mem := ex (.member (ex (.deref cast false) cneTy) 0 1) cneArrTy
  let decay := rv (.conv .arrayDecay mem false false []) (pTy cucharTy)
  ex (.deref (rv (.ptrAdd decay (rv (.conv .lvalue (ex (.var (.local "i")) intTy) false false []) intTy) 1 false) (pTy cucharTy)) true) cucharTy

/-- The syntax flags it: the structure is reached through a conversion. -/
theorem expat_lvRepr : lvRepr expatE = true := by decide +kernel

/-- Element 7 of `type`, at offset 11, is there: no representation access. -/
theorem expat_member_repr : MemberRepr neMem 0 11 expatE = false := by decide +kernel

/-- Offset 1 is a byte of `minBytes`, no element of `type`: still flagged. -/
theorem expat_mismatch : MemberRepr neMem 0 1 expatE = true := by decide +kernel

/-! ### The union back-cast -/

def gI : Ast.Expr := ex (.member (ex (.var (.global "g")) uTy) 3 0) intTy

/-- `((union u *)&g.i)->c`. -/
def backcastC : Ast.Expr :=
  let cast := rv (.conv .pointerToPointer (rv (.addrOf gI) (pTy intTy)) true false []) (pTy uTy)
  ex (.member (ex (.deref cast false) uTy) 3 1) charTy

theorem backcast_lvRepr : lvRepr backcastC = true := by decide +kernel

/-- `union u`'s member `c` is at offset 0 of the declared `g`. -/
theorem backcast_member_repr : MemberRepr unionObj 0 0 backcastC = false := by decide +kernel

/-- A `WriteClash` fixture: with a store to `g.i` pending in its
designator's footprint, the byte read of `((union u *)&g.i)->c` does not
clash with it and steps. -/
theorem backcast_pending_wide_ok :
    Red X (.op (.conv .lvalue backcastC false false []) charTy [.loc (.blk 0 0 .whole) [⟨true, 0, 0, 4, false, false, false, .plain⟩]])
      unionObj (.val (.int 4) [⟨true, 0, 0, 4, false, false, false, .plain⟩, ⟨false, 0, 0, 1, false, false, false, .opaque .plain⟩]) unionObj := by
  have h := Red.load (X := X) (e := backcastC) (cst := false) (fe := false) (rp := []) (ty := charTy)
    (fp := [⟨true, 0, 0, 4, false, false, false, .plain⟩]) rfl rfl (.ofLoad union_pun_low_byte (by simp)) ?_
  · have hk : touchKindAt unionObj 0 0 (.int (X.L.target.intLayout IntKind.char).size
        (X.L.target.isSigned IntKind.char)) backcastC = .opaque .plain := by decide
    rw [backcast_member_repr, hk] at h; exact h
  · rw [backcast_member_repr]; unfold WriteClash Touch.Same; decide

/-! The other scalar rules record the cleared flag too. Each steps with a
store to `g.i` pending in the footprint, which a flagged byte access
would clash with (`SemTestsCharMember`'s `derefQ` fixtures). -/

/-- The pending four-byte store to `g.i`. -/
def wI : Touch := ⟨true, 0, 0, 4, false, false, false, .plain⟩
/-- The flag the rules record for the byte; `backcast_member_repr`. -/
abbrev rC : Bool := MemberRepr unionObj 0 0 backcastC
/-- The kind the rules record for the byte: the lvalue is not rooted
(a conversion), and `g`'s byte is shared, so the access is opaque
(`touchKindAt`, docs/C-SEMANTICS.md `c17-1519-1`). -/
abbrev kC : TouchKind := touchKindAt unionObj 0 0 (.int 1 true) backcastC

theorem backcast_kind : kC = .opaque .plain := by decide

/-- `((union u *)&g.i)->c = 5` (`Red.assign`). -/
theorem backcast_assign_pending_wide_ok : ∃ m', Red X (.op (.assign backcastC (rv (.intConst 5) charTy)) charTy
    [.loc (.blk 0 0 .whole) [], .val (.int 5) [wI]]) unionObj
    (.val (.int 5) [wI, ⟨true, 0, 0, 1, false, false, rC, kC⟩]) m' :=
  ⟨_, .assign (c := .int 1 true) (al := 1) rfl rfl (SemTestsCharMember.noConflict_nil_left _)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl)
    (by rw [backcast_member_repr]; unfold WriteClash Touch.Same; decide)⟩

/-- `((union u *)&g.i)->c += (g.i = 2, 1)` (`Red.compound`): the
implicit read does not conflict with the store in the right operand. -/
theorem backcast_compound_pending_wide_ok : ∃ m', Red X (.op (.compoundAssign .add (.signed 32) backcastC (rv (.intConst 1) intTy) intTy
    .intPromotion .assign false) charTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [wI]]) unionObj
    (.val (.int 5) [wI, ⟨false, 0, 0, 1, false, false, rC, kC⟩, ⟨true, 0, 0, 1, false, false, rC, kC⟩]) m' :=
  ⟨_, .compound (c := .int 1 true) (al := 1) (s := true) (w := 32) (m₁ := unionObj) (m₂ := unionObj) (m₃ := unionObj)
    rfl rfl ⟨SemTestsCharMember.noConflict_nil_left _, by rw [backcast_member_repr]; unfold Conflict Touch.Same; decide⟩ (.ofLoad union_pun_low_byte (by simp))
    (.int (k₂ := .int) (.inl rfl) rfl rfl) rfl rfl (.int (k₂ := .char) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl)
    (by rw [backcast_member_repr]; unfold WriteClash Touch.Same; decide)⟩

/-- `++((union u *)&g.i)->c` (`Red.incDec`). -/
theorem backcast_incdec_pending_wide_ok : ∃ m', Red X (.op (.incDec true true backcastC (.signed 32) intTy false) charTy
    [.loc (.blk 0 0 .whole) [wI]]) unionObj
    (.val (.int 5) [wI, ⟨false, 0, 0, 1, false, false, rC, kC⟩, ⟨true, 0, 0, 1, false, false, rC, kC⟩]) m' :=
  ⟨_, .incDec (c := .int 1 true) (al := 1) (kl := .char) (kc := .int) (r := 5) rfl rfl rfl rfl rfl
    (.ofLoad union_pun_low_byte (by simp))
    (by decide) (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl)
    (by rw [backcast_member_repr]; unfold WriteClash Touch.Same; decide)⟩

/-- `((union u *)&g.i)->c += (g.i = 2, 1.5)` (`Red.fcompound`): computed
in `double` (4 + 1.5) and truncated back to 5; the implicit read does not
conflict with the store in the right operand, nor the store clash. -/
theorem backcast_fcompound_pending_wide_ok : ∃ m', Red X (.op (.compoundAssign .add .double backcastC
    (SemTestsFltCompound.rvy SemTestsFltCompound.dQT) SemTestsFltCompound.dQT .usualArith .assign false) charTy
    [.loc (.blk 0 0 .whole) [], .val (.f64 SemTestsFltCompound.onePt5d) [wI]]) unionObj
    (.val (.int 5) [wI, ⟨false, 0, 0, 1, false, false, rC, kC⟩, ⟨true, 0, 0, 1, false, false, rC, kC⟩]) m' :=
  ⟨_, .fcompound (c := .int 1 true) (al := 1) (a := .f64 SemTestsCharMember.fourD) (z := .f64 SemTestsCharMember.fiveHalfD) rfl rfl
    ⟨SemTestsCharMember.noConflict_nil_left _, by rw [backcast_member_repr]; unfold Conflict Touch.Same; decide⟩
    (.ofLoad union_pun_low_byte (by simp))
    (.intToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)) rfl (.f64 rfl (by decide +kernel))
    (.fltToInt (.inl rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel))
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl)
    (by rw [backcast_member_repr]; unfold WriteClash Touch.Same; decide)⟩

/-! The volatile rules (`VolStep.load`, `VolStep.store`, `VolRMW.compound`,
`VolRMW.incDec`) record it too, here in volatile storage with no declared
type (`SemTestsVolatile.mem` at `.untyped`), at offset 4, with a store to
four bytes there pending. The lvalue is `volatile`; each operation's
result is an unqualified `char` (C17 6.3.2.1p2, 6.5.16p3). -/

/-- `((union u *)&g.i)->c` at a volatile `char`. -/
def vbackC : Ast.Expr :=
  let cast := rv (.conv .pointerToPointer (rv (.addrOf gI) (pTy intTy)) true false []) (pTy uTy)
  ex (.member (ex (.deref cast false) uTy) 3 1) SemTestsCharMember.vcharTy

def vMemU : Mem := SemTestsVolatile.mem 8 SemTestsVolatile.seven .untyped
def wI4 : Touch := ⟨true, 0, 4, 4, false, false, false, .plain⟩
abbrev rV : Bool := MemberRepr vMemU 0 4 vbackC

theorem vback_lvRepr : lvRepr vbackC = true := by decide +kernel
theorem vback_repr : MemberRepr vMemU 0 4 vbackC = false := by decide +kernel

theorem vback_load_pending_wide_ok {a : Act} : ∃ ev m', VolStep SemTestsVolatile.L a (.op (.conv .lvalue vbackC false false []) charTy
    [.loc (.blk 0 4 .whole) [wI4]]) vMemU ev (.val (.int 7) [wI4, ⟨false, 0, 4, 1, false, false, rV, .plain⟩]) m' :=
  ⟨_, _, .load (c := .int 1 true) (al := 1) (b := 0) (off := 4) (base := 16) rfl rfl
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
      (.int (ints := [7]) (SemTestsVolatile.exposeInts _ [7]) rfl)) (by simp))
    (by rw [vback_repr]; unfold WriteClash Touch.Same; decide) (SemTestsVolatile.reveal16 (off := 4)) (.int rfl)⟩

theorem vback_store_pending_wide_ok {a : Act} : ∃ ev m', VolStep SemTestsVolatile.L a
    (.op (.assign vbackC (rv (.intConst 5) charTy)) charTy
      [.loc (.blk 0 4 .whole) [wI4], .val (.int 5) []]) vMemU ev
    (.val (.int 5) [wI4, ⟨true, 0, 4, 1, false, false, rV, .plain⟩]) m' :=
  ⟨_, _, .store (c := .int 1 true) (al := 1) (b := 0) (off := 4) (base := 16) rfl rfl
    (by intro i j f g hij hf hg hc
        match i, j with
        | 0, 1 | 1, 0 =>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hf hg
          subst hf hg; obtain ⟨x, hx, y, hy, -⟩ := hc; simp at hx hy
        | 0, 0 | 1, 1 => exact absurd rfl hij
        | _ + 2, _ | _, _ + 2 => simp at hf hg)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl)
    (by rw [vback_repr]; unfold WriteClash Touch.Same; decide) (.known rfl rfl rfl) (.int rfl)⟩

theorem vback_compound_pending_wide_ok : ∃ evs m', VolRMW SemTestsVolatile.L.target #[] (SemTestsVolatile.L.prog 0)
    (.op (.compoundAssign .add (.signed 32) vbackC (rv (.intConst 1) intTy) intTy .intPromotion .assign false) charTy
      [.loc (.blk 0 4 .whole) [], .val (.int 1) [wI4]]) vMemU evs
    (.val (.int 8) [wI4, ⟨false, 0, 4, 1, false, false, rV, .plain⟩, ⟨true, 0, 4, 1, false, false, rV, .plain⟩]) m' :=
  ⟨_, _, .compound (c := .int 1 true) (al := 1) (b := 0) (off := 4) (base := 16) (s := true) (w := 32) rfl rfl
    ⟨SemTestsCharMember.noConflict_nil_left _, by rw [vback_repr]; unfold Conflict Touch.Same; decide⟩
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
      (.int (ints := [7]) (SemTestsVolatile.exposeInts _ [7]) rfl)) (by simp))
    (SemTestsVolatile.reveal16 (off := 4)) (.int rfl)
    (.int (k₂ := .int) (.inl rfl) rfl rfl) rfl rfl (.int (k₂ := .char) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl)
    (by rw [vback_repr]; unfold WriteClash Touch.Same; decide) (.int rfl)⟩

theorem vback_incdec_pending_wide_ok : ∃ evs m', VolRMW SemTestsVolatile.L.target #[] (SemTestsVolatile.L.prog 0)
    (.op (.incDec false true vbackC (.signed 32) intTy false) charTy [.loc (.blk 0 4 .whole) [wI4]]) vMemU evs
    (.val (.int 7) [wI4, ⟨false, 0, 4, 1, false, false, rV, .plain⟩, ⟨true, 0, 4, 1, false, false, rV, .plain⟩]) m' :=
  ⟨_, _, .incDec (c := .int 1 true) (al := 1) (b := 0) (off := 4) (base := 16) (kl := .char) (kc := .int) (r := 8)
    rfl rfl rfl rfl rfl
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
      (.int (ints := [7]) (SemTestsVolatile.exposeInts _ [7]) rfl)) (by simp))
    (SemTestsVolatile.reveal16 (off := 4)) (.int rfl) (by decide)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl)
    (by rw [vback_repr]; unfold WriteClash Touch.Same; decide) (.int rfl)⟩

/-- The recorded flag is the cleared one. -/
theorem rC_false : rC = false := backcast_member_repr

/-- `*q`, a raw dereference, keeps its flag in the same block. -/
theorem raw_deref_repr : MemberRepr unionObj 0 0 SemTestsCharMember.derefQ = true := by decide +kernel

/-! ### Storage with no declared type -/

/-- A `malloc`ed block of 4 bytes. -/
def heapMem : Mem := mem1 (blk0 .untyped 4 16 (.object true) .unit none false)

theorem untyped_member_repr : MemberRepr heapMem 0 0 backcastC = false := by decide +kernel

/-- Element 255 of `type`, its last, at offset 259: cleared. -/
theorem expat_last_element : MemberRepr neMem 0 259 expatE = false := by decide +kernel

/-! ### Paths the declared layout does not hold -/

/-- `((struct pt *)&g.i)->c`: `struct pt`'s `char c` is at offset 0, as
`union u`'s `c` is, but no `struct pt` is in `g` (C17 6.5.2.3p4): kept. -/
def absentC : Ast.Expr :=
  let ptTy' : QualType := .mk (.composite 0) {} none
  let cast := rv (.conv .pointerToPointer (rv (.addrOf gI) (pTy intTy)) true false []) (pTy ptTy')
  ex (.member (ex (.deref cast false) ptTy') 0 0) charTy

theorem absent_aggregate_lvRepr : lvRepr absentC = true := by decide +kernel
theorem absent_aggregate_repr : MemberRepr unionObj 0 0 absentC = true := by decide +kernel

/-- `*(&g.c + 1)`: one past the scalar `g.c` (C17 6.5.6p8) is no element
of a member array: kept, though `union u` has no byte there either way. -/
def onePastC : Ast.Expr :=
  ex (.deref (rv (.ptrAdd (rv (.addrOf SemTestsCharMember.gMemberC) (pTy charTy))
    (rv (.intConst 1) intTy) 1 false) (pTy charTy)) false) charTy

theorem scalar_one_past_lvRepr : lvRepr onePastC = true := by decide +kernel
theorem scalar_one_past_path : memberPath onePastC = none := by decide +kernel
theorem scalar_one_past_repr : MemberRepr unionObj 0 1 onePastC = true := by decide +kernel

/-- `union v { int i; struct s { unsigned char a[1], b; } s; }`. -/
def ucArr1 : QualType := .mk (.array ucharTy (.fixed 1)) {} none
def sComp : Composite :=
  { tag := some "s", isUnion := false,
    members := #[{ name := some "a", type := ucArr1, offset := 0, align := 1 },
      { name := some "b", type := ucharTy, offset := 1, align := 1 }],
    size := 2, align := 1, complete := true, hasFlexibleArray := false, packed := false }
def sTy : QualType := .mk (.composite 0) {} none
def vComp : Composite :=
  { tag := some "v", isUnion := true,
    members := #[{ name := some "i", type := intTy, offset := 0, align := 4 },
      { name := some "s", type := sTy, offset := 0, align := 1 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def vTy : QualType := .mk (.composite 1) {} none

/-- A declared `union v h`. -/
def vMem : Mem :=
  mem1 (blk0 (.declared { target := T, unit := 0, comps := #[sComp, vComp], enums := #[], type := vTy })
    4 4 (.object true) .unit none false)

/-- `((union v *)&h.i)->s`. -/
def hS : Ast.Expr :=
  let hI := ex (.member (ex (.var (.global "h")) vTy) 1 0) intTy
  let cast := rv (.conv .pointerToPointer (rv (.addrOf hI) (pTy intTy)) true false []) (pTy vTy)
  ex (.member (ex (.deref cast false) vTy) 1 1) sTy

/-- `((union v *)&h.i)->s.a[k]`. -/
def hSA (k : Int) : Ast.Expr :=
  let mem := ex (.member hS 0 0) ucArr1
  let decay := rv (.conv .arrayDecay mem false false []) (pTy ucharTy)
  ex (.deref (rv (.ptrAdd decay (rv (.intConst k) intTy) 1 false) (pTy ucharTy)) true) ucharTy

/-- `((union v *)&h.i)->s.b`. -/
def hSB : Ast.Expr := ex (.member hS 0 1) ucharTy

theorem element_past_array_lvRepr : lvRepr (hSA 1) = true := by decide +kernel
/-- `a[1]` is past `a` (C17 6.5.2.1p2, 6.5.6p8), at `h.s.b`'s byte: kept. -/
theorem element_past_array_repr : MemberRepr vMem 0 1 (hSA 1) = true := by decide +kernel
/-- `a[0]`, at offset 0: cleared. -/
theorem element_in_array_member_repr : MemberRepr vMem 0 0 (hSA 0) = false := by decide +kernel
/-- `s.b`, at offset 1: cleared. -/
theorem next_member_repr : MemberRepr vMem 0 1 hSB = false := by decide +kernel

/-- `*(((union v *)&h.i)->s.a + 2 - 2)`: `a + 2` is beyond one past `a`
(C17 6.5.6p8), though the result is back at `a[0]`; an index after an
index is no step of a member path: kept. -/
def hSA22 : Ast.Expr :=
  let mem := ex (.member hS 0 0) ucArr1
  let decay := rv (.conv .arrayDecay mem false false []) (pTy ucharTy)
  let up := rv (.ptrAdd decay (rv (.intConst 2) intTy) 1 false) (pTy ucharTy)
  ex (.deref (rv (.ptrAdd up (rv (.intConst 2) intTy) 1 true) (pTy ucharTy)) false) ucharTy

theorem nested_index_lvRepr : lvRepr hSA22 = true := by decide +kernel
theorem nested_index_repr : MemberRepr vMem 0 0 hSA22 = true := by decide +kernel

/-- Storage whose declared type is not available. -/
def unknownMem : Mem := mem1 (blk0 .unknown 4 16 (.object true) .unit none false)

theorem unknown_member_repr : MemberRepr unknownMem 0 0 backcastC = false := by decide +kernel

/-- A block of 8 bytes declared as the 4-byte `union u`: the member access
fits at offsets 0 to 4, so the offset does not determine the instance. -/
def bigMem : Mem := mem1 (blk0 SemTestsStructs.uDecl 8 4 (.object true) .unit none false)

theorem oversized_block_repr : MemberRepr bigMem 0 0 backcastC = true := by decide +kernel

/-! ### A path's composite inside the declared object -/

/-- `union w { int i; char c; unsigned char a[2]; }` and
`struct pair { union w x, y; }`. -/
def ucArr2 : QualType := .mk (.array ucharTy (.fixed 2)) {} none
def wComp : Composite :=
  { tag := some "w", isUnion := true,
    members := #[{ name := some "i", type := intTy, offset := 0, align := 4 },
      { name := some "c", type := charTy, offset := 0, align := 1 },
      { name := some "a", type := ucArr2, offset := 0, align := 1 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def wTy : QualType := .mk (.composite 0) {} none
def pairComp : Composite :=
  { tag := some "pair", isUnion := false,
    members := #[{ name := some "x", type := wTy, offset := 0, align := 4 },
      { name := some "y", type := wTy, offset := 4, align := 4 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def pairTy : QualType := .mk (.composite 1) {} none

/-- A declared `struct pair p`. -/
def pairMem : Mem :=
  mem1 (blk0 (.declared { target := T, unit := 0, comps := #[wComp, pairComp], enums := #[], type := pairTy })
    8 4 (.object true) .unit none false)

/-- `(union w *)&p.<j>.i`. -/
def pCast (j : Nat) : Ast.Expr :=
  let pj := ex (.member (ex (.var (.global "p")) pairTy) 1 j) wTy
  rv (.conv .pointerToPointer (rv (.addrOf (ex (.member pj 0 0) intTy)) (pTy intTy)) true false []) (pTy wTy)

/-- `((union w *)&p.y.i)->a[-4]`: past `p.y.a`'s start (C17 6.5.6p8), at
`p.x.a[0]`'s byte, offset 0. -/
def otherInst : Ast.Expr :=
  let mem := ex (.member (ex (.deref (pCast 1) false) wTy) 0 2) ucArr2
  let decay := rv (.conv .arrayDecay mem false false []) (pTy ucharTy)
  ex (.deref (rv (.ptrAdd decay (rv (.intConst 4) intTy) 1 true) (pTy ucharTy)) true) ucharTy

theorem other_instance_lvRepr : lvRepr otherInst = true := by decide +kernel
theorem other_instance_repr : MemberRepr pairMem 0 0 otherInst = true := by decide +kernel

/-- `((union w *)&p.x.i + 1)->c`: one past `p.x` (C17 6.5.6p8), at
`p.y.c`'s byte, offset 4. -/
def onePastRoot : Ast.Expr :=
  let q := rv (.ptrAdd (pCast 0) (rv (.intConst 1) intTy) 4 false) (pTy wTy)
  ex (.member (ex (.deref q false) wTy) 0 1) charTy

theorem one_past_root_lvRepr : lvRepr onePastRoot = true := by decide +kernel
theorem one_past_root_repr : MemberRepr pairMem 0 4 onePastRoot = true := by decide +kernel

/-- `union z { int i; struct s arr[1]; }`, `struct s` as above. -/
def sArr1 : QualType := .mk (.array sTy (.fixed 1)) {} none
def zComp : Composite :=
  { tag := some "z", isUnion := true,
    members := #[{ name := some "i", type := intTy, offset := 0, align := 4 },
      { name := some "arr", type := sArr1, offset := 0, align := 1 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def zTy : QualType := .mk (.composite 1) {} none

/-- A declared `union z k`. -/
def zMem : Mem :=
  mem1 (blk0 (.declared { target := T, unit := 0, comps := #[sComp, zComp], enums := #[], type := zTy })
    4 4 (.object true) .unit none false)

/-- `(((union z *)&k.i)->arr + 2 - 2)->b`: `arr + 2` is past one past
`arr` (C17 6.5.6p8). The inner path is rejected (an index after an
index), and the rejection propagates through the outer `->b`, which
starts no path anew: kept. -/
def restartB : Ast.Expr :=
  let kI := ex (.member (ex (.var (.global "k")) zTy) 1 0) intTy
  let cast := rv (.conv .pointerToPointer (rv (.addrOf kI) (pTy intTy)) true false []) (pTy zTy)
  let arr := ex (.member (ex (.deref cast false) zTy) 1 1) sArr1
  let decay := rv (.conv .arrayDecay arr false false []) (pTy sTy)
  let up := rv (.ptrAdd decay (rv (.intConst 2) intTy) 2 false) (pTy sTy)
  let down := rv (.ptrAdd up (rv (.intConst 2) intTy) 2 true) (pTy sTy)
  ex (.member (ex (.deref down false) sTy) 0 1) ucharTy

theorem restart_after_index_lvRepr : lvRepr restartB = true := by decide +kernel
theorem restart_after_index_repr : MemberRepr zMem 0 1 restartB = true := by decide +kernel
/-- The rejected inner path propagates through the outer `->b`: no path
at all, so the flag does not depend on `k`'s declared type. -/
theorem restart_after_index_path : memberPath restartB = none := by decide +kernel

/-- `union q { int j; char d; }`, laid out as `union w`'s first two
members, and a declared `union w g2`. -/
def qComp : Composite :=
  { tag := some "q", isUnion := true,
    members := #[{ name := some "j", type := intTy, offset := 0, align := 4 },
      { name := some "d", type := charTy, offset := 0, align := 1 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def qTy : QualType := .mk (.composite 2) {} none
def w2Mem : Mem :=
  mem1 (blk0 (.declared { target := T, unit := 0, comps := #[wComp, pairComp, qComp], enums := #[], type := wTy })
    4 4 (.object true) .unit none false)

/-- `((union q *)&g2.i)->d`: no `union q` is there (C17 6.5.2.3p4),
though `union w`'s member 1 is a `char` at offset 0: kept. -/
def otherUnion : Ast.Expr :=
  let gI2 := ex (.member (ex (.var (.global "g2")) wTy) 0 0) intTy
  let cast := rv (.conv .pointerToPointer (rv (.addrOf gI2) (pTy intTy)) true false []) (pTy qTy)
  ex (.member (ex (.deref cast false) qTy) 2 1) charTy

theorem other_union_lvRepr : lvRepr otherUnion = true := by decide +kernel
theorem other_union_repr : MemberRepr w2Mem 0 0 otherUnion = true := by decide +kernel

/-! ### Round 3: two indices, and roots the syntax does not tie to an object -/

/-- `union m2 { int i; unsigned char a[2][2]; }`, declared as `g3`. -/
def row2 : QualType := .mk (.array ucharTy (.fixed 2)) {} none
def a22 : QualType := .mk (.array row2 (.fixed 2)) {} none
def m2Comp : Composite :=
  { tag := some "m2", isUnion := true,
    members := #[{ name := some "i", type := intTy, offset := 0, align := 4 },
      { name := some "a", type := a22, offset := 0, align := 1 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def m2Ty : QualType := .mk (.composite 0) {} none
def m2Mem : Mem :=
  mem1 (blk0 (.declared { target := T, unit := 0, comps := #[m2Comp], enums := #[], type := m2Ty })
    4 4 (.object true) .unit none false)

/-- `((union m2 *)&g3.i)->a[j][k]`. -/
def a2E (j k : Int) : Ast.Expr :=
  let gI := ex (.member (ex (.var (.global "g3")) m2Ty) 0 0) intTy
  let cast := rv (.conv .pointerToPointer (rv (.addrOf gI) (pTy intTy)) true false []) (pTy m2Ty)
  let arr := ex (.member (ex (.deref cast false) m2Ty) 0 1) a22
  let rowP := rv (.ptrAdd (rv (.conv .arrayDecay arr false false []) (pTy row2)) (rv (.intConst j) intTy) 2 false) (pTy row2)
  let row := ex (.deref rowP true) row2
  let elP := rv (.ptrAdd (rv (.conv .arrayDecay row false false []) (pTy ucharTy)) (rv (.intConst k) intTy) 1 false) (pTy ucharTy)
  ex (.deref elP true) ucharTy

/-- `a[0][2]`, past row `a[0]` (C17 6.5.6p8), at `a[1][0]`'s byte: a path
with two element steps keeps the flag. -/
theorem two_index_repr : MemberRepr m2Mem 0 2 (a2E 0 2) = true := by decide +kernel
/-- So does the in-bounds `a[1][0]`: an interim completeness limit. -/
theorem two_index_in_bounds_repr : MemberRepr m2Mem 0 2 (a2E 1 0) = true := by decide +kernel

/-- `((union u *)(&g.c + 2 - 2))->c`: `&g.c + 2` is past one past `g.c`
(C17 6.5.6p8): pointer arithmetic is no `ptrRoot`. -/
def arithRoot : Ast.Expr :=
  let up := rv (.ptrAdd (rv (.addrOf SemTestsCharMember.gMemberC) (pTy charTy)) (rv (.intConst 2) intTy) 1 false) (pTy charTy)
  let down := rv (.ptrAdd up (rv (.intConst 2) intTy) 1 true) (pTy charTy)
  let cast := rv (.conv .pointerToPointer down true false []) (pTy uTy)
  ex (.member (ex (.deref cast false) uTy) 3 1) charTy

theorem arith_root_lvRepr : lvRepr arithRoot = true := by decide +kernel
theorem arith_root_repr : MemberRepr unionObj 0 0 arithRoot = true := by decide +kernel

/-- `((union w *)&((struct fake *)&g2.i)->first)->c` in the declared
`union w g2`, `struct fake { char first; }` (C17 6.5.2.3p4: no `struct
fake` is there): the address of a flagged lvalue is no `ptrRoot`. -/
def fakeComp : Composite :=
  { tag := some "fake", isUnion := false,
    members := #[{ name := some "first", type := charTy, offset := 0, align := 1 }],
    size := 1, align := 1, complete := true, hasFlexibleArray := false, packed := false }
def fakeTy : QualType := .mk (.composite 3) {} none
def w3Mem : Mem :=
  mem1 (blk0 (.declared { target := T, unit := 0, comps := #[wComp, pairComp, qComp, fakeComp], enums := #[], type := wTy })
    4 4 (.object true) .unit none false)
def fakeRoot : Ast.Expr :=
  let gI2 := ex (.member (ex (.var (.global "g2")) wTy) 0 0) intTy
  let toFake := rv (.conv .pointerToPointer (rv (.addrOf gI2) (pTy intTy)) true false []) (pTy fakeTy)
  let first := ex (.member (ex (.deref toFake false) fakeTy) 3 0) charTy
  let toW := rv (.conv .pointerToPointer (rv (.addrOf first) (pTy charTy)) true false []) (pTy wTy)
  ex (.member (ex (.deref toW false) wTy) 0 1) charTy

theorem fake_root_lvRepr : lvRepr fakeRoot = true := by decide +kernel
theorem fake_root_repr : MemberRepr w3Mem 0 0 fakeRoot = true := by decide +kernel

/-- The direct decay `*((union v *)&h.i)->s.a` (`a[0]`) and `*&((union u
*)&g.i)->c` are cleared, as `h.s.a[0]` and `((union u *)&g.i)->c` are. -/
def hSA0 : Ast.Expr :=
  let mem := ex (.member hS 0 0) ucArr1
  ex (.deref (rv (.conv .arrayDecay mem false false []) (pTy ucharTy)) false) ucharTy
theorem decay_member_repr : MemberRepr vMem 0 0 hSA0 = false := by decide +kernel
def derefAddrC : Ast.Expr := ex (.deref (rv (.addrOf backcastC) (pTy charTy)) false) charTy
theorem deref_addr_lvRepr : lvRepr derefAddrC = true := by decide +kernel
theorem deref_addr_repr : MemberRepr unionObj 0 0 derefAddrC = false := by decide +kernel

/-! ### Round 5: roots below a member, formed without a load

`union U5 { int i; unsigned char c; struct S5 s; struct A5 a; } g5`,
`struct S5 { unsigned char b; }`, `struct A5 { unsigned char b[1]; }`.
The address or decay of a member is a root only when its base is one
(`lvBase`), so arithmetic on the singleton `g5.s` (C17 6.5.6p7, p8) and
a call's result keep the flag: these are not `c17-171` (c), which needs
a pointer read from an object. -/

def s5Comp : Composite :=
  { tag := some "S5", isUnion := false,
    members := #[{ name := some "b", type := ucharTy, offset := 0, align := 1 }],
    size := 1, align := 1, complete := true, hasFlexibleArray := false, packed := false }
def a5Comp : Composite :=
  { tag := some "A5", isUnion := false,
    members := #[{ name := some "b", type := ucArr1, offset := 0, align := 1 }],
    size := 1, align := 1, complete := true, hasFlexibleArray := false, packed := false }
def s5Ty : QualType := .mk (.composite 0) {} none
def a5Ty : QualType := .mk (.composite 1) {} none
def u5Ty : QualType := .mk (.composite 2) {} none
def u5Comp : Composite :=
  { tag := some "U5", isUnion := true,
    members := #[{ name := some "i", type := intTy, offset := 0, align := 4 },
      { name := some "c", type := ucharTy, offset := 0, align := 1 },
      { name := some "s", type := s5Ty, offset := 0, align := 1 },
      { name := some "a", type := a5Ty, offset := 0, align := 1 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def u5Mem : Mem :=
  mem1 (blk0 (.declared { target := T, unit := 0, comps := #[s5Comp, a5Comp, u5Comp], enums := #[], type := u5Ty })
    4 4 (.object true) .unit none false)

/-- `((union U5 *)q)->c`. -/
def toU5c (q : Ast.Expr) : Ast.Expr :=
  ex (.member (ex (.deref (rv (.conv .pointerToPointer q true false []) (pTy u5Ty)) false) u5Ty) 2 1) ucharTy

/-- `&g5.<j> + 2 - 2`, of type `t *`. -/
def arithMember (j : Nat) (t : QualType) : Ast.Expr :=
  let gj := ex (.member (ex (.var (.global "g5")) u5Ty) 2 j) t
  let up := rv (.ptrAdd (rv (.addrOf gj) (pTy t)) (rv (.intConst 2) intTy) 1 false) (pTy t)
  rv (.ptrAdd up (rv (.intConst 2) intTy) 1 true) (pTy t)

/-- A call `f()` returning a `t *`, as the frontend gives it: the
function designator `f` decayed to a function pointer (C17 6.3.2.1p4). -/
def callP (t : QualType) : Ast.Expr :=
  let ft : FunType := .mk (pTy t) [] false true
  let fq : QualType := .mk (.function ft) {} none
  rv (.call (rv (.conv .functionDecay (ex (.var (.global "f")) fq) false false []) (pTy fq)) #[] ft false) (pTy t)

/-- `((union U5 *)&(&g5.s + 2 - 2)->b)->c`. -/
def arithAddrRoot : Ast.Expr :=
  let b := ex (.member (ex (.deref (arithMember 2 s5Ty) false) s5Ty) 0 0) ucharTy
  toU5c (rv (.addrOf b) (pTy ucharTy))
/-- `((union U5 *)&f()->b)->c`, `f` returning `(struct S5 *)&g5.i`. -/
def callAddrRoot : Ast.Expr :=
  let b := ex (.member (ex (.deref (callP s5Ty) false) s5Ty) 0 0) ucharTy
  toU5c (rv (.addrOf b) (pTy ucharTy))
/-- `((union U5 *)(&g5.a + 2 - 2)->b)->c`. -/
def arithDecayRoot : Ast.Expr :=
  let b := ex (.member (ex (.deref (arithMember 3 a5Ty) false) a5Ty) 1 0) ucArr1
  toU5c (rv (.conv .arrayDecay b false false []) (pTy ucharTy))
/-- `((union U5 *)f()->b)->c`, `f` returning a `struct A5 *` into `g5`. -/
def callDecayRoot : Ast.Expr :=
  let b := ex (.member (ex (.deref (callP a5Ty) false) a5Ty) 1 0) ucArr1
  toU5c (rv (.conv .arrayDecay b false false []) (pTy ucharTy))

theorem arith_addr_root_lvRepr : lvRepr arithAddrRoot = true := by decide +kernel
theorem arith_addr_root_repr : MemberRepr u5Mem 0 0 arithAddrRoot = true := by decide +kernel
theorem call_addr_root_lvRepr : lvRepr callAddrRoot = true := by decide +kernel
theorem call_addr_root_repr : MemberRepr u5Mem 0 0 callAddrRoot = true := by decide +kernel
theorem arith_decay_root_lvRepr : lvRepr arithDecayRoot = true := by decide +kernel
theorem arith_decay_root_repr : MemberRepr u5Mem 0 0 arithDecayRoot = true := by decide +kernel
theorem call_decay_root_lvRepr : lvRepr callDecayRoot = true := by decide +kernel
theorem call_decay_root_repr : MemberRepr u5Mem 0 0 callDecayRoot = true := by decide +kernel

/-- `union U0 { int i; unsigned char c; struct S5 a[0]; } g0` (GNU C's
zero-length array, C17 6.7.6.2p1 excludes it). `((union U0 *)&g0.a->b)->c`
and, with `struct A5`, `((union U0 *)g0.a->b)->c`: `g0.a` has no element,
so its decay is no root: kept. -/
def s5Arr0 : QualType := .mk (.array s5Ty (.fixed 0)) {} none
def a5Arr0 : QualType := .mk (.array a5Ty (.fixed 0)) {} none
def u0Ty : QualType := .mk (.composite 3) {} none
def u0Comp : Composite :=
  { tag := some "U0", isUnion := true,
    members := #[{ name := some "i", type := intTy, offset := 0, align := 4 },
      { name := some "c", type := ucharTy, offset := 0, align := 1 },
      { name := some "a", type := s5Arr0, offset := 0, align := 1 },
      { name := some "d", type := a5Arr0, offset := 0, align := 1 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def u0Mem : Mem :=
  mem1 (blk0 (.declared { target := T, unit := 0, comps := #[s5Comp, a5Comp, u5Comp, u0Comp], enums := #[], type := u0Ty })
    4 4 (.object true) .unit none false)
def toU0c (q : Ast.Expr) : Ast.Expr :=
  ex (.member (ex (.deref (rv (.conv .pointerToPointer q true false []) (pTy u0Ty)) false) u0Ty) 3 1) ucharTy
/-- `*g0.<j>`, the first element of a zero-length array member, of type `t`. -/
def zeroElem (j : Nat) (arr t : QualType) : Ast.Expr :=
  let gj := ex (.member (ex (.var (.global "g0")) u0Ty) 3 j) arr
  ex (.deref (rv (.conv .arrayDecay gj false false []) (pTy t)) false) t
def zeroAddrRoot : Ast.Expr :=
  toU0c (rv (.addrOf (ex (.member (zeroElem 2 s5Arr0 s5Ty) 0 0) ucharTy)) (pTy ucharTy))
def zeroDecayRoot : Ast.Expr :=
  toU0c (rv (.conv .arrayDecay (ex (.member (zeroElem 3 a5Arr0 a5Ty) 1 0) ucArr1) false false []) (pTy ucharTy))
theorem zero_len_addr_root_lvRepr : lvRepr zeroAddrRoot = true := by decide +kernel
theorem zero_len_addr_root_repr : MemberRepr u0Mem 0 0 zeroAddrRoot = true := by decide +kernel
theorem zero_len_decay_root_lvRepr : lvRepr zeroDecayRoot = true := by decide +kernel
theorem zero_len_decay_root_repr : MemberRepr u0Mem 0 0 zeroDecayRoot = true := by decide +kernel

/-- `((union U5 *)((struct fake *)&g5.i)->a)->c`, `struct fake { unsigned
char a[1]; }` not in `g5` (C17 6.5.2.3p4): the decay of a flagged member
over a root base is no root: kept. -/
def fakeATy : QualType := .mk (.composite 9) {} none
def fakeDecayRoot : Ast.Expr :=
  let gI5 := ex (.member (ex (.var (.global "g5")) u5Ty) 2 0) intTy
  let toFake := rv (.conv .pointerToPointer (rv (.addrOf gI5) (pTy intTy)) true false []) (pTy fakeATy)
  let a := ex (.member (ex (.deref toFake false) fakeATy) 9 0) ucArr1
  toU5c (rv (.conv .arrayDecay a false false []) (pTy ucharTy))
theorem fake_decay_root_lvRepr : lvRepr fakeDecayRoot = true := by decide +kernel
theorem fake_decay_root_repr : MemberRepr u5Mem 0 0 fakeDecayRoot = true := by decide +kernel

/-- Roots formed without a load, cleared: the decay of a real member array,
`((union U5 *)g5.a.b)->c`; an identity cast in the chain, `((union U5
*)(unsigned char *)&g5.c)->c`; and the address of a compound literal's
member, `((union U5 *)&((union U5){0}).s.b)->c`. -/
def directDecayRoot : Ast.Expr :=
  let gab := ex (.member (ex (.member (ex (.var (.global "g5")) u5Ty) 2 3) a5Ty) 1 0) ucArr1
  toU5c (rv (.conv .arrayDecay gab false false []) (pTy ucharTy))
def castChainRoot : Ast.Expr :=
  let gc := ex (.member (ex (.var (.global "g5")) u5Ty) 2 1) ucharTy
  toU5c (rv (.conv .cast (rv (.addrOf gc) (pTy ucharTy)) true false []) (pTy ucharTy))
def litAddrRoot : Ast.Expr :=
  let lsb := ex (.member (ex (.member (ex (.compoundLit "lit" #[]) u5Ty) 2 2) s5Ty) 0 0) ucharTy
  toU5c (rv (.addrOf lsb) (pTy ucharTy))
theorem direct_decay_root_repr : MemberRepr u5Mem 0 0 directDecayRoot = false := by decide +kernel
theorem cast_chain_root_repr : MemberRepr u5Mem 0 0 castChainRoot = false := by decide +kernel
theorem lit_addr_root_repr : MemberRepr u5Mem 0 0 litAddrRoot = false := by decide +kernel

/-- The same shape from `g5.s` itself is cleared: `((union U5 *)&g5.s.b)->c`. -/
def directAddrRoot : Ast.Expr :=
  let b := ex (.member (ex (.member (ex (.var (.global "g5")) u5Ty) 2 2) s5Ty) 0 0) ucharTy
  toU5c (rv (.addrOf b) (pTy ucharTy))
theorem direct_addr_root_repr : MemberRepr u5Mem 0 0 directAddrRoot = false := by decide +kernel

/-- `((union z *)k.arr[0].a)->i`: the decay of a member of an array
element, whose base is `*(k.arr + 0)`, a dereference of pointer
arithmetic and so no root (`lvBase`): kept, a completeness limit, as
before C1 (`((union z *)&k.i)->i` is cleared). -/
def elemMemberRoot : Ast.Expr :=
  let arr := ex (.member (ex (.var (.global "k")) zTy) 1 1) sArr1
  let el := ex (.deref (rv (.ptrAdd (rv (.conv .arrayDecay arr false false []) (pTy sTy)) (rv (.intConst 0) intTy) 2 false) (pTy sTy)) true) sTy
  let a := ex (.member el 0 0) ucArr1
  let cast := rv (.conv .pointerToPointer (rv (.conv .arrayDecay a false false []) (pTy ucharTy)) true false []) (pTy zTy)
  ex (.member (ex (.deref cast false) zTy) 1 0) intTy

theorem elem_member_root_lvRepr : lvRepr elemMemberRoot = true := by decide +kernel
theorem elem_member_root_repr : MemberRepr zMem 0 0 elemMemberRoot = true := by decide +kernel

/-! ### The scalar leaf -/

/-- `((union u *)&g.i)->i`. -/
def backcastI : Ast.Expr :=
  let cast := rv (.conv .pointerToPointer (rv (.addrOf gI) (pTy intTy)) true false []) (pTy uTy)
  ex (.member (ex (.deref cast false) uTy) 3 0) intTy

/-- At offset 1, inside the four-byte `i` but not at its start: kept. -/
theorem leaf_interior_repr : MemberRepr unionObj 0 1 backcastI = true := by decide +kernel
/-- At offset 0 it is cleared. -/
theorem leaf_start_repr : MemberRepr unionObj 0 0 backcastI = false := by decide +kernel

/-- The same designation of `i` typed `char`, a shape the frontend never
builds: it pins `pathAt`'s check of the access's type at the member's
start: kept. -/
def backcastIc : Ast.Expr :=
  let cast := rv (.conv .pointerToPointer (rv (.addrOf gI) (pTy intTy)) true false []) (pTy uTy)
  ex (.member (ex (.deref cast false) uTy) 3 0) charTy

theorem leaf_type_repr : MemberRepr unionObj 0 0 backcastIc = true := by decide +kernel

/-! ### Admitted: roots formed from a pointer read from an object (`c17-171` (c))

A pointer read from an object carries no evidence of how its value was
formed, so a path from it, or from the address or decay of a member
reached through it, is cleared however the value was formed, a
fictitious member designation (C17 6.5.2.3p4) included: more defined
than C17 (docs/C-SEMANTICS.md, `c17-171`, case (c)). These pin today's
behaviour, so subobject provenance changing it shows up here. The inline
form, `fake_root_repr` above, stays flagged. -/

def fTy : QualType := .mk (.composite 5) {} none
def aTy : QualType := .mk (.composite 6) {} none
def ldP (t : QualType) : Ast.Expr := rv (.conv .lvalue (ex (.var (.local "p")) (pTy t)) false false []) (pTy t)

/-- `struct F { unsigned char b; } *p = (struct F *)&g.i;` then
`((union u *)&p->b)->c`. -/
def loadedAddrRoot : Ast.Expr :=
  let pb := ex (.member (ex (.deref (ldP fTy) false) fTy) 5 0) ucharTy
  let cast := rv (.conv .pointerToPointer (rv (.addrOf pb) (pTy ucharTy)) true false []) (pTy uTy)
  ex (.member (ex (.deref cast false) uTy) 3 1) charTy

theorem loaded_addr_root_lvRepr : lvRepr loadedAddrRoot = true := by decide +kernel
theorem loaded_addr_root_repr : MemberRepr unionObj 0 0 loadedAddrRoot = false := by decide +kernel

/-- `struct A { unsigned char b[1]; } *p = (struct A *)&g.i;` then
`((union u *)p->b)->c`. -/
def loadedDecayRoot : Ast.Expr :=
  let pb := ex (.member (ex (.deref (ldP aTy) false) aTy) 6 0) ucArr1
  let cast := rv (.conv .pointerToPointer (rv (.conv .arrayDecay pb false false []) (pTy ucharTy)) true false []) (pTy uTy)
  ex (.member (ex (.deref cast false) uTy) 3 1) charTy

theorem loaded_decay_root_lvRepr : lvRepr loadedDecayRoot = true := by decide +kernel
theorem loaded_decay_root_repr : MemberRepr unionObj 0 0 loadedDecayRoot = false := by decide +kernel

/-- `unsigned char *p = &((struct F *)&g.i)->b;` then `((union u *)p)->c`:
the inline `fake_root` value, stored and read back. -/
def storedFakeRoot : Ast.Expr :=
  let cast := rv (.conv .pointerToPointer (ldP ucharTy) true false []) (pTy uTy)
  ex (.member (ex (.deref cast false) uTy) 3 1) charTy

theorem stored_fake_root_lvRepr : lvRepr storedFakeRoot = true := by decide +kernel
theorem stored_fake_root_repr : MemberRepr unionObj 0 0 storedFakeRoot = false := by decide +kernel

/-! ### #1034's `((struct T *)&s)->d`, admitted since #599's C2

For `struct S { char c; int i; } s` and `struct T { char d; int j; }`
(the same layout), the intake admits `((struct T *)&s)->d` since C2
(`Slice.memberPun`: `C.ptrRoot (&s)`). The member step is defined
(`Red.member`: whether the member may be accessed is decided by the
access; no `struct T` is there, which C17 6.5.2.3p4 leaves undefined and
`c17-35` defines), and the byte read is a character-type access, which
6.5p7 permits to `s.c`. `C.MemberRepr` keeps the flag, the path's root
composite being `struct T`, not the declared `struct S`: a completeness
limit, which matters only beside an overlapping write of another size
(refused, `slice.pun-unseq`). -/

def s1034Comp : Composite :=
  { tag := some "S", isUnion := false,
    members := #[{ name := some "c", type := charTy, offset := 0, align := 1 },
      { name := some "i", type := intTy, offset := 4, align := 4 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def t1034Comp : Composite :=
  { tag := some "T", isUnion := false,
    members := #[{ name := some "d", type := charTy, offset := 0, align := 1 },
      { name := some "j", type := intTy, offset := 4, align := 4 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def s1034Ty : QualType := .mk (.composite 0) {} none
def t1034Ty : QualType := .mk (.composite 1) {} none
def s1034Decl : DeclTy := .declared { target := T, unit := 0, comps := #[s1034Comp, t1034Comp], enums := #[], type := s1034Ty }
def s1034Blk : Block := Mem.setBytes (blk0 s1034Decl 8 4 (.object true) .unit none false .undef) 0
  ((bytesOfInt 8 7).map .int)
/-- A declared `struct S s` with `s.c = 7` (and `s.i = 0`). -/
def s1034Mem : Mem := (mem1 (blk0 s1034Decl 8 4 (.object true) .unit none false .undef)).update 0 s1034Blk

/-- `((struct T *)&s)->d`. -/
def pun1034 : Ast.Expr :=
  let cast := rv (.conv .pointerToPointer (rv (.addrOf (ex (.var (.global "s")) s1034Ty)) (pTy s1034Ty)) true false []) (pTy t1034Ty)
  ex (.member (ex (.deref cast false) t1034Ty) 1 0) charTy

theorem pun1034_lvRepr : lvRepr pun1034 = true := by decide +kernel
/-- The flag is kept: `struct T` is not the declared type. -/
theorem pun1034_repr : MemberRepr s1034Mem 0 0 pun1034 = true := by decide +kernel

theorem pun1034_load_byte :
    Mem.Load s1034Mem (.int 1 true) 1 (.blk 0 0 .whole) 0 0 s1034Mem (.int 7) := by
  refine .mk (blk := s1034Blk) (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl ?_
  have hb : Mem.getBytes s1034Blk 0 (Chunk.int 1 true).size = [.int 7] := by decide
  have hv : (Val.int 7) = .int (intOfBytes true [7]) := by decide
  rw [hb, hv]
  exact .int (.other (fun _ _ h => nomatch h) .nil) rfl

/-- The read steps (no `.wrong`), giving `s.c`'s value, its touch
flagged (`pun1034_repr`). -/
theorem pun1034_load_steps :
    Red X (.op (.conv .lvalue pun1034 false false []) charTy [.loc (.blk 0 0 .whole) []])
      s1034Mem (.val (.int 7) [⟨false, 0, 0, 1, false, false, true, .plain⟩]) s1034Mem := by
  have h := Red.load (X := X) (e := pun1034) (cst := false) (fe := false) (rp := []) (ty := charTy)
    (fp := []) rfl rfl (.ofLoad pun1034_load_byte (by simp)) ?_
  · rw [pun1034_repr] at h; exact h
  · rw [pun1034_repr]; unfold WriteClash; simp

end VerifiedCC.C.SemTestsMemberRepr
