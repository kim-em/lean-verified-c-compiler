/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsCompLit
import VerifiedCC.C.SemTestsCompLitFrontend
import VerifiedCC.C.SemTestsBitfields

/-!
# Regression tests of the C semantics: bit-fields of compound literals

Definitions-only tests of the steps of a compound literal at a named
bit-field member (`Red.litPickBF` to `Red.litZeroBF`; C17 6.5.2.5,
6.7.9, 6.7.2.1p10; docs/C-SEMANTICS.md, *Compound literals*), with the
fixtures of `SemTestsCompLit` and `SemTestsBitfields`.
`scripts/mutation_check.py` checks that they reject their mutations.

* `frontend_lit_bf_steps`: the frontend's steps for `(struct s){.a = 1}`
  and `(struct s){.b = 1}` with `struct s { int a : 3; int b; }`, a store
  or a zero step at the bit-field `a`, the shapes the tests below run;
* `lit_bf_store_runs`: `(struct bfs){.a = 1}` starts, its bit-field store
  is picked, evaluated and written in the field's width, with the
  field's store footprint, settled, then the zero step of `b`, and the
  literal designates its object, where `a` reads 1;
* `lit_bf_zero_runs`: `(struct bfs){.b = 1}`'s zero step of `a` makes the
  field zero, with its footprint, settled;
* `lit_bf_any_order`: a bit-field store is picked from any place among
  the pending stores (6.7.9p23), the steps taken before it settled;
* `lit_bf_nested_store`, `lit_bf_nested_zero`: `(struct Outer){.inner.b
  = 2}`, the field through a member at offset 8, and `(struct Outer){.c
  = 'x'}`, whose zero step of `inner` splits into its members' (the
  unnamed bit-field left out, 6.7.9p9), the bit-fields among them
  zeroed by `Red.litZeroBF`, the bits around them kept;
* `lit_bf_indet_copied`: an indeterminate value is copied, the field
  taking a value of its width;
* `lit_bf_void_ub`, `lit_bf_float_ub` (undefined: the missing value of a
  call, 6.9.1p12; a floating value that does not fit the field,
  6.3.1.4p1), `lit_bf_int_wraps` (an integer is reduced, GCC's choice);
* `lit_bf_volatile_stuck` (a volatile bit-field: outside the domain);
* `lit_bf_settled` (the initialisation's writes do not clash with an
  update of the literal's own field, `++((struct bfs){.a = 1}).a`, and
  still conflict with an unsequenced read of the field, 6.5p2).
-/

namespace VerifiedCC.C.SemTestsCompLitBF

open Lean Elab Tactic
open CFrontend CFrontend.Ast
open VerifiedCC.C.SemTests (T intTy)
open VerifiedCC.C.SemTestsCompLit (litName lvOf actOf litN litSrc litMem single_eq bfNone XV bfsTy LV)
open VerifiedCC.C.SemTestsBitfields (bfA bfB s1Ty outerTy blkO afterStore memB blkB bfRead_ints exposeFrags_ints
  uintTy eB fltR)

/-! ### The frontend's steps -/

/-- With `struct s { int a : 3; int b; }`, `(struct s){.a = 1}` is a store
at the bit-field `a` (member 0) then a zero step of `b`, and
`(struct s){.b = 1}` a zero step at `a` then a store of `b`: the steps of
every named member, in layout order, a bit-field's among them. -/
theorem frontend_lit_bf_steps : True := by
  run_tac do
    for (src, store) in [("struct s { int a : 3; int b; }; int f(void) { struct s *p = &(struct s){.a = 1}; return 0; }", true),
        ("struct s { int a : 3; int b; }; int f(void) { struct s *p = &(struct s){.b = 1}; return 0; }", false)] do
      match SemTestsCompLitFrontend.parse src with
      | .error ids => throwError m!"rejected: {ids}"
      | .ok p =>
        let some c := p.composites.findIdx? (·.tag == some "s") | throwError m!"{src}: no struct s"
        unless (p.composites[c]!.members[0]?.bind (·.bitField)).isSome do throwError m!"{src}: a is no bit-field"
        match SemTestsCompLitFrontend.bodyOf src with
        | .error e => throwError m!"{e}"
        | .ok b => match SemTestsCompLitFrontend.stmtLitSteps b with
          | [steps] => match steps.toList, store with
            | [.store #[.member c₁ 0] _, .zero #[.member c₂ 1]], true => unless c₁ == c && c₂ == c do throwError m!"{src}"
            | [.zero #[.member c₁ 0], .store #[.member c₂ 1] _], false => unless c₁ == c && c₂ == c do throwError m!"{src}"
            | _, _ => throwError m!"{src}: {steps.size} steps"
          | ls => throwError m!"{src}: {ls.length} literals"
  trivial

/-! ### `struct bfs { int a : 3; int b; }` (`SemTestsCompLit.bfsComp`) -/

def one : Ast.Expr := SemTests.ex (.intConst 1)

/-- `a`'s layout in `struct bfs`, `bfA`. -/
theorem bfs_a : bfSubobject (XV bfsTy).L.target ((XV bfsTy).L.comps (XV bfsTy).act.unit) bfsTy [.member 5 0] =
    some (0, bfA) := rfl

theorem el_bfs : (XV bfsTy).act.localVar litName = some { lvOf bfsTy with align := 1 } := rfl

theorem noVol_bfs : ¬ VolPart ((XV bfsTy).L.comps (XV bfsTy).act.unit) bfsTy := by
  intro h
  cases h with
  | qual h => cases h
  | member hm hv =>
    rename_i i mb
    rcases i with _ | _ | i
    · cases hm; exact SemTestsCompLit.noVol_int _ hv
    · cases hm; exact SemTestsCompLit.noVol_int _ hv
    · cases hm

theorem noConst_bfs : ¬ ConstPart ((XV bfsTy).L.comps (XV bfsTy).act.unit) bfsTy := by
  intro h
  cases h with
  | qual h => cases h
  | member hm hv =>
    rename_i i mb
    rcases i with _ | _ | i
    · cases hm; cases hv with | qual h => cases h
    · cases hm; cases hv with | qual h => cases h
    · cases hm

theorem noFlex_bfs : ¬ FlexPart ((XV bfsTy).L.comps (XV bfsTy).act.unit) bfsTy := by
  intro h
  cases h with
  | here hd hf => cases hd; cases hf
  | member hm hv =>
    rename_i i mb
    rcases i with _ | _ | i
    · cases hm; cases hv
    · cases hm; cases hv
    · cases hm

theorem noMis_bfs : ¬ MisalignedPart (XV bfsTy).L.target ((XV bfsTy).L.comps (XV bfsTy).act.unit) bfsTy := by
  intro h
  cases h with
  | @here _ _ _ d i mb al hd hm hbf hal hne =>
    have e : ((XV bfsTy).L.comps (XV bfsTy).act.unit)[5]? = some SemTestsCompLit.bfsComp := rfl
    rw [e] at hd; cases hd
    rcases i with _ | _ | i
    · simp [SemTestsCompLit.bfsComp] at hm; subst hm; cases hbf
    · simp [SemTestsCompLit.bfsComp] at hm; subst hm
      have e2 : objAlign (XV bfsTy).L.target ((XV bfsTy).L.comps (XV bfsTy).act.unit) intTy.ty = some 4 := rfl
      rw [e2] at hal; cases hal
      revert hne; decide
    · simp [SemTestsCompLit.bfsComp] at hm
  | member hm hv =>
    rename_i i mb
    rcases i with _ | _ | i
    · cases hm; cases hv
    · cases hm; cases hv
    · cases hm

/-- Two steps of which one is a store share no value expression. -/
theorem noShared2 (a b : InitStep) (h : ∀ p e q e', a = .store p e → b = .store q e' → e ≠ e') :
    ¬ SharedValue [a, b] := by
  rintro ⟨i, j, p, q, e, hne, hi, hj⟩
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at hi hj hne
  · exact h _ _ _ _ hi hj rfl
  · exact h _ _ _ _ hj hi rfl

theorem noRange2 (a b : InitStep)
    (h : ∀ st, (st = a ∨ st = b) → ∀ p e, st = .store p e → ∀ l r ty cat loc, e ≠ .mk (.assign l r) ty cat loc) :
    ¬ RangeTemp [a, b] := by
  rintro ⟨i, p, t, ty₁, cat₁, loc₁, rhs, ty, cat, loc, hi, -⟩
  rcases i with _ | _ | i <;> simp at hi
  · exact h a (.inl rfl) _ _ hi _ _ _ _ _ rfl
  · exact h b (.inr rfl) _ _ hi _ _ _ _ _ rfl

def stA : Array InitStep := #[.store #[.member 5 0] one, .zero #[.member 5 1]]

/-- The field's store footprint, settled (`bfFoot`). -/
def wA : Footprint := (bfFoot bfA true 0 0).settle

/-- **A literal that sets a bit-field**, `(struct bfs){.a = 1}`: it
starts (zeroing the bytes no ordinary step covers, `a`'s among them),
its store of `a` is picked (`Red.litPickBF`), the value `1` is written in
the field's width with the field's store footprint, settled
(`Red.litStoreBF`), `b` is zeroed, and the literal designates its object,
where `a` reads 1. -/
theorem lit_bf_store_runs :
    ∃ m₁, Red (XV bfsTy) (litSrc bfsTy stA) litMem (.op (litN stA) bfsTy [.val .void []]) m₁ ∧
    Red (XV bfsTy) (.op (litN stA) bfsTy [.val .void []]) m₁
      (.op (litN ⟨[.zero #[.member 5 1]]⟩) bfsTy [.seqd (litN ⟨[.store #[.member 5 0] one]⟩) bfsTy [] (.src one)]) m₁ ∧
    ∃ m₂, Red (XV bfsTy) (.seqd (litN ⟨[.store #[.member 5 0] one]⟩) bfsTy [] (.val (.int 1) [])) m₁
      (.val .void wA) m₂ ∧
    ∃ m₃, Red (XV bfsTy) (.op (litN ⟨[.zero #[.member 5 1]]⟩) bfsTy [.val .void wA]) m₂
      (.op (litN ⟨[]⟩) bfsTy [.val .void (wA ++ byteWrites 0 4 4)]) m₃ ∧
    Red (XV bfsTy) (.op (litN ⟨[]⟩) bfsTy [.val .void (wA ++ byteWrites 0 4 4)]) m₃
      (.loc (.blk 0 0) (wA ++ byteWrites 0 4 4)) m₃ ∧
    Mem.BFRead m₃ bfA 0 0 m₃ (.int 1) := by
  refine ⟨_, .litStartAgg (n := 8) (blk := SemTestsMemcpy.obj16 (fun _ => .undef)) rfl rfl rfl noVol_bfs
      (.inr noConst_bfs) rfl rfl rfl (by decide) (.inl fun _ _ => rfl) noMis_bfs
      (noShared2 _ _ fun _ _ _ _ _ h => by cases h)
      (noRange2 _ _ fun st hst p e h => by rcases hst with rfl | rfl <;> cases h; intro _ _ _ _ _ h; cases h)
      noFlex_bfs,
    .litPickBF (pre := []) rfl rfl bfs_a, _,
    .litStoreBF (z := 1) rfl rfl bfs_a ⟨_, rfl, rfl, rfl, by decide⟩ (by decide)
      (.mk (fill := [0]) rfl (exposeFrags_ints _ _ (by decide)) rfl rfl), _,
    .litZero (n := 4) (off := 4) (sty := intTy) (b := 0) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl
      ⟨4, rfl, SemTestsR1.aligned_of _ 0 _ _ _ rfl (by decide) (by decide)⟩,
    .litDone rfl, bfRead_ints rfl (by decide) (by decide)⟩

def stB : Array InitStep := #[.zero #[.member 5 0], .store #[.member 5 1] one]

/-- **A literal whose bit-field is zero-filled**, `(struct bfs){.b = 1}`:
the zero step of `a`, the first pending step (6.7.9p21, p10), makes the
field zero, its bits written in the footprint, settled, and the store of
`b` is left pending (`Red.litZeroBF`). Here the field held 7 before. -/
theorem lit_bf_zero_runs :
    ∃ m', Red (XV bfsTy) (.op (litN stB) bfsTy [.val .void []]) (memB [7])
      (.op (litN ⟨[.store #[.member 5 1] one]⟩) bfsTy [.val .void wA]) m' ∧
      Mem.BFRead m' bfA 0 0 m' (.int 0) :=
  ⟨_, .litZeroBF rfl rfl rfl bfs_a ⟨_, rfl, rfl, rfl, by decide⟩
      (.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl),
    bfRead_ints rfl rfl (by decide)⟩

/-- **The bit-field's store is picked from any place** among the pending
stores (6.7.9p23), after the store of `b` here, with the footprint of the
steps taken settled (they are sequenced before it). -/
theorem lit_bf_any_order (fp : Footprint) :
    Red (XV bfsTy) (.op (litN #[.store #[.member 5 1] one, .store #[.member 5 0] one]) bfsTy [.val .void fp]) litMem
      (.op (litN ⟨[.store #[.member 5 1] one]⟩) bfsTy
        [.seqd (litN ⟨[.store #[.member 5 0] one]⟩) bfsTy fp.settle (.src one)]) litMem :=
  .litPickBF (pre := [.store #[.member 5 1] one]) rfl rfl bfs_a

/-! ### Through members: `struct Outer { char c; struct S1 inner; }` -/

def LB : Linked := { target := T, units := [SemTestsBitfields.P] }
def XB (ty : QualType) : Ctx := { L := LB, act := actOf ty }

/-- The `struct Outer` literal's block, holding the bytes `bs`. -/
def memO (bs : List Nat) : Mem := SemTests.mem1 (blkO bs)

/-- **A nested bit-field store**, `(struct Outer){.inner.b = 2}`: the
field is found through `inner`, at offset 8, picked and written there,
with its footprint at offset 8; `c` (`'x'`, byte 0) and `inner.a` (7, in
the byte of `b`) are unchanged. -/
theorem lit_bf_nested_store :
    bfSubobject T SemTestsBitfields.cs outerTy [.member 2 1, .member 0 1] = some (8, bfB) ∧
    Red (XB outerTy) (.op (litN #[.store #[.member 2 1, .member 0 1] eB]) outerTy [.val .void []])
        (memO [120, 0, 0, 0, 0, 0, 0, 0, 7])
      (.op (litN ⟨[]⟩) outerTy [.seqd (litN ⟨[.store #[.member 2 1, .member 0 1] eB]⟩) outerTy [] (.src eB)])
        (memO [120, 0, 0, 0, 0, 0, 0, 0, 7]) ∧
    ∃ m', Red (XB outerTy) (.seqd (litN ⟨[.store #[.member 2 1, .member 0 1] eB]⟩) outerTy [] (.val (.int 2) []))
        (memO [120, 0, 0, 0, 0, 0, 0, 0, 7]) (.val .void (bfFoot bfB true 0 8).settle) m' ∧
      Mem.BFRead m' bfB 0 8 m' (.int 2) ∧ Mem.BFRead m' bfA 0 8 m' (.int (-1)) ∧
      (m'.blocks 0).map (·.contents 0) = some (.int 120) :=
  ⟨by decide, .litPickBF (pre := []) rfl rfl rfl, _,
    .litStoreBF (z := 2) rfl rfl rfl ⟨_, rfl, rfl, rfl, by decide⟩ (by decide)
      (.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl),
    bfRead_ints rfl rfl (by decide), bfRead_ints rfl rfl (by decide), rfl⟩

/-- The zero steps of `struct S1`'s named members at `inner` (`zeroParts`:
the unnamed zero-width bit-field, member 4, left out, 6.7.9p9). -/
def innerParts : List InitStep :=
  [.zero #[.member 2 1, .member 0 0], .zero #[.member 2 1, .member 0 1], .zero #[.member 2 1, .member 0 2],
    .zero #[.member 2 1, .member 0 3], .zero #[.member 2 1, .member 0 5], .zero #[.member 2 1, .member 0 6]]

/-- **Nested zero-filled bit-fields**, `(struct Outer){.c = 'x'}`: the
zero step of `inner` (a structure) zeroes its bytes and splits into its
named members' zero steps (`Red.litZeroSplit`), and the first of them,
the bit-field `inner.a`, is taken by `Red.litZeroBF` at offset 8, with
its footprint there. Here `inner` held GCC's `g1` bytes (`a` −1, `b` 7)
before the split; the split makes them zero, and the zero step of `a`
keeps `b` (in the same byte) zero. -/
theorem lit_bf_nested_zero :
    zeroParts SemTestsBitfields.cs #[.member 2 1] s1Ty.ty = innerParts ∧
    ∃ m₁, Red (XB outerTy) (.op (litN #[.zero #[.member 2 1]]) outerTy [.val .void []])
        (memO ([120, 0, 0, 0, 0, 0, 0, 0] ++ SemTestsBitfields.gccS1))
      (.op (litN ⟨innerParts⟩) outerTy [.val .void []]) m₁ ∧
    ∃ m', Red (XB outerTy) (.op (litN ⟨innerParts⟩) outerTy [.val .void []]) m₁
        (.op (litN ⟨innerParts.drop 1⟩) outerTy [.val .void (bfFoot bfA true 0 8).settle]) m' ∧
      Mem.BFRead m' bfA 0 8 m' (.int 0) ∧ Mem.BFRead m' bfB 0 8 m' (.int 0) ∧
      (m'.blocks 0).map (·.contents 0) = some (.int 120) :=
  ⟨rfl, _,
    .litZeroSplit (n := 16) (off := 8) (sty := s1Ty) (b := 0) (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl
      (by decide) rfl, _,
    .litZeroBF rfl rfl rfl rfl ⟨_, rfl, rfl, rfl, by decide⟩
      (.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl),
    bfRead_ints rfl rfl (by decide), bfRead_ints rfl rfl (by decide), rfl⟩

/-! ### Values -/

/-- **An indeterminate value is copied** into the field (`Red.litBFIndet`:
the frontend gives it without a conversion when it has the field's
declared type), the field taking a value of its width, here 0. -/
theorem lit_bf_indet_copied :
    ∃ m', Red (XV bfsTy) (.seqd (litN ⟨[.store #[.member 5 0] one]⟩) bfsTy [] (.val .undef [])) (memB [7])
      (.val .void wA) m' ∧ Mem.BFRead m' bfA 0 0 m' (.int 0) :=
  ⟨_, .litBFIndet (z := 0) rfl rfl bfs_a rfl ⟨_, rfl, rfl, rfl, by decide⟩ (by decide)
      (.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl),
    bfRead_ints rfl rfl (by decide)⟩

/-- No step of a literal's store at `a` but the bit-field rules: `a` is
no subobject. -/
theorem bfs_a_sub : subobject (XV bfsTy).L.target ((XV bfsTy).L.comps (XV bfsTy).act.unit) bfsTy [.member 5 0] = none :=
  rfl

/-- A value stored by the bit-field rules, at `a`: none from `v` if
`Red.litStoreBF` and `Red.litBFIndet` have none. -/
theorem bf_store_none (e : Ast.Expr) (v : Val) (m : Mem)
    (hs : ∀ b z m', v = .int z → BFInit m b 0 bfA → (bfFromFloat e = true → bfWrap bfA z = z) →
      m.BFWrite bfA b 0 z m' → False)
    (hi : bfIndetVal v = false) :
    ¬ ∃ r' m', Red (XV bfsTy) (.seqd (litN ⟨[.store #[.member 5 0] e]⟩) bfsTy [] (.val v [])) m r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | logR hn => rcases hn with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | valR hn => rcases hn with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | litStore _ hl hsub =>
    rw [el_bfs] at hl; cases hl
    exact bfNone hsub bfs_a_sub
  | litStoreBF _ hl hbf hin hf hw =>
    rw [el_bfs] at hl; cases hl
    cases hbf.symm.trans bfs_a
    exact hs _ _ _ rfl hin hf hw
  | litBFIndet _ _ _ hv => rw [hi] at hv; cases hv

/-- **The missing value of a call is undefined** (6.9.1p12): the redex is
in the slice and has no step (`Red.litStoreBF` stores an integer,
`Red.litBFIndet` an indeterminate value). -/
theorem lit_bf_void_ub :
    RedInSlice T (.seqd (litN ⟨[.store #[.member 5 0] one]⟩) bfsTy [] (.val .void [])) ∧
      ¬ ∃ r' m', Red (XV bfsTy) (.seqd (litN ⟨[.store #[.member 5 0] one]⟩) bfsTy [] (.val .void [])) litMem r' m' :=
  ⟨by simp [RedInSlice, RExpr.done], bf_store_none _ _ _ (fun _ _ _ h => by cases h) rfl⟩

/-- `8.0` converted to `int a:3`'s declared type (`bfFromFloat`). -/
def flt8 : Ast.Expr := SemTestsBitfields.ex (.conv .assign
  (SemTestsBitfields.ex (.var (.local "x")) (.mk (.float .double) {} none)) false false) intTy

/-- **A floating initialiser that does not fit the field is undefined**
(6.3.1.4p1, as `Step.initBFUB`): `(struct bfs){.a = 8.0}`, 8 not fitting
`int a:3`, is in the slice and has no step. -/
theorem lit_bf_float_ub :
    RedInSlice T (.seqd (litN ⟨[.store #[.member 5 0] flt8]⟩) bfsTy [] (.val (.int 8) [])) ∧
      ¬ ∃ r' m', Red (XV bfsTy) (.seqd (litN ⟨[.store #[.member 5 0] flt8]⟩) bfsTy [] (.val (.int 8) [])) (memB [])
        r' m' :=
  ⟨by simp [RedInSlice, RExpr.done],
    bf_store_none _ _ _ (fun _ _ _ h _ hf _ => by cases h; exact absurd (hf rfl) (by decide)) rfl⟩

/-- **An integer initialiser is reduced modulo `2 ^ width`** (GCC's
choice for a signed field, 6.3.1.3p3): `(struct bfs){.a = 8}` stores 0. -/
theorem lit_bf_int_wraps :
    ∃ m', Red (XV bfsTy) (.seqd (litN ⟨[.store #[.member 5 0] one]⟩) bfsTy [] (.val (.int 8) [])) (memB [])
      (.val .void wA) m' ∧ Mem.BFRead m' bfA 0 0 m' (.int 0) :=
  ⟨_, .litStoreBF (z := 8) rfl rfl bfs_a ⟨_, rfl, rfl, rfl, by decide⟩ (by decide)
      (.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl),
    bfRead_ints rfl rfl (by decide)⟩

/-! ### Outside the domain, and sequencing -/

/-- `struct S1` with a `volatile` bit-field `a` (`SemTestsBitfields.s1Vol`). -/
def s1VolTy : QualType := .mk (.composite 1) {} none

/-- **A volatile bit-field's store is never picked** (`bfSubobject` gives
none for it; its write would be a volatile access, *Volatile accesses*),
and the node is not in the slice: stuck, not undefined. (Such a literal
has no start either, `VolPart`.) -/
theorem lit_bf_volatile_stuck (e : Ast.Expr) (m : Mem) :
    ¬ RedInSlice T (.op (litN #[.store #[.member 1 0] e]) s1VolTy [.val .void []]) ∧
      ¬ ∃ r' m', Red (XB s1VolTy) (.op (litN #[.store #[.member 1 0] e]) s1VolTy [.val .void []]) m r' m' := by
  refine ⟨by simp [RedInSlice, NodeInSlice, litN], ?_⟩
  rintro ⟨r', m', h⟩
  have el : (XB s1VolTy).act.localVar litName = some (lvOf s1VolTy) := rfl
  cases h with
  | litPick hl hs _ hsub =>
    rw [el] at hl; cases hl
    obtain ⟨rfl, hs, rfl⟩ := single_eq hs
    simp at hs; obtain ⟨rfl, rfl⟩ := hs
    exact bfNone hsub rfl
  | litPickBF hl hs hbf =>
    rw [el] at hl; cases hl
    obtain ⟨rfl, hs, rfl⟩ := single_eq hs
    simp at hs; obtain ⟨rfl, rfl⟩ := hs
    exact bfNone hbf rfl
  | litZero _ _ hs => simp at hs
  | litZeroSplit _ _ hs => simp at hs
  | litString _ _ hs => simp at hs
  | litZeroBF _ _ hs => simp at hs

/-- **The initialisation's writes are settled**: they do not clash with
an update of the literal's own field (`BFClash` looks at unsettled
writes), so `++((struct bfs){.a = 1}).a` is defined, and they still
conflict with an unsequenced read of the field through a pointer to an
earlier instance (6.5p2). -/
theorem lit_bf_settled :
    ¬ BFClash wA bfA 0 0 ∧ Conflict wA (bfFoot bfA false 0 0) := by
  decide

end VerifiedCC.C.SemTestsCompLitBF
