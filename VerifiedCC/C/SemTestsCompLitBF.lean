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
* `lit_bf_any_order`, `lit_bf_pick_after_start`: a bit-field store is
  picked from any place among the pending stores (6.7.9p23), the steps
  taken before it settled, also after the start of a literal whose
  ordinary member comes first;
* `lit_bf_nested_store`, `lit_bf_nested_zero`: `(struct Outer){.inner.b
  = 2}`, the field through a member at offset 8, and `(struct Outer){.c
  = 'x'}`, whose zero step of `inner` zeroes it whole in one step
  (`Red.litZeroAgg`), its bit-fields with it;
* `lit_bf_zero_keeps_neighbour`: a zero step keeps the other bits of its
  bytes (`b` beside `a` in `struct S1`);
* `lit_bf_store_keeps_fp`: the footprints before the store and of its
  value are kept, the field's write added;
* `lit_bf_indet_copied`: an indeterminate value is copied, the field
  taking a value of its width;
* `lit_bf_cover`, `lit_bf_mixed_bytes`, `lit_bf_reeval_full`: the bytes
  a bit-field fills are covered by its step (and only those, for a field
  that also shares bytes), so a literal evaluated again whose one
  bit-field store fills it starts, keeping the earlier bytes
  (6.5.2.5p15), and `lit_bf_reeval_alias_ub`: a read of the field
  through the earlier instance then conflicts;
* `lit_bf_void_ub`, `lit_bf_float_ub` (undefined: the missing value of a
  call, 6.9.1p12; a floating value that does not fit the field,
  6.3.1.4p1), `lit_bf_float_fits` (one that fits is stored),
  `lit_bf_int_wraps` (an integer is reduced, GCC's choice);
* `lit_bf_store_bounds_ub`, `lit_bf_zero_bounds_stuck` (a unit beyond the
  object: a store undefined, a zero step stuck, as for a declared object);
* `lit_bf_volatile_stuck` (a volatile bit-field: outside the domain);
* `lit_bf_full_byte_char_defined` (a character read of the field's byte does
  not conflict with its initialisation, a model choice), `frontend_lit_bf_float` (the frontend's
  floating initialisers, implicit and cast), `frontend_lit_bf_union_array`
  (a union literal's steps under its initialised array member);
* `lit_bf_settled` (the initialisation's writes do not clash with an
  update of the literal's own field, `++((struct bfs){.a = 1}).a`, and
  still conflict with an unsequenced read of the field, 6.5p2).
-/

namespace VerifiedCC.C.SemTestsCompLitBF

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests (T intTy)
open VerifiedCC.C.SemTestsCompLit (litName lvOf actOf litN litSrc litMem litBlk oldMem bfNone XV bfsTy LV
  slots_nil slots_open slots_lit)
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
theorem bfs_a : bfSubobject (XV bfsTy).L.target ((XV bfsTy).L.comps (XV bfsTy).act.unit) ((XV bfsTy).L.enums (XV bfsTy).act.unit) bfsTy [.member 5 0] =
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

theorem noMis_bfs : ¬ MisalignedPart (XV bfsTy).L.target ((XV bfsTy).L.comps (XV bfsTy).act.unit) ((XV bfsTy).L.enums (XV bfsTy).act.unit) bfsTy := by
  intro h
  cases h with
  | @here _ _ _ d i mb al hd hm hbf hal hne =>
    have e : ((XV bfsTy).L.comps (XV bfsTy).act.unit)[5]? = some SemTestsCompLit.bfsComp := rfl
    rw [e] at hd; cases hd
    rcases i with _ | _ | i
    · simp [SemTestsCompLit.bfsComp] at hm; subst hm; cases hbf
    · simp [SemTestsCompLit.bfsComp] at hm; subst hm
      have e2 : objAlign (XV bfsTy).L.target ((XV bfsTy).L.comps (XV bfsTy).act.unit) ((XV bfsTy).L.enums (XV bfsTy).act.unit) intTy.ty = some 4 := rfl
      rw [e2] at hal; cases hal
      revert hne; decide
    · simp [SemTestsCompLit.bfsComp] at hm
  | member hm hv =>
    rename_i i mb
    rcases i with _ | _ | i
    · cases hm; cases hv
    · cases hm; cases hv
    · cases hm

theorem noRange2 (a b : InitStep)
    (h : ∀ st, (st = a ∨ st = b) → ∀ p e, st = .store p e → ∀ l r ty cat loc, e ≠ .mk (.assign l r) ty cat loc) :
    ¬ RangeTemp [a, b] := by
  rintro ⟨i, p, t, ty₁, cat₁, loc₁, rhs, ty, cat, loc, hi, -⟩
  rcases i with _ | _ | i <;> simp at hi
  · exact h a (.inl rfl) _ _ hi _ _ _ _ _ rfl
  · exact h b (.inr rfl) _ _ hi _ _ _ _ _ rfl

def stA : Array InitStep := #[.store #[.member 5 0] one, .zero #[.member 5 1]]

/-- An open slot of a `struct bfs` literal (`litOpen`). -/
abbrev o : RExpr := litOpen litName bfsTy

/-- A fresh `struct bfs` literal (8 bytes, 4-aligned, as `memSmall`), with
`i` in block 1. -/
def bfsMem : Mem := litMem bfsTy 8 true LV 4

/-- The field's initialisation footprint (`bfInitFoot`): `a` fills no byte. -/
def wA : Footprint := bfInitFoot bfA 0 0

/-- **A literal that sets a bit-field**, `(struct bfs){.a = 1}`: it
starts (zeroing the bytes no ordinary step covers, `a`'s among them),
its store of `a` is picked (`Red.litPickBF`), the value `1` is written in
the field's width with the field's store footprint, settled
(`Red.litStoreBF`), `b` is zeroed, and the literal designates its object,
where `a` reads 1. -/
theorem lit_bf_store_runs :
    ∃ m₁, Red (XV bfsTy) (litSrc bfsTy stA) bfsMem (.op (litN stA) bfsTy [.val .void [], o, o]) m₁ ∧
    Red (XV bfsTy) (.op (litN stA) bfsTy [.val .void [], o, o]) m₁
      (.op (litN stA) bfsTy [.seqd (litN ⟨[.store #[.member 5 0] one]⟩) bfsTy [] (.src one), o, o]) m₁ ∧
    ∃ m₂, Red (XV bfsTy) (.op (litN stA) bfsTy [.val .void [], .val (.int 1) [], o]) m₁
      (.op (litN ⟨[.zero #[.member 5 1]]⟩) bfsTy [.val .void wA, o]) m₂ ∧
    ∃ m₃, Red (XV bfsTy) (.op (litN ⟨[.zero #[.member 5 1]]⟩) bfsTy [.val .void wA, o]) m₂
      (.op (litN ⟨[]⟩) bfsTy [.val .void (wA ++ byteWrites 0 4 4)]) m₃ ∧
    Red (XV bfsTy) (.op (litN ⟨[]⟩) bfsTy [.val .void (wA ++ byteWrites 0 4 4)]) m₃
      (.loc (.blk 0 0 .whole) (wA ++ byteWrites 0 4 4)) m₃ ∧
    Mem.BFRead m₃ bfA 0 0 m₃ (.int 1) := by
  refine ⟨_, .litStartAgg (n := 8) (blk := litBlk bfsTy 8 (fun _ => .undef) true LV 4) rfl rfl rfl noVol_bfs
      (.inr noConst_bfs) rfl rfl rfl (by decide) noMis_bfs
      (noRange2 _ _ fun st hst p e h => by rcases hst with rfl | rfl <;> cases h; intro _ _ _ _ _ h; cases h)
      noFlex_bfs,
    .litPickBF (i := 0) rfl rfl rfl bfs_a (slots_open (slots_open slots_nil)) (fun _ => rfl), _,
    .litStoreBF (z := 1) rfl rfl rfl bfs_a ⟨_, rfl, rfl, rfl, by decide⟩ (by decide)
      (.mk (fill := [0]) rfl (exposeFrags_ints _ _ (by decide)) rfl rfl) (slots_open slots_nil), _,
    .litZero (n := 4) (off := 4) (sty := intTy) (b := 0) rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl
      ⟨4, rfl, SemTestsR1.aligned_of _ 0 _ _ _ rfl (by decide) (by decide)⟩ slots_nil,
    .litDone rfl, bfRead_ints rfl (by decide) (by decide)⟩

def stB : Array InitStep := #[.zero #[.member 5 0], .store #[.member 5 1] one]

/-- **A literal whose bit-field is zero-filled**, `(struct bfs){.b = 1}`:
the zero step of `a`, the first pending step (6.7.9p21, p10), makes the
field zero, its bits written in the footprint, settled, and the store of
`b` is left pending (`Red.litZeroBF`). Here the field held 7 before. -/
theorem lit_bf_zero_runs :
    ∃ m', Red (XV bfsTy) (.op (litN stB) bfsTy [.val .void [], o, o]) (memB [7])
      (.op (litN ⟨[.store #[.member 5 1] one]⟩) bfsTy [.val .void wA, o]) m' ∧
      Mem.BFRead m' bfA 0 0 m' (.int 0) :=
  ⟨_, .litZeroBF rfl rfl rfl bfs_a ⟨_, rfl, rfl, rfl, by decide⟩
      (.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl) (slots_open slots_nil),
    bfRead_ints rfl rfl (by decide)⟩

/-- **The bit-field's store is picked from any place** among the pending
stores (6.7.9p23; a converted value only first, `lit_bf_conv_waits`), after the store of `b` here, with the footprint of the
steps taken settled (they are sequenced before it). -/
theorem lit_bf_any_order (fp : Footprint) :
    Red (XV bfsTy) (.op (litN #[.store #[.member 5 1] one, .store #[.member 5 0] one]) bfsTy [.val .void fp, o, o])
        bfsMem
      (.op (litN #[.store #[.member 5 1] one, .store #[.member 5 0] one]) bfsTy
        [.seqd (litN ⟨[.store #[.member 5 0] one]⟩) bfsTy fp.settle (.src one), o, o]) bfsMem :=
  .litPickBF (i := 1) rfl rfl rfl bfs_a (slots_open (slots_open slots_nil)) (by decide)

/-! ### Through members: `struct Outer { char c; struct S1 inner; }` -/

def LB : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [SemTestsBitfields.P] }
def XB (ty : QualType) : Ctx := { L := LB, act := actOf ty }

/-- The `struct Outer` literal's block, holding the bytes `bs`. -/
def memO (bs : List Nat) : Mem := SemTests.mem1 (blkO bs)

/-- **A nested bit-field store**, `(struct Outer){.inner.b = 2}`: the
field is found through `inner`, at offset 8, picked and written there,
with its footprint at offset 8; `c` (`'x'`, byte 0) and `inner.a` (7, in
the byte of `b`) are unchanged. -/
theorem lit_bf_nested_store :
    bfSubobject T SemTestsBitfields.cs #[] outerTy [.member 2 1, .member 0 1] = some (8, bfB) ∧
    Red (XB outerTy) (.op (litN #[.store #[.member 2 1, .member 0 1] eB]) outerTy
        [.val .void [], litOpen litName outerTy]) (memO [120, 0, 0, 0, 0, 0, 0, 0, 7])
      (.op (litN #[.store #[.member 2 1, .member 0 1] eB]) outerTy
        [.seqd (litN ⟨[.store #[.member 2 1, .member 0 1] eB]⟩) outerTy [] (.src eB), litOpen litName outerTy])
        (memO [120, 0, 0, 0, 0, 0, 0, 0, 7]) ∧
    ∃ m', Red (XB outerTy) (.op (litN #[.store #[.member 2 1, .member 0 1] eB]) outerTy
        [.val .void [], .val (.int 2) []]) (memO [120, 0, 0, 0, 0, 0, 0, 0, 7])
        (.op (litN ⟨[]⟩) outerTy [.val .void (bfInitFoot bfB 0 8)]) m' ∧
      Mem.BFRead m' bfB 0 8 m' (.int 2) ∧ Mem.BFRead m' bfA 0 8 m' (.int (-1)) ∧
      (m'.blocks 0).map (·.contents 0) = some (.int 120) :=
  ⟨by decide, .litPickBF (i := 0) rfl rfl rfl rfl (slots_open slots_nil) (fun _ => rfl), _,
    .litStoreBF (z := 2) rfl rfl rfl rfl ⟨_, rfl, rfl, rfl, by decide⟩ (by decide)
      (.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl) slots_nil,
    bfRead_ints rfl rfl (by decide), bfRead_ints rfl rfl (by decide), rfl⟩

/-- **A zero step keeps the other bits of its bytes**: in a `struct S1`
literal whose byte 0 is 255 (`a` −1, `b` 31, as after the store of `b`,
`(struct S1){.b = 31}`), the zero step of `a` makes `a` zero and leaves
`b`, in the same byte, 31. -/
theorem lit_bf_zero_keeps_neighbour :
    ∃ m', Red (XB s1Ty) (.op (litN #[.zero #[.member 0 0]]) s1Ty [.val .void [], litOpen litName s1Ty]) (memB [255])
      (.op (litN ⟨[]⟩) s1Ty [.val .void wA]) m' ∧
      Mem.BFRead m' bfA 0 0 m' (.int 0) ∧ Mem.BFRead m' bfB 0 0 m' (.int 31) :=
  ⟨_, .litZeroBF rfl rfl rfl rfl ⟨_, rfl, rfl, rfl, by decide⟩
      (.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl) slots_nil,
    bfRead_ints rfl rfl (by decide), bfRead_ints rfl rfl (by decide)⟩

/-- **Nested zero-filled bit-fields**, `(struct Outer){.c = 'x'}`: the
zero step of `inner` (a structure) zeroes all its 16 bytes at offset 8
in one step (`Red.litZeroAgg`), its bit-fields `a` and `b` (sharing a
byte) with them, the writes in the footprint byte by byte, and `c`
before it kept. Here `inner` held GCC's `g1` bytes (`a` −1, `b` 7)
before, as on a re-evaluation: no initialiser can see one zeroed and the
other not (6.7.9p10, p21). -/
theorem lit_bf_nested_zero :
    ∃ m', Red (XB outerTy) (.op (litN #[.zero #[.member 2 1]]) outerTy [.val .void [], litOpen litName outerTy])
        (memO ([120, 0, 0, 0, 0, 0, 0, 0] ++ SemTestsBitfields.gccS1))
      (.op (litN ⟨[]⟩) outerTy [.val .void (byteWrites 0 8 16)]) m' ∧
      Mem.BFRead m' bfA 0 8 m' (.int 0) ∧ Mem.BFRead m' bfB 0 8 m' (.int 0) ∧
      (m'.blocks 0).map (·.contents 0) = some (.int 120) :=
  ⟨_, .litZeroAgg (n := 16) (off := 8) (sty := s1Ty) (b := 0) (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by decide) rfl slots_nil,
    bfRead_ints rfl rfl (by decide), bfRead_ints rfl rfl (by decide), rfl⟩

/-! ### Values -/

/-- **An indeterminate value is copied** into the field (`Red.litBFIndet`:
the frontend gives it without a conversion when it has the field's
declared type), the field taking a value of its width, here 0. -/
theorem lit_bf_indet_copied :
    ∃ m', Red (XV bfsTy) (.op (litN #[.store #[.member 5 0] one]) bfsTy [.val .void [], .val .undef []]) (memB [7])
      (.op (litN ⟨[]⟩) bfsTy [.val .void wA]) m' ∧ Mem.BFRead m' bfA 0 0 m' (.int 0) :=
  ⟨_, .litBFIndet (z := 0) rfl rfl rfl bfs_a rfl ⟨_, rfl, rfl, rfl, by decide⟩ (by decide)
      (.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl) slots_nil,
    bfRead_ints rfl rfl (by decide)⟩

/-- No step of a literal's store at `a` but the bit-field rules: `a` is
no subobject. -/
theorem bfs_a_sub : subobject (XV bfsTy).L.target ((XV bfsTy).L.comps (XV bfsTy).act.unit) ((XV bfsTy).L.enums (XV bfsTy).act.unit) bfsTy [.member 5 0] = none :=
  rfl

/-- A held value written by the bit-field rules, at `a`: no step from
`v` if `Red.litStoreBF` and `Red.litBFIndet` have none. -/
theorem bf_store_none (e : Ast.Expr) (v : Val) (m : Mem)
    (hs : ∀ b z m', v = .int z → BFInit m b 0 bfA → (bfFromFloat e = true → bfWrap bfA z = z) →
      m.BFWrite bfA b 0 z m' → False)
    (hi : bfIndetVal v = false) :
    ¬ ∃ r' m', Red (XV bfsTy) (.op (litN #[.store #[.member 5 0] e]) bfsTy [.val .void [], .val v []]) m r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift hl => simp [liftThrough, litN] at hl
  | @litPick x steps hs ty fp m lv path e off sty i _ _ hsl => rcases i with _ | _ | i <;> simp [litOpen] at hsl
  | @litPickBF x steps hs ty fp m lv path e off bf i _ _ hsl => rcases i with _ | _ | i <;> simp [litOpen] at hsl
  | litStore _ hl hst hsub =>
    rw [el_bfs] at hl; cases hl
    simp at hst; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hst
    exact bfNone hsub bfs_a_sub
  | litStoreBF _ hl hst hbf hin hf hw =>
    rw [el_bfs] at hl; cases hl
    simp at hst; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hst
    cases hbf.symm.trans bfs_a
    exact hs _ _ _ rfl hin hf hw
  | litBFIndet _ _ _ _ hv => rw [hi] at hv; cases hv
  | litZero _ _ hs => simp at hs
  | litZeroAgg _ _ hs => simp at hs
  | litString _ _ hs => simp at hs
  | litZeroBF _ _ hs => simp at hs
  | vmStride hk => simp [vmStride, litN] at hk

/-- **The missing value of a call is undefined** (6.9.1p12,
`RedUB.litStoreBFUB`): `Red.litStoreBF` writes an integer,
`Red.litBFIndet` an indeterminate value, and the held `.void` is
neither. -/
theorem lit_bf_void_ub :
    RedUB (XV bfsTy) (.op (litN #[.store #[.member 5 0] one]) bfsTy [.val .void [], .val .void []]) bfsMem ∧
      ¬ ∃ r' m', Red (XV bfsTy) (.op (litN #[.store #[.member 5 0] one]) bfsTy [.val .void [], .val .void []])
        bfsMem r' m' :=
  ⟨.litStoreBFUB rfl rfl rfl bfs_a (fun ⟨_, _, h, _⟩ => by cases h) (fun h => by cases h) slots_nil,
    (bf_store_none _ _ _ (fun _ _ _ h => by cases h) rfl)⟩

/-- A `double` converted to `int a:3`'s declared type (`bfFromFloat`). -/
def fltI : Ast.Expr := SemTestsBitfields.ex (.conv .assign
  (SemTestsBitfields.ex (.var (.local "x")) (.mk (.float .double) {} none)) false false []) intTy

/-- **A floating initialiser that does not fit the field is undefined**
(6.3.1.4p1, as `Step.initBFUB`): `(struct bfs){.a = 8.0}`, 8 not fitting
`int a:3`, has no write (`RedUB.litStoreBFUB`). -/
theorem lit_bf_float_ub :
    RedUB (XV bfsTy) (.op (litN #[.store #[.member 5 0] fltI]) bfsTy [.val .void [], .val (.int 8) []]) (memB []) ∧
      ¬ ∃ r' m', Red (XV bfsTy) (.op (litN #[.store #[.member 5 0] fltI]) bfsTy [.val .void [], .val (.int 8) []])
        (memB []) r' m' :=
  ⟨.litStoreBFUB rfl rfl rfl bfs_a
      (fun ⟨_, _, h, _, hf, _⟩ => by cases h; exact absurd (hf rfl) (by decide)) (fun h => by cases h) slots_nil,
    (bf_store_none _ _ _ (fun _ _ _ h _ hf _ => by cases h; exact absurd (hf rfl) (by decide)) rfl)⟩

/-- **A converted bit-field value is picked only first** (`convAtWrite`):
in `(struct bfs){.b = 1, .a = x}`, with `x` a `double`, the conversion of
`x` to `int a:3`'s declared type belongs to `a`'s write, after `b`'s, so
with no value held `x` is not evaluated first (`Red.litPickBF`; a store
to `a`, no subobject, is not `Red.litPick`'s either). -/
theorem lit_bf_conv_waits (fp : Footprint) :
    ¬ Red (XV bfsTy) (.op (litN #[.store #[.member 5 1] one, .store #[.member 5 0] fltI]) bfsTy [.val .void fp, o, o])
        bfsMem
      (.op (litN #[.store #[.member 5 1] one, .store #[.member 5 0] fltI]) bfsTy
        [.seqd (litN ⟨[.store #[.member 5 0] fltI]⟩) bfsTy fp.settle (.src fltI), o, o]) bfsMem := by
  intro h
  cases h with
  | @litPick x steps hs ty fp m lv path e off sty i hlv hst =>
    have hsub : subobject (XV bfsTy).L.target ((XV bfsTy).L.comps (XV bfsTy).act.unit) ((XV bfsTy).L.enums (XV bfsTy).act.unit) lv.type
        [.member 5 0] = some (off, sty) := by assumption
    cases hlv
    exact bfNone hsub bfs_a_sub
  | @litPickBF x steps hs ty fp m lv path e off bf i _ hst =>
    rcases i with _ | _ | i <;> simp at hst
    have hc : convAtWrite fltI = true → 1 = 0 := by assumption
    exact nomatch hc rfl

/-- **A floating initialiser that fits the field is stored**: `(struct
bfs){.a = 3.75}`, converted (truncated, 6.3.1.4p1) to 3, which fits `int
a:3`, stores 3. -/
theorem lit_bf_float_fits :
    ∃ m', Red (XV bfsTy) (.op (litN #[.store #[.member 5 0] fltI]) bfsTy [.val .void [], .val (.int 3) []]) (memB [])
      (.op (litN ⟨[]⟩) bfsTy [.val .void wA]) m' ∧ Mem.BFRead m' bfA 0 0 m' (.int 3) :=
  ⟨_, .litStoreBF (z := 3) rfl rfl rfl bfs_a ⟨_, rfl, rfl, rfl, by decide⟩ (by decide)
      (.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl) slots_nil,
    bfRead_ints rfl rfl (by decide)⟩

/-- **The footprints of the steps taken and of the value are kept**: the
evaluation of `(struct bfs){.a = i++}`'s store keeps the footprint
before it (here a settled read of `i`) and adds the value's (the write
of `i++`, which stays unsettled, so it still conflicts with an
unsequenced read of `i` beside the literal, 6.5p2), and its write adds
the field's. -/
def fpI : Footprint := [⟨false, 1, 0, 4, true, false, false, .plain⟩]
def fpInc : Footprint := [⟨false, 1, 0, 4, false, false, false, .plain⟩, ⟨true, 1, 0, 4, false, false, false, .plain⟩]

theorem lit_bf_store_keeps_fp :
    Red (XV bfsTy) (.seqd (litN ⟨[.store #[.member 5 0] one]⟩) bfsTy fpI (.val (.int 0) fpInc)) (memB [])
      (.op (litN ⟨[.store #[.member 5 0] one]⟩) bfsTy [.val (.int 0) (fpI ++ fpInc)]) (memB []) ∧
    ∃ m', Red (XV bfsTy) (.op (litN #[.store #[.member 5 0] one]) bfsTy [.val .void (fpI ++ fpInc), .val (.int 0) []])
      (memB []) (.op (litN ⟨[]⟩) bfsTy [.val .void (fpI ++ fpInc ++ wA)]) m' :=
  ⟨.litEval, _, .litStoreBF (z := 0) rfl rfl rfl bfs_a ⟨_, rfl, rfl, rfl, by decide⟩ (by decide)
      (.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl) slots_nil⟩

/-- **An integer initialiser is reduced modulo `2 ^ width`** (GCC's
choice for a signed field, 6.3.1.3p3): `(struct bfs){.a = 8}` stores 0. -/
theorem lit_bf_int_wraps :
    ∃ m', Red (XV bfsTy) (.op (litN #[.store #[.member 5 0] one]) bfsTy [.val .void [], .val (.int 8) []]) (memB [])
      (.op (litN ⟨[]⟩) bfsTy [.val .void wA]) m' ∧ Mem.BFRead m' bfA 0 0 m' (.int 0) :=
  ⟨_, .litStoreBF (z := 8) rfl rfl rfl bfs_a ⟨_, rfl, rfl, rfl, by decide⟩ (by decide)
      (.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl) slots_nil,
    bfRead_ints rfl rfl (by decide)⟩

/-- A 2-byte block of the literal: room for `a`'s byte, not for its
4-byte unit. -/
def memSmall : Mem := SemTests.mem1 (SemTests.blk0 (SemTestsCompLit.LV.declTy 0 bfsTy) 2 4 (.object true) .unit none false)

theorem noBFInit_small (b : BlockId) : ¬ BFInit memSmall b 0 bfA := by
  rintro ⟨blk, hb, -, -, hle⟩
  by_cases h : b = 0
  · subst h; simp only [memSmall, SemTests.mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
    simp [SemTests.blk0, bfA] at hle
  · simp [memSmall, SemTests.mem1, h] at hb

/-- **A store whose unit is beyond the object is undefined** (`BFInit`,
as `Step.initBFUB`; `RedUB.litStoreBFUB`): no write. The frontend's
layouts never give it. -/
theorem lit_bf_store_bounds_ub :
    RedUB (XV bfsTy) (.op (litN #[.store #[.member 5 0] one]) bfsTy [.val .void [], .val (.int 1) []]) memSmall ∧
      ¬ ∃ r' m', Red (XV bfsTy) (.op (litN #[.store #[.member 5 0] one]) bfsTy [.val .void [], .val (.int 1) []])
        memSmall r' m' :=
  ⟨.litStoreBFUB rfl rfl rfl bfs_a (fun ⟨_, _, _, hin, _⟩ => noBFInit_small 0 hin) (fun h => by cases h) slots_nil,
    (bf_store_none _ _ _ (fun b _ _ _ hin _ _ => noBFInit_small b hin) rfl)⟩

/-- **A zero step whose unit is beyond the object is stuck**, as
`Step.initZeroBF` is: not in the slice, and no step. -/
theorem lit_bf_zero_bounds_stuck :
    ¬ RedInSlice T #[] (.op (litN #[.zero #[.member 5 0]]) bfsTy [.val .void [], o]) ∧
      ¬ ∃ r' m', Red (XV bfsTy) (.op (litN #[.zero #[.member 5 0]]) bfsTy [.val .void [], o]) memSmall r' m' := by
  refine ⟨by simp [RedInSlice, NodeInSlice, litN], ?_⟩
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift hl => simp [liftThrough, litN] at hl
  | @litPick x steps hs ty fp m lv path e off sty i _ hst => rcases i with _ | i <;> simp at hst
  | @litPickBF x steps hs ty fp m lv path e off bf i _ hst => rcases i with _ | i <;> simp at hst
  | litZero _ hl hs hsub =>
    rw [el_bfs] at hl; cases hl
    simp at hs; obtain ⟨rfl, rfl⟩ := hs
    exact bfNone hsub bfs_a_sub
  | litZeroAgg _ hl hs hsub =>
    rw [el_bfs] at hl; cases hl
    simp at hs; obtain ⟨rfl, rfl⟩ := hs
    exact bfNone hsub bfs_a_sub
  | litString _ _ hs => simp at hs
  | litZeroBF _ hl hs hbf hin =>
    rw [el_bfs] at hl; cases hl
    simp at hs; obtain ⟨rfl, rfl⟩ := hs
    cases hbf.symm.trans bfs_a
    exact noBFInit_small _ hin

/-- **`RedUB.litZeroBFUB`'s witness**, in `SemTestsBitfields.memFr`
(restriction 1 (b), issue #309). -/
theorem lit_bf_zero_place_ub : RedUB (XV bfsTy) (.op (litN stB) bfsTy [.val .void [], o, o]) SemTestsBitfields.memFr :=
  .litZeroBFUB rfl rfl rfl bfs_a ⟨_, rfl, rfl, rfl, by decide⟩ SemTestsBitfields.memFr_frags
    SemTestsBitfields.memFr_no_bfwrite (slots_open slots_nil)

/-- **No `RedUB` of the literal in `memB [7]`** (see `RedUB.litZeroBFUB`,
`lit_bf_zero_runs`). -/
theorem lit_bf_zero_not_ub : ¬ RedUB (XV bfsTy) (.op (litN stB) bfsTy [.val .void [], o, o]) (memB [7]) := by
  intro h
  cases h with
  | litZeroBFUB hl hlv hs hbf _ _ hn _ =>
    rw [el_bfs] at hlv; cases hlv
    simp [stB] at hs; obtain ⟨rfl, rfl⟩ := hs
    cases hbf.symm.trans bfs_a
    cases hl.symm.trans (rfl : (XV bfsTy).act.locals litName = some 0)
    exact hn ⟨_, .mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl⟩
  | _ => first
    | (cases ‹BFRedex _ _ (.op (litN stB) bfsTy [.val .void [], o, o])›; done)
    | simp_all [RedInSlice, NodeInSlice, litN, NullptrRedex, accessed]

/-- **No `RedUB` of the literal in `SemTestsBitfields.memOob`** (see
`RedUB.litZeroBFUB`; mutant `rf-litzerobf-inblock`). -/
theorem lit_bf_zero_oob_not_ub :
    ¬ RedUB (XV bfsTy) (.op (litN stB) bfsTy [.val .void [], o, o]) SemTestsBitfields.memOob := by
  intro h
  cases h with
  | litZeroBFUB hl hlv hs hbf _ hfr _ _ =>
    rw [el_bfs] at hlv; cases hlv
    simp [stB] at hs; obtain ⟨rfl, rfl⟩ := hs
    cases hbf.symm.trans bfs_a
    cases hl.symm.trans (rfl : (XV bfsTy).act.locals litName = some 0)
    exact SemTestsBitfields.memOob_frags (hfr _ rfl)
  | _ => first
    | (cases ‹BFRedex _ _ (.op (litN stB) bfsTy [.val .void [], o, o])›; done)
    | simp_all [RedInSlice, NodeInSlice, litN, NullptrRedex, accessed]

/-! ### Outside the domain, and sequencing -/

/-- `struct S1` with a `volatile` bit-field `a` (`SemTestsBitfields.s1Vol`). -/
def s1VolTy : QualType := .mk (.composite 1) {} none

/-- **A volatile bit-field's store is never picked** (`bfSubobject` gives
none for it; its write would be a volatile access, *Volatile accesses*),
and the node is not in the slice: stuck, not undefined. (Such a literal
has no start either, `VolPart`.) -/
theorem lit_bf_volatile_stuck (e : Ast.Expr) (m : Mem) :
    ¬ RedInSlice T #[] (.op (litN #[.store #[.member 1 0] e]) s1VolTy [.val .void [], litOpen litName s1VolTy]) ∧
      ¬ ∃ r' m', Red (XB s1VolTy) (.op (litN #[.store #[.member 1 0] e]) s1VolTy
        [.val .void [], litOpen litName s1VolTy]) m r' m' := by
  refine ⟨by simp [RedInSlice, NodeInSlice, litN], ?_⟩
  rintro ⟨r', m', h⟩
  have el : (XB s1VolTy).act.localVar litName = some (lvOf s1VolTy) := rfl
  cases h with
  | pendLift hl => simp [liftThrough, litN] at hl
  | @litPick x steps hs ty fp m lv path e' off sty i hl hst _ _ hsub =>
    rw [el] at hl; cases hl
    rcases i with _ | i <;> simp at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact bfNone hsub rfl
  | @litPickBF x steps hs ty fp m lv path e' off bf i hl hst _ hbf =>
    rw [el] at hl; cases hl
    rcases i with _ | i <;> simp at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact bfNone hbf rfl
  | litZero _ _ hs => simp at hs
  | litZeroAgg _ _ hs => simp at hs
  | litString _ _ hs => simp at hs
  | litZeroBF _ _ hs => simp at hs

/-- **The initialisation's writes are settled**: they do not clash with
an update of the literal's own field (`BFClash` looks at unsettled
writes), so `++((struct bfs){.a = 1}).a` is defined, and, as
footprints, they still conflict with a read of the field (`Conflict`
counts settled accesses, 6.5p2); the conflict on a re-evaluation is
`lit_bf_reeval_alias_ub`'s. -/
theorem lit_bf_settled :
    ¬ BFClash wA bfA 0 0 ∧ Conflict wA (bfFoot bfA false 0 0) := by
  decide

/-! ### A bit-field that fills its object -/

/-- `struct F { unsigned a : 32; }`: the field fills the 4 bytes. -/
def bfF32 : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 0, width := 32, «signed» := false }

def fComp : Composite :=
  { tag := some "F", isUnion := false,
    members := #[{ name := some "a", type := uintTy, offset := 0, bitField := some bfF32, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

/-- `struct G { char c; struct F f; }`: `f` at offset 4, after 3 bytes of
padding. -/
def gComp : Composite :=
  { tag := some "G", isUnion := false,
    members := #[{ name := some "c", type := SemTestsBitfields.charTy, offset := 0, align := 1 },
      { name := some "f", type := .mk (.composite 0) {} none, offset := 4, align := 4 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }

/-- `struct H { int x; unsigned a : 3; }`: `a` in the unit at offset 4. -/
def bfH : BitFieldLayout := { unitOffset := 4, unitSize := 4, bitPos := 0, width := 3, «signed» := false }

def hComp : Composite :=
  { tag := some "H", isUnion := false,
    members := #[{ name := some "x", type := intTy, offset := 0, align := 4 },
      { name := some "a", type := uintTy, offset := 4, bitField := some bfH, align := 4 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }

/-- `struct M { unsigned : 4, a : 16; }` reduced to `a`: 16 bits from
bit 4 of a 4-byte unit, so it holds bytes 0 to 2 and fills only byte 1. -/
def bfM : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 4, width := 16, «signed» := false }

def mComp : Composite :=
  { tag := some "M", isUnion := false,
    members := #[{ name := some "a", type := uintTy, offset := 0, bitField := some bfM, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def PF : Program := { SemTestsBitfields.P with composites := #[fComp, gComp, hComp, mComp] }
def LF : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [PF] }
def XF : Ctx := { L := LF, act := actOf (.mk (.composite 0) {} none) }
def fTy : QualType := .mk (.composite 0) {} none

/-- **The bytes a bit-field fills are covered by its step** (`stepsCover`),
so the start does not zero them; a byte the field holds only some bits of
is not: `struct F`'s 4 bytes are covered by its store, so are those of
`f` in `(struct G){.c = 1, .f.a = 1}` at offset 4 (not the padding before
it), and of `struct bfs`'s literal `(struct bfs){.a = 1}` only `b`'s
bytes. -/
theorem lit_bf_cover :
    (List.range 4).map (stepsCover T #[fComp] #[] fTy [.store #[.member 0 0] one]) = [true, true, true, true] ∧
      (List.range 8).map (stepsCover T #[fComp, gComp] #[] (.mk (.composite 1) {} none)
        [.store #[.member 1 0] one, .store #[.member 1 1, .member 0 0] one]) =
        [true, false, false, false, true, true, true, true] ∧
      (List.range 8).map (stepsCover (XV bfsTy).L.target ((XV bfsTy).L.comps (XV bfsTy).act.unit) ((XV bfsTy).L.enums (XV bfsTy).act.unit) bfsTy stA.toList) =
        [false, false, false, false, true, true, true, true] := by
  decide

theorem noVol_f : ¬ VolPart (XF.L.comps XF.act.unit) fTy := by
  intro h
  cases h with
  | qual h => cases h
  | member hm hv =>
    rename_i i mb
    rcases i with _ | i
    · cases hm; cases hv with | qual h => cases h
    · cases hm

theorem noConst_f : ¬ ConstPart (XF.L.comps XF.act.unit) fTy := by
  intro h
  cases h with
  | qual h => cases h
  | member hm hv =>
    rename_i i mb
    rcases i with _ | i
    · cases hm; cases hv with | qual h => cases h
    · cases hm

theorem noFlex_f : ¬ FlexPart (XF.L.comps XF.act.unit) fTy := by
  intro h
  cases h with
  | here hd hf => cases hd; cases hf
  | member hm hv =>
    rename_i i mb
    rcases i with _ | i
    · cases hm; cases hv
    · cases hm

theorem noMis_f : ¬ MisalignedPart XF.L.target (XF.L.comps XF.act.unit) (XF.L.enums XF.act.unit) fTy := by
  intro h
  cases h with
  | @here _ _ _ d i mb al hd hm hbf =>
    have e : (XF.L.comps XF.act.unit)[0]? = some fComp := rfl
    rw [e] at hd; cases hd
    rcases i with _ | i
    · simp [fComp] at hm; subst hm; cases hbf
    · simp [fComp] at hm
  | member hm hv =>
    rename_i i mb
    rcases i with _ | i
    · cases hm; cases hv
    · cases hm

/-- **A literal evaluated again whose one bit-field store fills it
starts** (C17 6.5.2.5p15, as `while (((struct F){.a = ++n}).a < 2)`)
over the earlier instance's bytes (`SemTestsCompLit.oldMem`, every byte
1), keeping them (the field is not cleared before its initialiser is
evaluated), and the store writes the new value, 2. -/
theorem lit_bf_reeval_full :
    Red XF (litSrc fTy #[.store #[.member 0 0] one]) (oldMem fTy 4 LF)
        (.op (litN #[.store #[.member 0 0] one]) fTy [.val .void [], litOpen litName fTy])
        ((oldMem fTy 4 LF).update 0 (Mem.setBytes (litBlk fTy 4 (fun _ => .int 1) true LF) 0
          (List.replicate 4 (.int 1)))) ∧
    ∃ m', Red XF (.op (litN #[.store #[.member 0 0] one]) fTy [.val .void [], .val (.int 2) []]) (oldMem fTy 4 LF)
        (.op (litN ⟨[]⟩) fTy [.val .void (bfInitFoot bfF32 0 0)]) m' ∧ Mem.BFRead m' bfF32 0 0 m' (.int 2) := by
  refine ⟨?_, _, .litStoreBF (z := 2) rfl rfl rfl rfl ⟨_, rfl, rfl, rfl, by decide⟩ (by decide)
      (.mk (fill := [0, 0, 0, 0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl) slots_nil, bfRead_ints rfl rfl (by decide)⟩
  have h := Red.litStartAgg (X := XF) (x := litName) (steps := #[.store #[.member 0 0] one]) (ty := fTy)
    (cat := .lvalue) (loc := default) (m := oldMem fTy 4 LF) (b := 0) (lv := lvOf fTy) (n := 4)
    (blk := litBlk fTy 4 (fun _ => .int 1) true LF) rfl rfl rfl noVol_f (.inr noConst_f) rfl rfl rfl (by decide)
    noMis_f (SemTestsCompLit.noRange1 _ fun _ _ h => by cases h; intro _ _ _ _ _ h; cases h) noFlex_f
  have e : ((List.range 4).map fun j =>
      if stepsCover XF.L.target (XF.L.comps XF.act.unit) (XF.L.enums XF.act.unit) (lvOf fTy).type [.store #[.member 0 0] one] j ||
        (litBlk fTy 4 (fun _ => .int 1) true LF).contents j != .undef then
        (litBlk fTy 4 (fun _ => .int 1) true LF).contents j else .int 0) = List.replicate 4 (.int 1) := by
    decide
  rw [e] at h
  exact h

/-- **A character read of the field's byte does not conflict with its
initialisation**: `(p ? *(unsigned char *)p : 0) + (q = &(struct
F){++n})->a`, evaluated again with `p` pointing to the earlier instance
(`bfInitFoot`): a model choice, more defined than C. The `struct F` case
(`bfF32`, a field that fills its bytes) is a reachable re-evaluation
(`lit_bf_reeval_full`); the `bfA` conjunct, a field that shares its byte,
checks the footprint alone, since with the earlier contents intact
`Red.litStartAgg` asks one step covering the whole object (`oneStep`,
`stepsCover`), which such a field does not give (docs/C-SEMANTICS.md, *Known imprecisions*,
*Character accesses to a bit-field's bytes*). A read of the field does
conflict (`lit_bf_reeval_alias_ub`). -/
theorem lit_bf_full_byte_char_defined :
    ¬ Conflict (bfInitFoot bfF32 0 0) [⟨false, 0, 0, 1, false, false, true, .plain⟩] ∧
      ¬ Conflict (bfInitFoot bfA 0 0) [⟨false, 0, 0, 1, false, false, true, .plain⟩] ∧
      Conflict (bfInitFoot bfF32 0 0) (bfFoot bfF32 false 0 0) := by
  decide

/-! ### Floating initialisers at the frontend boundary -/

/-- The store expression of the one literal of `f`, at member 0. -/
def litStoreAt0 (src : String) : Except String Ast.Expr :=
  match SemTestsCompLitFrontend.bodyOf src with
  | .error e => .error e
  | .ok b => match SemTestsCompLitFrontend.stmtLitSteps b with
    | [steps] => match steps.toList.find? (fun | .store #[.member _ 0] _ => true | _ => false) with
      | some (.store _ e) => .ok e
      | _ => .error "no store at member 0"
    | ls => .error s!"{ls.length} literals"

/-- **The frontend marks a floating initialiser of a bit-field**: in
`(struct s){.a = 8.0}` the store's value is the implicit conversion of a
`double` to the field's type, which `bfFromFloat` recognises (so a value
that does not fit is undefined, `lit_bf_float_ub`); in `(struct s){.a =
(int)8.0}` the cast converts first, as written, and the value is an
`int`, reduced as an integer. -/
theorem frontend_lit_bf_float : True := by
  run_tac do
    for (src, want) in [("struct s { int a : 3; int b; }; int f(void) { struct s *p = &(struct s){.a = 8.0}; return 0; }", true),
        ("struct s { int a : 3; int b; }; int f(void) { struct s *p = &(struct s){.a = (int)8.0}; return 0; }", false)] do
      match litStoreAt0 src with
      | .error e => throwError m!"{src}: {e}"
      | .ok e => unless bfFromFloat e == want do throwError m!"{src}: bfFromFloat is {bfFromFloat e}"
  trivial

/-- **A union literal's steps are its initialised member's, recursively**:
for `union U { struct T { int a : 3; int b; } items[2]; long l; }`,
`(union U){.items[1].a = 1}` has steps only under `items` (none for
`l`): `items[0]` is zeroed, and the store of `a` is at element 1's path,
next to the zero step of its `b` (6.7.9p21). -/
theorem frontend_lit_bf_union_array : True := by
  run_tac do
    let src := "union U { struct T { int a : 3; int b; } items[2]; long l; }; " ++
      "int f(void) { union U *p = &(union U){.items[1].a = 1}; return 0; }"
    let some p := (SemTestsCompLitFrontend.parse src).toOption | throwError m!"rejected"
    let some u := p.composites.findIdx? (·.tag == some "U") | throwError m!"no union U"
    let some t := p.composites.findIdx? (·.tag == some "T") | throwError m!"no struct T"
    match SemTestsCompLitFrontend.bodyOf src with
    | .error e => throwError m!"{e}"
    | .ok b => match SemTestsCompLitFrontend.stmtLitSteps b with
      | [steps] =>
        let paths := steps.toList.map fun | .store p _ => (true, p) | .zero p => (false, p) | .string p _ _ => (false, p)
        unless paths.all (fun (_, p) => p[0]? == some (.member u 0)) do throwError m!"a step outside items: {repr paths}"
        unless paths.contains (true, #[.member u 0, .element 1, .member t 0]) do throwError m!"no store at items[1].a: {repr paths}"
        unless paths.any (fun (s, p) => !s && p.toList.take 2 == [.member u 0, .element 0]) do
          throwError m!"items[0] not zeroed: {repr paths}"
        unless paths.contains (false, #[.member u 0, .element 1, .member t 1]) do
          throwError m!"items[1].b not zeroed: {repr paths}"
      | ls => throwError m!"{ls.length} literals"
  trivial

/-! ### Picking the bit-field after a literal's start -/

def hTy : QualType := .mk (.composite 2) {} none
def XH : Ctx := { L := LF, act := actOf hTy }

theorem noVol_h : ¬ VolPart (XH.L.comps XH.act.unit) hTy := by
  intro h
  cases h with
  | qual h => cases h
  | member hm hv =>
    rename_i i mb
    rcases i with _ | _ | i
    · cases hm; exact SemTestsCompLit.noVol_int _ hv
    · cases hm; cases hv with | qual h => cases h
    · cases hm

theorem noConst_h : ¬ ConstPart (XH.L.comps XH.act.unit) hTy := by
  intro h
  cases h with
  | qual h => cases h
  | member hm hv =>
    rename_i i mb
    rcases i with _ | _ | i
    · cases hm; cases hv with | qual h => cases h
    · cases hm; cases hv with | qual h => cases h
    · cases hm

theorem noFlex_h : ¬ FlexPart (XH.L.comps XH.act.unit) hTy := by
  intro h
  cases h with
  | here hd hf => cases hd; cases hf
  | member hm hv =>
    rename_i i mb
    rcases i with _ | _ | i
    · cases hm; cases hv
    · cases hm; cases hv
    · cases hm

theorem noMis_h : ¬ MisalignedPart XH.L.target (XH.L.comps XH.act.unit) (XH.L.enums XH.act.unit) hTy := by
  intro h
  cases h with
  | @here _ _ _ d i mb al hd hm hbf hal hne =>
    have e : (XH.L.comps XH.act.unit)[2]? = some hComp := rfl
    rw [e] at hd; cases hd
    rcases i with _ | _ | i
    · simp [hComp] at hm; subst hm
      have e2 : objAlign XH.L.target (XH.L.comps XH.act.unit) (XH.L.enums XH.act.unit) intTy.ty = some 4 := rfl
      rw [e2] at hal; cases hal
      revert hne; decide
    · simp [hComp] at hm; subst hm; cases hbf
    · simp [hComp] at hm
  | member hm hv =>
    rename_i i mb
    rcases i with _ | _ | i
    · cases hm; cases hv
    · cases hm; cases hv
    · cases hm

def two : Ast.Expr := SemTests.ex (.intConst 2)
def stH : Array InitStep := #[.store #[.member 2 0] SemTestsCompLit.seven, .store #[.member 2 1] two]

/-- **A reachable literal's bit-field store is picked before an earlier
member's** (6.7.9p23): `(struct H){.x = 7, .a = 2}`, its steps in the
frontend's layout order, `x` then `a`, with distinct values, starts and
then evaluates the store of `a` first, `x`'s left pending. -/
theorem lit_bf_pick_after_start :
    ∃ m₁, Red XH (litSrc hTy stH) (litMem hTy 8 true LF)
        (.op (litN stH) hTy [.val .void [], litOpen litName hTy, litOpen litName hTy]) m₁ ∧
      Red XH (.op (litN stH) hTy [.val .void [], litOpen litName hTy, litOpen litName hTy]) m₁
        (.op (litN stH) hTy
          [.seqd (litN ⟨[.store #[.member 2 1] two]⟩) hTy [] (.src two), litOpen litName hTy, litOpen litName hTy]) m₁ :=
  ⟨_, .litStartAgg (n := 8) (blk := litBlk hTy 8 (fun _ => .undef) true LF) rfl rfl rfl noVol_h
      (.inr noConst_h) rfl rfl rfl (by decide) noMis_h
      (noRange2 _ _ fun st hst p e h => by rcases hst with rfl | rfl <;> cases h <;> intro _ _ _ _ _ h <;> cases h)
      noFlex_h,
    .litPickBF (i := 1) rfl rfl rfl rfl (slots_open (slots_open slots_nil)) (by decide)⟩

/-- **A field with bytes it fills and bytes it shares**, `struct M`'s
`a`: only byte 1 is covered by its step (`stepsCover`); a character
read of any of its bytes does not conflict with its initialisation
(`bfInitFoot`, the model choice of `lit_bf_full_byte_char_defined`). -/
theorem lit_bf_mixed_bytes :
    (List.range 4).map (stepsCover T #[fComp, gComp, hComp, mComp] #[] (.mk (.composite 3) {} none)
        [.store #[.member 3 0] one]) = [false, true, false, false] ∧
      ¬ Conflict (bfInitFoot bfM 0 0) [⟨false, 0, 1, 1, false, false, true, .plain⟩] ∧
      ¬ Conflict (bfInitFoot bfM 0 0) [⟨false, 0, 0, 1, false, false, true, .plain⟩] ∧
      ¬ Conflict (bfInitFoot bfM 0 0) [⟨false, 0, 2, 1, false, false, true, .plain⟩] := by
  decide

/-- **On a re-evaluation, a read of the field through the earlier
instance is undefined** (6.5p2): `p->a + ((struct F){.a = ++n}).a`'s
shape, with `p` pointing to block 0, once
the literal has been initialised again (`lit_bf_reeval_full`) and
designates its object with its initialisation's footprint: the
operands conflict, so the step is to undefined behaviour
(`Step.exprConflictUB`). -/
theorem lit_bf_reeval_alias_ub (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame)
    (m : Mem) :
    Step XF.L E log (.expr (.op SemTests.plusNode intTy [.op (litN ⟨[]⟩) fTy [.val .void (bfInitFoot bfF32 0 0)],
        .val (.int 0) (bfFoot bfF32 false 0 0)]) c k XF.act stk m) none .wrong :=
  .exprConflictUB ⟨_, _, _, .val .void [], .val .void [], .here, 0, 1, _, _, by decide, rfl, rfl, by decide⟩

end VerifiedCC.C.SemTestsCompLitBF
