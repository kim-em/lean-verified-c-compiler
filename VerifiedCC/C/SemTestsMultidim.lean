/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsR3
import LeanCFrontend.Frontend
import Lean.Elab.Tactic

/-!
# Semantics tests of arrays of arrays

Arrays whose elements are arrays, to any depth (C11 6.7.6.2p3,
6.5.2.1p3; docs/C-SEMANTICS.md, *Arrays of arrays*): their sizes and
alignments (`objSize`, `objAlign`), the layout extent of an array type
(`arrayExtent`) and the bytes a row's decay checks (`decayExtent`: none
for these types, only the alignment), the paths of initialisers into them (`subobject`),
`const` at any depth (`constObj`) and the zeroing of arrays of arrays of
structures (`holdsComp`); entering the block of a local `int a[2][3]`
(`block_enters`); indexing, row decay, pointer arithmetic and
subtraction on row pointers, with each undefined case; the model's
choice of the whole object as the bound of `a[0] + j`
(`row_overrun_whole_object`); and, at the frontend boundary, the nodes
the frontend gives for indexing and `sizeof` (`frontend_index`), the
paths of nested initialisers with designators (`frontend_init_paths`) and
the sizes and bytes of static arrays of arrays (`frontend_static`). The
driver's link check of such globals is in `tests/lean/DriverTests.lean`
(`link_check_multidim`). The intake admits arrays of arrays of the
slice's integer and pointer types since aggregates PR C
(`Slice.QualType.object?`, tests/lean/MultidimTests.lean), and still
refuses an automatic initialisation step whose path meets one
(`Slice.rowsOnPath`).
-/

namespace VerifiedCC.C.SemTestsMultidim

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1

-- The trace before a step: the tests hold after any.
variable (log : List Event)

/-! ### Types: `int a[2][3]` and its rows -/

/-- `int [3]`, a row. -/
def row3 : QualType := .mk (.array intTy (.fixed 3)) {} none
/-- `int [2][3]`: an array of two rows (C11 6.7.6.2p3, 6.5.2.1p4). -/
def mat : QualType := .mk (.array row3 (.fixed 2)) {} none
/-- `int [2][2][2]`. -/
def cube : QualType :=
  .mk (.array (.mk (.array (.mk (.array intTy (.fixed 2)) {} none) (.fixed 2)) {} none) (.fixed 2)) {} none
def longTy : QualType := .mk (.int .long) {} none
/-- `long [2][3]`. -/
def lmat : QualType := .mk (.array (.mk (.array longTy (.fixed 3)) {} none) (.fixed 2)) {} none
/-- `int (*)[3]`, the type `a` decays to. -/
def rowPtrTy : QualType := .mk (.pointer row3) {} none
/-- `const int [2][3]`: the frontend keeps the qualifier on `int`. -/
def cmat : QualType :=
  .mk (.array (.mk (.array (.mk (.int .int) { const := true } none) (.fixed 3)) {} none) (.fixed 2)) {} none
/-- `int [][3]`, an incomplete array of rows. -/
def incMat : QualType := .mk (.array row3 .incomplete) {} none
/-- `int [2][]`: not an object type (C11 6.7.6.2p1: the element type must be complete). -/
def badMat : QualType := .mk (.array (.mk (.array intTy .incomplete) {} none) (.fixed 2)) {} none

/-- `struct S { char c; int x; }`, entry 0 of the table `cs`. -/
def charTy : QualType := .mk (.int .char) {} none
def sComp : Composite :=
  { (default : Composite) with
    members := #[{ name := some "c", type := charTy, offset := 0, align := 1 },
      { name := some "x", type := intTy, offset := 4, align := 4 }],
    size := 8, align := 4, complete := true }
def cs : Array Composite := #[sComp]
/-- `struct S [2][2]`. -/
def smat : QualType :=
  .mk (.array (.mk (.array (.mk (.composite 0) {} none) (.fixed 2)) {} none) (.fixed 2)) {} none

/-- **Sizes and alignments through every dimension** (C11 6.2.5p20,
6.5.3.4p6; System V AMD64 ABI §3.1.2: an array has its element's
alignment): `int [2][3]` is 24 bytes aligned to 4, `int [2][2][2]` 32,
`long [2][3]` 48 aligned to 8, `struct S [2][2]` 32 aligned to 4. An
array of rows of unknown length (`int [2][]`) and an incomplete array of
rows have no size. -/
theorem layout :
    objSize T #[] #[] mat.ty = some 24 ∧ objAlign T #[] #[] mat.ty = some 4 ∧ objSize T #[] #[] row3.ty = some 12 ∧
      objSize T #[] #[] cube.ty = some 32 ∧ objAlign T #[] #[] cube.ty = some 4 ∧
      objSize T #[] #[] lmat.ty = some 48 ∧ objAlign T #[] #[] lmat.ty = some 8 ∧
      objSize T cs #[] smat.ty = some 32 ∧ objAlign T cs #[] smat.ty = some 4 ∧
      objSize T #[] #[] incMat.ty = none ∧ objSize T #[] #[] badMat.ty = none ∧ objAlign T #[] #[] badMat.ty = none := by
  decide

/-- **The extent `arrayExtent` gives an array type**: the whole of `int
[2][3]`, one row of `int [3]` (`a[i]`), and one row for an array of rows
of unknown length (`int (*p)[][3]`). A decay asks this size only for a
type with a run-time length (`decayExtent`); for these types it asks no
bytes, only the alignment (`row_decay_one_past`, `flex_row_decay`). -/
theorem extent :
    arrayExtent T default mat.ty = (24, 4) ∧ arrayExtent T default row3.ty = (12, 4) ∧
      arrayExtent T default incMat.ty = (12, 4) ∧
      arrayExtent T { (default : Program) with composites := cs } smat.ty = (32, 4) := by
  decide

/-- **Subobjects through arrays of arrays** (C11 6.5.2.1p3: `a[i][j]` is
element `j` of row `i`, `3 * i + j` elements in): the path `[1][2]` of
`int a[2][3]` is the `int` at 20, `[1]` the row at 12; `[0][3]` and `[2]`
name nothing. The path `[1][1][0]` of `int [2][2][2]` is at 24, and
`[1][0].x` of `struct S [2][2]` at 20. -/
theorem paths :
    subobject T #[] #[] mat [.element 1, .element 2] = some (20, intTy) ∧
      subobject T #[] #[] mat [.element 1] = some (12, row3) ∧
      subobject T #[] #[] mat [.element 0, .element 3] = none ∧ subobject T #[] #[] mat [.element 2] = none ∧
      subobject T #[] #[] mat [.element 1, .element 2, .element 0] = none ∧
      subobject T #[] #[] cube [.element 1, .element 1, .element 0] = some (24, intTy) ∧
      subobject T cs #[] smat [.element 1, .element 0, .member 0 1] = some (20, intTy) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`const` at any depth** (C11 6.7.3p9: an array's qualifiers are its
elements'): an object of `const int [2][3]` is `const` (`constObj`), so a
contract sees its block, of kind `object true`, read-only (`Block.shKind`);
one of `int [2][3]` is not. -/
theorem const_any_depth :
    constObj cmat = true ∧ (blk0 (fixTy cmat) 24 4 (.object true) .unit none false).shKind = .object false .unit ∧
      constObj mat = false ∧ (blk0 (fixTy mat) 24 4 (.object true) .unit none false).shKind = .object true .unit := by
  decide

/-- An array of arrays of structures is zeroed whole before its
initialiser runs (`holdsComp`, `Step.initAgg`), as a one-dimensional one
is; an array of arrays of `int` is not. -/
theorem holdsComp_any_depth : holdsComp smat.ty = true ∧ holdsComp mat.ty = false := by decide

/-- A unit whose composite table is `cs`, an activation with a local
`struct S s[2][2]` in block 0, and its 32-byte block, every byte 7. -/
def PS : Program :=
  { target := "x86_64-linux", composites := cs, enums := #[], strings := #[], globals := #[], functions := #[] }
def LS : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [PS] }
def sLv : LocalVar := { name := "s", type := smat, align := 4, loc := default }
def sAct : Act :=
  { unit := 0, fn := default, body := { params := #[], locals := #[sLv], body := .null },
    locals := fun x => if x = "s" then some 0 else none, va := none }
def sMem : Mem := mem1 (blk0 (LS.declTy 0 smat) 32 16 (.object true) .unit none false (.int 7))

/-- **`struct S s[2][2] = ...;` first zeroes all 32 bytes**, both rows
(`Step.initAgg`, with the whole matrix's `objSize`), before any of its
steps (none of them a single expression for the whole matrix,
`wholeInit`): that step is taken (`init_agg_steps`), and it is the only
one. -/
theorem init_agg_steps (E : EnvSpec) (steps : Array InitStep) (hw : wholeInit steps = false) (k : Cont) (stk : List Frame) :
    Step LS E log (.stmt (.init "s" steps) k sAct stk sMem) none
      (.stmt .null (.initRest 0 smat steps.toList k) sAct stk
        (sMem.update 0 (Mem.setBytes (blk0 (LS.declTy 0 smat) 32 16 (.object true) .unit none false (.int 7)) 0 (List.replicate 32 (.int 0))))) :=
  .initAgg (lv := sLv) (n := 32) (blk := blk0 (LS.declTy 0 smat) 32 16 (.object true) .unit none false (.int 7)) rfl rfl rfl hw rfl rfl
    rfl (by decide)

/-- Every step of that declaration with an initialiser (some steps) is
`init_agg_steps`'s. (Without one, `init s #[]`, `Step.initIndet` is an
alternative: the object becomes indeterminate, C17 6.8p3.) -/
theorem init_agg_whole_matrix (E : EnvSpec) (steps : Array InitStep) (hne : steps.size ≠ 0) (hw : wholeInit steps = false) (k : Cont) (stk : List Frame)
    (ev : Option Event) (s' : State) (h : Step LS E log (.stmt (.init "s" steps) k sAct stk sMem) ev s') :
    ev = none ∧ s' = .stmt .null (.initRest 0 smat steps.toList k) sAct stk
      (sMem.update 0 (Mem.setBytes (blk0 (LS.declTy 0 smat) 32 16 (.object true) .unit none false (.int 7)) 0 (List.replicate 32 (.int 0)))) := by
  have hlv : sAct.localVar "s" = some sLv := rfl
  cases h with
  | initS _ hl hco =>
    rw [hlv] at hl; cases hl
    rcases hco with hco | hco
    · cases hco
    · simp [hw] at hco
  | initAgg hb hl _ _ hn hblk _ _ =>
    rw [hlv] at hl; cases hl
    have e : objSize LS.target (LS.comps sAct.unit) (LS.enums sAct.unit) sLv.type.ty = some 32 := rfl
    rw [e] at hn; cases hn
    simp only [sAct, ↓reduceIte, Option.some.injEq] at hb; subst hb
    simp only [sMem, mem1, ↓reduceIte, Option.some.injEq] at hblk; subst hblk
    exact ⟨rfl, rfl⟩
  | initIndet => exact absurd rfl hne

/-! ### Entering the block of `int a[2][3]` -/

def lvA : LocalVar := { name := "a", type := mat, align := 4, loc := default }
def bodyM : FunctionBody := { params := #[], locals := #[lvA], body := .null }
def actM : Act := Act.start 0 (fd "f" .external .external none) bodyM

/-- The 24-byte block of `a`, at least 16-aligned (System V AMD64 ABI
§3.1.2: a local array of at least 16 bytes). -/
theorem localAlign_mat : localAlign T #[] #[] lvA = 16 := rfl

/-- The memory after `a`'s allocation. -/
def mA : Mem := (Mem.empty.alloc 24 16 (L2.declTy actM.unit lvA.type) (.object true) .unit false).1

theorem mA_consistent : mA.Consistent (fun _ => 16) := by
  refine ⟨fun b blk h => ?_, fun b b' blk blk' hne h h' _ _ => ?_, fun c hc => by simp [mA, Mem.alloc, Mem.update, Mem.empty] at hc⟩
  · by_cases hb : b = 0
    · subst hb
      simp only [mA, Mem.alloc, Mem.update, Mem.empty, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨rfl, by decide, by decide, fun a ha => by cases ha⟩
    · simp [mA, Mem.alloc, Mem.update, Mem.empty, hb] at h
  · by_cases hb : b = 0
    · by_cases hb' : b' = 0
      · exact absurd (hb.trans hb'.symm) hne
      · simp [mA, Mem.alloc, Mem.update, Mem.empty, hb'] at h'
    · simp [mA, Mem.alloc, Mem.update, Mem.empty, hb] at h

/-- **The block of a local `int a[2][3]` is entered** (C11 6.2.4p6): it
allocates `a`'s 24 bytes, 16-aligned. Before arrays of arrays had a size,
no rule applied here (neither `Step.block` nor `Step.blockUB`, which
needs a size): the execution was stuck. -/
theorem block_enters (E : EnvSpec) (k : Cont) :
    Step L2 E log (.stmt (.block #["a"] #[]) k actM [] Mem.empty) none
      (.stmt .null (.seq [] (.endBlock [0] k)) (actM.bind "a" 0) [] mA) :=
  .block (.cons (lv := lvA) rfl rfl ⟨_, mA_consistent⟩ .nil)

/-! ### Indexing: `a[i][j]`, rows, row pointers

The frontend gives `a[i][j]` as `*(*(a + i) + j)` (C11 6.5.2.1p2): `a`
decays to an `int (*)[3]` (6.3.2.1p3), `+ i` scales by the row's 12
bytes, `*` designates the row, an `int [3]`, which decays to an `int *`
(6.5.2.1p3), and `+ j` scales by 4 (`frontend_index`). The steps below
run on `a`, a live 24-byte block 0, 16-aligned. -/

def matObj : Mem := mem1 (blk0 (fixTy mat) 24 16 (.object true) .unit none false)

theorem noConflict_nil2 : NoConflict [[], []] := by
  rintro (_ | _ | i) (_ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

def aVarM : Ast.Expr := .mk (.var (.local "a")) mat .lvalue default
def decayM : Ast.Expr := .mk (.conv .arrayDecay aVarM false false []) rowPtrTy .rvalue default
/-- `a + i`, scaled by the row's size. -/
def rowAdd : ExprNode := .ptrAdd decayM (ex (.intConst 0)) 12 false
/-- `*(a + i)`, a row. -/
def rowLv : Ast.Expr := .mk (.deref (.mk rowAdd rowPtrTy .rvalue default) true) row3 .lvalue default
/-- The row's decay, to `int *`. -/
def rowDecay : ExprNode := .conv .arrayDecay rowLv false false []
/-- `a[i] + j`, scaled by an `int`'s size. -/
def elemAdd : ExprNode := .ptrAdd (.mk rowDecay ptrTy .rvalue default) (ex (.intConst 0)) 4 false

def rowR (n : Int) (p : Ptr := .blk 0 0 .whole) : RExpr := .op rowAdd rowPtrTy [.val (.ptr p) [], .val (.int n) []]
def decayR (p : Ptr) : RExpr := .op rowDecay ptrTy [.loc p []]
def elemR (p : Ptr) (n : Int) : RExpr := .op elemAdd ptrTy [.val (.ptr p) [], .val (.int n) []]

theorem aligned_mat (off : Nat) (h : 4 ∣ off) : Mem.Aligned matObj (.blk 0 off .whole) 4 :=
  aligned_of _ 0 _ off 4 rfl (by decide) h

/-- **`a + 1` is the second row**, 12 bytes in, and `a + 2` one past the
last (C11 6.5.6p8). -/
theorem row_add : Red ctxA (rowR 1) matObj (.val (.ptr (.blk 0 12 .whole)) []) matObj ∧
    Red ctxA (rowR 2) matObj (.val (.ptr (.blk 0 24 .whole)) []) matObj :=
  ⟨.ptrAdd noConflict_nil2 (.blk rfl rfl rfl (by decide) (by decide) (by decide)),
    .ptrAdd noConflict_nil2 (.blk rfl rfl rfl (by decide) (by decide) (by decide))⟩

/-- **`a + 3` is undefined**: 36 bytes in, beyond one past the end. -/
theorem row_add_oob_ub (r' : RExpr) (m' : Mem) : ¬ Red ctxA (rowR 3) matObj r' m' := by
  intro h
  cases h with
  | vmStride hk => simp_all [vmStride, rowAdd]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | ptrAdd _ hp => cases hp with
    | blk hb _ _ _ _ hle => simp [matObj, mem1] at hb; subst hb; exact absurd hle (by decide)

/-- **`a[1]` decays to `&a[1][0]`**: the row `*(a + 1)` is in bounds for
its 12 bytes and aligned for `int`, so it designates an array, and its
pointer has its address. -/
theorem row_decay : Red ctxA (decayR (.blk 0 12 .whole)) matObj (.val (.ptr (.blk 0 12 .whole)) []) matObj :=
  .arrayDecay rfl (.blk rfl rfl rfl (by decide) (aligned_mat 12 (by decide)))

/-- **`a[2]`, one past the last row, decays**, and so does a designator
16 bytes in, whose row only partly fits: a decay of an array type with
no run-time length asks no bytes (`decayExtent`), as an empty flexible
array member's as-if element, at the member's offset, can be at the end
of its object or have too little room there for a whole element (C17
6.7.2.1p18; `flex_row_decay`). More defined than C17 (6.5.6p8, the
result of `a + 2` is not the operand of an evaluated `*`; 6.5.3.2p4:
docs/C-SEMANTICS.md, `c17-160`); `a[2][0]` is still undefined, as its
access is checked. A designator 28 bytes in, beyond one past the end,
does not decay. -/
theorem row_decay_one_past : Red ctxA (decayR (.blk 0 24 .whole)) matObj (.val (.ptr (.blk 0 24 .whole)) []) matObj ∧
    Red ctxA (decayR (.blk 0 16 .whole)) matObj (.val (.ptr (.blk 0 16 .whole)) []) matObj :=
  ⟨.arrayDecay rfl (.blk rfl rfl rfl (by decide) (aligned_mat 24 (by decide))),
    .arrayDecay rfl (.blk rfl rfl rfl (by decide) (aligned_mat 16 (by decide)))⟩

/-- **`a[2][0]` read is undefined**, although `a[2]` decays: the load of
the `int` 24 bytes into `a`, one past its end, has no 4 bytes there
(`Mem.Load`; C17 6.5.6p8, 6.3.2.1p2). -/
theorem row_one_past_load_ub : ¬ ∃ b off m' v, matObj.Load (.int 4 true) 4 (.blk 0 24 .whole) b off m' v := by
  rintro ⟨b, off, m', v, h⟩
  cases h with
  | mk hr =>
    cases hr with
    | blk hb _ _ hsz => simp [matObj, mem1] at hb; subst hb; simp [blk0, Chunk.size] at hsz

theorem row_decay_past_one_past_ub (r' : RExpr) (m' : Mem) : ¬ Red ctxA (decayR (.blk 0 28 .whole)) matObj r' m' := by
  intro h
  cases h with
  | defer hs => cases hs
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | arrayDecay hext hr =>
    have : decayExtent ctxA.L ctxA.act matObj rowLv = (0, 4) := rfl
    rw [this] at hext; cases hext
    cases hr with
    | blk hb _ _ hle => simp [matObj, mem1] at hb; subst hb; exact absurd hle (by decide)

/-- The block of the foreign `static struct S { long tag; int data[]; } s;`
of `flex_row_decay`: 8 bytes, 8-aligned, its flexible member `data` empty, at
offset 8. The private static of a unit outside the link has no symbol
in it, so the block is the environment's (`.env`), of a type the link
cannot name (`.unknown`). -/
def flexObj : Mem := mem1 (blk0 .unknown 8 8 (.object true) .env none false)
/-- `int [1]` and `int (*)[1]`. -/
def row1 : QualType := .mk (.array intTy (.fixed 1)) {} none
def row1PtrTy : QualType := .mk (.pointer row1) {} none
/-- `*p` for `int (*p)[1] = row();`, a row designator, as the frontend
gives the unary `*` of a local pointer (`.deref` not from a subscript,
over the lvalue conversion of `p`), and its decay. -/
def flexRowLv : Ast.Expr :=
  .mk (.deref (.mk (.conv .lvalue (.mk (.var (.local "p")) row1PtrTy .lvalue default) false false [])
    row1PtrTy .rvalue default) false) row1 .lvalue default
def flexRowDecay : ExprNode := .conv .arrayDecay flexRowLv false false []

/-- **The decay of `*p` through a pointer to an empty flexible array
member** (#783). A foreign unit returns `(int (*)[1])(void *)&s.data`,
offset 8 of `s`'s 8-byte block, and the compiled `int f(void) { int
(*p)[1] = row(); return p != 0 && *p != 0; }` decays `*p` (C17
6.3.2.1p3). C17 defines that decay (6.7.2.1p18: the empty member behaves
as one element, and only an access to it, or a pointer past it, is
undefined), and so does the semantics: `decayExtent` asks no bytes for
an array type with no run-time length, so the designator, one past the
end of `s`'s block, decays to `p` itself; an access of `(*p)[0]` is
checked by the access (`Mem.Load`). A redex-only test: it starts from
the decay with the pointer already in hand, after the foreign handoff
(the result's decoding, `OfAbi.ptr`, is the ABI's for any object
pointer or `void *` result). -/
theorem flex_row_decay :
    Red ctxA (.op flexRowDecay ptrTy [.loc (.blk 0 8 .whole) []]) flexObj (.val (.ptr (.blk 0 8 .whole)) []) flexObj :=
  .arrayDecay rfl (.blk rfl rfl rfl (by decide) (aligned_of _ 0 _ 8 4 rfl (by decide) (by decide)))

/-- `s`'s block, exposed at 4096 (announced to the environment), and no
other object: the memory in which the foreign `row` returns. -/
def flexExp : Mem := mem1 (blk0 .unknown 8 8 (.object true) .env (some 4096) true)

/-- **The foreign handoff of `flex_row_decay`**: `row`'s result, the
address 4104 one past `s`'s 8 bytes at 4096, decodes (`OfAbi.ptr`,
`Mem.IntToPtr.one`: `s` is the only candidate) as the pointer to the end
of `s`'s block, and its `*p` decays there to that pointer (C17
6.7.2.1p18). -/
theorem flex_row_decay_from_abi :
    OfAbi ctxA.L.target #[] #[] flexExp (.pointer row1) (.mk 64 (BitVec.ofNat 64 4104)) flexExp.bumpAmb
        (.ptr (.blk 0 8 .whole)) ∧
      Red ctxA (.op flexRowDecay ptrTy [.loc (.blk 0 8 .whole) []]) flexExp.bumpAmb (.val (.ptr (.blk 0 8 .whole)) [])
        flexExp.bumpAmb := by
  have hc : Mem.Cand flexExp (BitVec.ofNat 64 4104).toNat 0 (blk0 .unknown 8 8 (.object true) .env (some 4096) true) 4096 :=
    ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
  have hi : flexExp.IntToPtr (BitVec.ofNat 64 4104) (.blk 0 ((BitVec.ofNat 64 4104).toNat - 4096) .whole) :=
    .one hc fun b' blk' a' h => by
      obtain ⟨hb, -⟩ := h
      by_cases hne : b' = 0
      · exact hne
      · simp [flexExp, mem1, hne] at hb
  have h8 : (BitVec.ofNat 64 4104).toNat - 4096 = 8 := by decide
  rw [h8] at hi
  refine ⟨OfAbi.ptr (fun _ h => nomatch h) hi, ?_⟩
  exact .arrayDecay rfl (.blk rfl rfl rfl (by decide) (aligned_of _ 0 _ 8 4 rfl (by decide) (by decide)))

/-- **A decay commits nothing (c17-108)**: whatever its operand, a decay's
step gives back the designator's pointer, an unresolved ambiguous one
included (`*row()` for a foreign `int (*row(void))[2]` returning `&b`
where `a` ends at `b`), and leaves the memory as it was, so two such
decays leave two fresh ambiguities, which `Mem.SameObj.ambLink` relates
(SemTestsPtrBytes `sameObj_distinct_amb`: `p < q` is defined, as in C17
6.5.8p5). -/
theorem decay_commits_nothing {e : Ast.Expr} {cst fe : Bool} {ty : QualType} {p : Ptr} {fp : Footprint}
    {m m' : Mem} {r : RExpr} (h : Red ctxA (.op (.conv .arrayDecay e cst fe []) ty [.loc p fp]) m r m') :
    r = .val (.ptr p) fp ∧ m' = m := by
  cases h with
  | arrayDecay => exact ⟨rfl, rfl⟩
  | defer hs => cases hs
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)

/-- Two live object blocks, `a` (block 0, 8 bytes) and `b` (block 1, a
24-byte `int [2][3]`), and the pointer `.amb 0 1 5 .whole` both one past `a` and
the start of `b`, with no recorded choice: a state after `Mem.IntToPtr`
has issued identifier 5 (`ambNext` is past it), as for a foreign `int
(*row(void))[3]`'s result `b` (its decay, `&b[0]`) where `a` ends at `b`. -/
def twoObj : Mem :=
  { blocks := fun b => if b = 0 then some (blk0 fxLong 8 8 (.object true) .unit none false)
      else if b = 1 then some (blk0 (fixTy mat) 24 16 (.object true) .unit none false) else none,
    next := 2, clock := 1, retMasks := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false,
    ambNext := 6, handoffViews := [] }

/-- **The decay of a row through an unresolved ambiguous pointer steps,
and keeps the ambiguity (c17-108)**: the row `*p` is the upper candidate's
(`Mem.Resolve.amb`: `b` at its start, aligned for `int`; the decay asks
no bytes, so any live upper object aligned for `int` would do, even one
smaller than a row), the
result is the same ambiguous pointer, and the memory is unchanged, no
choice recorded (C17 6.3.2.1p3). -/
theorem amb_row_decay :
    Red ctxA (decayR (.amb 0 1 5 .whole)) twoObj (.val (.ptr (.amb 0 1 5 .whole)) []) twoObj :=
  .arrayDecay rfl (.amb rfl rfl rfl (by decide) (aligned_of _ 1 _ 0 4 rfl (by decide) (by decide)))

/-- **`&a[2]` is defined, one past the last row** (C17 6.5.3.2p3: `&*E`
evaluates neither operator, and `a + 2` is the one-past pointer of
6.5.6p8): `*(a + 2)` designates without any access, and `&` gives the
pointer back; no decay is evaluated (`frontend_index`: the frontend gives
`&a[2]` as `&*(a + 2)` with no row decay, and `&a[2][0]` with one, which
`row_decay_one_past` steps). -/
theorem row_addr_one_past :
    Red ctxA (.op rowLv.node row3 [.val (.ptr (.blk 0 24 .whole)) []]) matObj (.loc (.blk 0 24 .whole) []) matObj ∧
      Red ctxA (.op (.addrOf rowLv) rowPtrTy [.loc (.blk 0 24 .whole) []]) matObj (.val (.ptr (.blk 0 24 .whole)) []) matObj :=
  ⟨.deref, .addrOf⟩

/-- **`a[1][2]`** is the `int` 20 bytes in: the row's pointer plus 2
`int`s. -/
theorem elem_add : Red ctxA (elemR (.blk 0 12 .whole) 2) matObj (.val (.ptr (.blk 0 20 .whole)) []) matObj :=
  .ptrAdd noConflict_nil2 (.blk rfl rfl rfl (by decide) (by decide) (by decide))

/-- **Model choice: the bound of `a[0] + j` is the whole of `a`**
(docs/C-SEMANTICS.md, *Arrays of arrays*). `a[0][3]` is undefined in C17
(6.5.6p8 bounds `a[0] + 3` by the row; J.2: "an array subscript is out of
range, even if an object is apparently accessible with the given
subscript (as in the lvalue expression `a[1][7]` given the declaration
`int a[4][5]`)"), but the pointer carries the block's provenance only, so
here `a[0] + 3` is `&a[1][0]`, `a[0] + 4` (past the row's one-past
pointer, undefined in C) is `&a[1][1]`, and `a[1] + 3` one past the end
of `a`; `a[1] + 4` is undefined. More defined than C: it restricts only
the compiler. -/
theorem row_overrun_whole_object (r' : RExpr) (m' : Mem) :
    Red ctxA (elemR (.blk 0 0 .whole) 3) matObj (.val (.ptr (.blk 0 12 .whole)) []) matObj ∧
      Red ctxA (elemR (.blk 0 0 .whole) 4) matObj (.val (.ptr (.blk 0 16 .whole)) []) matObj ∧
      Red ctxA (elemR (.blk 0 12 .whole) 3) matObj (.val (.ptr (.blk 0 24 .whole)) []) matObj ∧
      ¬ Red ctxA (elemR (.blk 0 12 .whole) 4) matObj r' m' := by
  refine ⟨.ptrAdd noConflict_nil2 (.blk rfl rfl rfl (by decide) (by decide) (by decide)),
    .ptrAdd noConflict_nil2 (.blk rfl rfl rfl (by decide) (by decide) (by decide)),
    .ptrAdd noConflict_nil2 (.blk rfl rfl rfl (by decide) (by decide) (by decide)), fun h => ?_⟩
  cases h with
  | vmStride hk => simp_all [vmStride, elemAdd]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | ptrAdd _ hp => cases hp with
    | blk hb _ _ _ _ hle => simp [matObj, mem1] at hb; subst hb; exact absurd hle (by decide)

/-- `r - a` for `int (*r)[3] = a + 1`: in rows of 12 bytes, of type `long`. -/
def diffNode : ExprNode := .ptrDiff (.mk (.var (.local "r")) rowPtrTy .rvalue default) decayM 12
def diffR (p q : Ptr) : RExpr := .op diffNode longTy [.val (.ptr p) [], .val (.ptr q) []]

theorem matObj_live : matObj.isLiveObject 0 := ⟨_, rfl, rfl, rfl⟩

/-- **Row pointers subtract in rows** (C11 6.5.6p9): `(a + 1) - a` is 1;
two pointers 4 bytes apart are no whole number of rows apart, which is
undefined. -/
theorem row_diff (r' : RExpr) (m' : Mem) :
    Red ctxA (diffR (.blk 0 12 .whole) (.blk 0 0 .whole)) matObj (.val (.int 1) []) matObj ∧
      ¬ Red ctxA (diffR (.blk 0 4 .whole) (.blk 0 0 .whole)) matObj r' m' := by
  refine ⟨.ptrDiff (k := .long) (sz := 12) (o₁ := 12) (o₂ := 0) noConflict_nil2 (.blk matObj_live) (by decide) (by decide) rfl (by decide), fun h => ?_⟩
  cases h with
  | vmStride hk => simp_all [vmStride, diffNode]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | ptrDiff _ hs _ hmod => cases hs; exact absurd hmod (by decide)

/-- `int (*)[2][3]`. -/
def matPtrTy : CType := .pointer mat

/-- `a`'s memory with `a` at 16. -/
theorem matObj_consistent : matObj.Consistent (fun _ => 16) := by
  refine ⟨fun b blk h => ?_, fun b b' blk blk' hne h h' _ _ => ?_, fun c hc => by cases hc⟩
  · by_cases hb : b = 0
    · subst hb
      simp only [matObj, mem1, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨rfl, by decide, by decide, fun a ha => by cases ha⟩
    · simp [matObj, mem1, hb] at h
  · by_cases hb : b = 0
    · by_cases hb' : b' = 0
      · exact absurd (hb.trans hb'.symm) hne
      · simp [matObj, mem1, hb'] at h'
    · simp [matObj, mem1, hb] at h

/-- `matObj_consistent`'s placement (see `Mem.placement_of_bounded`). -/
theorem matObj_placement : matObj.Placement (fun _ => 16) :=
  Mem.placement_of_bounded matObj_consistent fun b blk h => by
    by_cases hb : b = 0
    · subst hb
      simp only [matObj, mem1, ↓reduceIte, Option.some.injEq] at h
      subst h; decide
    · simp [matObj, mem1, hb] at h

/-- **A conversion to a pointer to `int [2][3]` checks `int`'s alignment**
(C11 6.3.2.3p7: a result not correctly aligned for the referenced type is
undefined at the conversion, whatever is done with it; `ptrAlign` through
`rowAlign`): `(int (*)[2][3])((char *)&a + 1)` has no conversion, nor
has `(int (*)[][3])((char *)&a + 1)` (an array of unknown length is
aligned as its element); the conversions of `&a` itself and of
`(char *)&a + 4` (aligned for `int`, not for the block's 16) do. -/
theorem cast_mat_ptr_align (dst : CType) (hd : dst = matPtrTy ∨ dst = .pointer incMat) (m' : Mem) (v : Val) :
    Conv T default matObj .pointerToPointer (.pointer charTy) dst (.ptr (.blk 0 0 .whole)) matObj (.ptr (.blk 0 0 .whole)) ∧
      Conv T default matObj .pointerToPointer (.pointer charTy) dst (.ptr (.blk 0 4 .whole)) matObj (.ptr (.blk 0 4 .whole)) ∧
      ¬ Conv T default matObj .pointerToPointer (.pointer charTy) dst (.ptr (.blk 0 1 .whole)) m' v := by
  rcases hd with rfl | rfl
  all_goals
    refine ⟨.ptrToPtr rfl (.inr (.inr (aligned_mat 0 (by decide)))), .ptrToPtr rfl (.inr (.inr (aligned_mat 4 (by decide)))),
      fun h => ?_⟩
    cases h
    case ptrToPtr hd ha =>
      cases hd
      rcases ha with ha | ha | ha
      · cases ha
      · exact absurd ha (by decide)
      · exact absurd (ha _ matObj_placement) (by decide)
    all_goals simp_all

/-! ### Initialisation -/

/-- An activation in which `a` is block 0. -/
def actA0 : Act := actM.bind "a" 0

/-- `char [4]`, a row of `char [2][4]`. -/
def crow : QualType := .mk (.array charTy (.fixed 4)) {} none
def cmat2 : QualType := .mk (.array crow (.fixed 2)) {} none
/-- The frontend's steps of `char a[2][4] = {"ab", "cd"}` (`frontend_init_paths`): one string step per row. -/
def strRow0 : InitStep := .string #[.element 0] #[97, 98, 0] 3
def strRow1 : InitStep := .string #[.element 1] #[99, 100, 0] 3
def blkC : Block := blk0 (fixTy cmat2) 8 16 (.object true) .unit none false .undef
def memC : Mem := mem1 blkC
def blkC1 : Block := Mem.setBytes blkC 0 (strInitBytes (unitSize T .char) #[97, 98, 0] 3 4)
def blkC2 : Block := Mem.setBytes blkC1 4 (strInitBytes (unitSize T .char) #[99, 100, 0] 3 4)

/-- **A string literal initialises each row of `char a[2][4]`**
(C17 6.7.9p14, p21; `Step.initString`, through `subobject`'s row paths):
the first step writes `a[0]`, the second `a[1]` four bytes in, each with
its null and a zero after it. -/
theorem init_string_rows (E : EnvSpec) (k : Cont) :
    Step L2 E log (.stmt .null (.initRest 0 cmat2 [strRow0, strRow1] k) actA0 [] memC) none
      (.stmt .null (.initRest 0 cmat2 [strRow1] k) actA0 [] (memC.update 0 blkC1)) ∧
    Step L2 E log (.stmt .null (.initRest 0 cmat2 [strRow1] k) actA0 [] (memC.update 0 blkC1)) none
      (.stmt .null (.initRest 0 cmat2 [] k) actA0 [] ((memC.update 0 blkC1).update 0 blkC2)) ∧
    (List.range 8).map blkC2.contents =
      [.int 97, .int 98, .int 0, .int 0, .int 99, .int 100, .int 0, .int 0] :=
  ⟨.initString rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide),
    .initString rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide),
    by decide⟩

/-- **A store at `[1][2]` of `int a[2][3]`** evaluates its initialiser
into the `int` 20 bytes in (`Step.initStore`, `subobject`). -/
theorem init_store_path (E : EnvSpec) (e : Ast.Expr) (k : Cont) (m : Mem) :
    Step L2 E log (.stmt .null (.initRest 0 mat [.store #[.element 1, .element 2] e] k) actA0 [] m) none
      (.expr (.src e) (.init 0 20 intTy) (.initRest 0 mat [] k) actA0 [] m) :=
  .initStore rfl

/-- **A zero step of the row `[1]`** zeroes its 12 bytes, 12 to 23
(`Step.initZero`, C11 6.7.9p10, p21). -/
theorem init_zero_row (E : EnvSpec) (k : Cont) :
    Step L2 E log (.stmt .null (.initRest 0 mat [.zero #[.element 1]] k) actA0 [] matObj) none
      (.stmt .null (.initRest 0 mat [] k) actA0 []
        (matObj.update 0 (Mem.setBytes (blk0 (fixTy mat) 24 16 (.object true) .unit none false) 12 (List.replicate 12 (.int 0))))) :=
  .initZero rfl rfl (.inl rfl) rfl rfl rfl (by decide)


def parse (src : String) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

mutual
def tyStr : CType → String
  | .int .int => "int"
  | .int .long => "long"
  | .int .char => "char"
  | .int .ulong => "ulong"
  | .composite c => s!"struct{c}"
  | .array e (.fixed n) => s!"[{n}]{qtStr e}"
  | .array e _ => s!"[]{qtStr e}"
  | .pointer p => s!"ptr({qtStr p})"
  | _ => "?"
def qtStr : QualType → String
  | .mk t q _ => (if q.const then "const " else "") ++ (if q.volatile then "volatile " else "") ++ tyStr t
end

partial def shape (e : Ast.Expr) : String :=
  match e.node with
  | .var (.local x) | .var (.global x) => x
  | .intConst v => s!"{v}"
  | .sizeofType _ v _ => s!"sizeof={v}"
  | .conv .lvalue x _ _ _ => s!"lv({shape x})"
  | .conv .arrayDecay x _ _ _ => s!"decay({shape x}):{tyStr e.ty.ty}"
  | .conv k x _ _ _ => s!"{(reprStr k).splitOn "." |>.getLast!}({shape x}):{tyStr e.ty.ty}"
  | .deref x _ => s!"*({shape x}):{tyStr e.ty.ty}"
  | .addrOf x => s!"&({shape x})"
  | .ptrAdd a i sz sub => s!"{if sub then "sub" else "add"}{sz}({shape a}, {shape i})"
  | .ptrDiff a b sz => s!"diff{sz}({shape a}, {shape b})"
  | .arith _ _ a b _ => s!"arith({shape a}, {shape b})"
  | _ => "?"

def pathStr (p : Array SubobjectStep) : String :=
  String.join (p.toList.map fun | .element i => s!"[{i}]" | .member _ i => s!".m{i}")

def stepStr : InitStep → String
  | .store p v => s!"{pathStr p}={shape v}"
  | .zero p => s!"{pathStr p}=0"
  | .string p _ _ => s!"{pathStr p}=str"

partial def inits : Stmt → List (String × List InitStep)
  | .init x st => [(x, st.toList)]
  | .block _ ss => ss.toList.flatMap inits
  | _ => []

partial def exprs : Stmt → List Ast.Expr
  | .ret (some e) => [e]
  | .expr e => [e]
  | .block _ ss => ss.toList.flatMap exprs
  | .init _ st => st.toList.filterMap fun | .store _ v => some v | _ => none
  | _ => []

/-- `volatile int [2][2][2]`: the frontend keeps `volatile` on `int`. -/
def vintTy : QualType := .mk (.int .int) { volatile := true } none
def vcube : QualType :=
  .mk (.array (.mk (.array (.mk (.array vintTy (.fixed 2)) {} none) (.fixed 2)) {} none) (.fixed 2)) {} none

/-- **A zero step over a volatile plane splits, recursively** (C11
6.7.9p10, `Step.initZeroSplit`): the zero step of `a[1]` of `volatile int
a[2][2][2] = {{{1}}}` (the frontend's, `frontend_init_paths`) becomes one
per row, and that of the row `a[1][0]` one per element, in order, so
that each volatile `int` is then its own volatile write
(`Step.initZeroVol`). -/
theorem init_zero_split (E : EnvSpec) (k : Cont) (m : Mem) :
    Step L2 E log (.stmt .null (.initRest 0 vcube [.zero #[.element 1]] k) actA0 [] m) none
      (.stmt .null (.initRest 0 vcube [.zero #[.element 1, .element 0], .zero #[.element 1, .element 1]] k)
        actA0 [] m) ∧
    Step L2 E log (.stmt .null (.initRest 0 vcube [.zero #[.element 1, .element 0], .zero #[.element 1, .element 1]] k)
        actA0 [] m) none
      (.stmt .null (.initRest 0 vcube [.zero #[.element 1, .element 0, .element 0],
        .zero #[.element 1, .element 0, .element 1], .zero #[.element 1, .element 1]] k) actA0 [] m) :=
  ⟨.initZeroSplit (rest := []) (path := #[.element 1]) (n := 2) rfl rfl (.inl rfl),
    .initZeroSplit (rest := [.zero #[.element 1, .element 1]])
      (path := #[.element 1, .element 0]) (n := 2) rfl rfl (.inl rfl)⟩

/-- **Among the slots of held values too** (`Step.initSlotsSplit`): the
elements' zero steps take the zero step's place, the held value of
`a[0][0][0]` after them, so that a value may still be evaluated between
their writes (C17 6.7.9p23). -/
theorem init_slots_split (E : EnvSpec) (k : Cont) (m : Mem) (e : Ast.Expr) (v : Val) (fp : Footprint) :
    Step L2 E log (.stmt .null (.initSlots 0 vcube [.step (.zero #[.element 1]),
        .held #[.element 0, .element 0, .element 0] e v fp] k) actA0 [] m) none
      (.stmt .null (.initSlots 0 vcube [.step (.zero #[.element 1, .element 0]),
        .step (.zero #[.element 1, .element 1]), .held #[.element 0, .element 0, .element 0] e v fp] k) actA0 [] m) :=
  .initSlotsSplit (n := 2) rfl rfl (.inl rfl)

/-- The elements the split reaches are the volatile `int`s at 16 and 20. -/
theorem split_elements :
    subobject T #[] #[] vcube [.element 1, .element 0, .element 0] = some (16, vintTy) ∧
      subobject T #[] #[] vcube [.element 1, .element 0, .element 1] = some (20, vintTy) := ⟨rfl, rfl⟩

/-- The steps after both splits. -/
def splitSteps : List InitStep :=
  [.zero #[.element 1, .element 0, .element 0], .zero #[.element 1, .element 0, .element 1],
    .zero #[.element 1, .element 1]]

/-- A live, revealed 32-byte block 0 at 64, for `volatile int a[2][2][2]`. -/
def vObj : Mem := mem1 (blk0 (fixTy vcube) 32 16 (.object true) .unit (some 64) true)
/-- `vObj` after the zero write of `a[1][0][0]`. -/
def vObj1 : Mem := vObj.update 0 (Mem.setBytes (blk0 (fixTy vcube) 32 16 (.object true) .unit (some 64) true) 16 (List.replicate 4 (.int 0)))

/-- **The first split element is a volatile write of zero** (`Step.initZeroVol`):
32 bits of 0 at `a`'s address plus 16, `a[1][0][0]`, with its event. -/
theorem split_vol_write (E : EnvSpec) (k : Cont) :
    Step L2 E log (.stmt .null (.initRest 0 vcube splitSteps k) actA0 [] vObj) (some (.vol true 80 (.mk 32 0)))
      (.stmt .null (.initRest 0 vcube (splitSteps.eraseIdx 0) k) actA0 [] vObj1) :=
  .initZeroVol (path := #[.element 1, .element 0, .element 0]) (off := 16) (n := 4)
    (blk := blk0 (fixTy vcube) 32 16 (.object true) .unit (some 64) true) rfl (.inl rfl) id rfl rfl rfl
    (by decide) rfl (.known rfl rfl rfl) (fun h => by cases h)

/-- **And the second only after it** (the order `Step.initZeroSplit`
gives, its indices ascending; C17 6.7.9p10, p21 give the zero values;
every initialisation rule's write is the first step's): from the split
steps, the only event any step makes is the write at 80 (`a[1][0][0]`),
never the one at 84 (`a[1][0][1]`); once the first is made, the write at
84 is. -/
theorem split_vol_order (E : EnvSpec) (k : Cont) (ev : Event) (s' : State)
    (h : Step L2 E log (.stmt .null (.initRest 0 vcube splitSteps k) actA0 [] vObj) (some ev) s') :
    ev = .vol true 80 (.mk 32 0) ∧
      Step L2 E log (.stmt .null (.initRest 0 vcube (splitSteps.eraseIdx 0) k) actA0 [] vObj1)
        (some (.vol true 84 (.mk 32 0)))
        (.stmt .null (.initRest 0 vcube ((splitSteps.eraseIdx 0).eraseIdx 0) k) actA0 []
          (vObj1.update 0 (Mem.setBytes (Mem.setBytes (blk0 (fixTy vcube) 32 16 (.object true) .unit (some 64) true) 16
            (List.replicate 4 (.int 0))) 20 (List.replicate 4 (.int 0))))) := by
  refine ⟨?_, .initZeroVol (path := #[.element 1, .element 0, .element 1]) (off := 20) (n := 4)
    (blk := Mem.setBytes (blk0 (fixTy vcube) 32 16 (.object true) .unit (some 64) true) 16 (List.replicate 4 (.int 0)))
    rfl (.inl rfl) id rfl rfl rfl (by decide) rfl (.known rfl rfl rfl) (fun h => by cases h)⟩
  unfold splitSteps at h
  cases h with
  | initZeroVol hsub _ _ _ hb _ _ hw hrev _ =>
    have e : subobject L2.target (L2.comps actA0.unit) (L2.enums actA0.unit) vcube [.element 1, .element 0, .element 0] =
      some (16, vintTy) := rfl
    rw [e] at hsub; cases hsub
    cases hw
    simp only [vObj, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
    cases hrev with
    | known hb' _ ha =>
      simp only [Mem.update, ↓reduceIte, Option.some.injEq] at hb'; subst hb'
      simp only [Mem.setBytes, blk0, Option.some.injEq] at ha; subst ha; rfl
    | fresh hb' _ ha _ =>
      simp only [Mem.update, ↓reduceIte, Option.some.injEq] at hb'; subst hb'
      simp [Mem.setBytes, blk0] at ha

/-! ### At the frontend boundary

These tests run the pinned frontend on C source; the checks run in the
interpreter when the file is elaborated (`run_tac`), so a failure is an
error inside the test. -/

/-- The body of the function `f` of a C source. -/
def fBody (src : String) : Except String FunctionBody :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (fun (d : FunctionDecl) => d.name == "f") with
    | some d => match d.body with
      | some b => .ok b
      | none => .error "no body"
    | none => .error "no f"

/-- `a[1][2]`, `(*r)[0]`, `sizeof a`, `sizeof a[0]`, `r - a`, `&a[2]` and
`&a[2][0]` for `int a[2][3]; int (*r)[3] = a + 1;`. -/
def src1 : String :=
  "int f(void) { int a[2][3]; int (*r)[3] = a + 1; int x = a[1][2]; int y = (*r)[0]; " ++
  "long s = sizeof a; long t = sizeof a[0]; long d = r - a; int (*p)[3] = &a[2]; int *q = &a[2][0]; return 0; }"

def expectEq {α} [BEq α] [ToString α] (got want : α) : TacticM Unit :=
  unless got == want do throwError m!"got {got}, want {want}"

/-- **Indexing, decay, row pointers and `sizeof` as the frontend gives
them**: `a` decays to `int (*)[3]` and `a + 1` scales by 12; `a[1][2]`
is `*(*(a + 1) + 2)`, the row `*(a + 1)` an `int [3]` that decays to
`int *` and `+ 2` scaled by 4 (C11 6.5.2.1p2, p3); `(*r)[0]` decays the
row `*r`; `sizeof a` is 24 and `sizeof a[0]` 12, folded (6.5.3.4p2);
`r - a` counts rows of 12 bytes (6.5.6p9); `&a[2]` is `&*(a + 2)` with no
row decay, `&a[2][0]` decays the row `*(a + 2)` (6.5.3.2p3). Each node is
one the steps above take (`row_add`, `row_decay`, `elem_add`, `row_diff`,
`row_addr_one_past`, `row_decay_one_past`). -/
theorem frontend_index : True := by
  run_tac do
    let want := ["add12(decay(a):ptr([3]int), 1)",
      "lv(*(add4(decay(*(add12(decay(a):ptr([3]int), 1)):[3]int):ptr(int), 2)):int)",
      "lv(*(add4(decay(*(lv(r)):[3]int):ptr(int), 0)):int)", "assign(sizeof=24):long",
      "assign(sizeof=12):long", "diff12(lv(r), decay(a):ptr([3]int))",
      "&(*(add12(decay(a):ptr([3]int), 2)):[3]int)",
      "&(*(add4(decay(*(add12(decay(a):ptr([3]int), 2)):[3]int):ptr(int), 0)):int)", "0"]
    match fBody src1 with
    | .ok b => expectEq ((exprs b.body).map shape) want
    | .error e => throwError m!"{e}"
  trivial

/-- `p + 1`, `q - p`, `sizeof *p` and `p[1][0]` for `int (*p)[3]`
parameters (aggregates PR C, where `int (*)[3]` became a slice type). -/
def src5 : String :=
  "int f(int (*p)[3], int (*q)[3]) { int (*r)[3] = p + 1; long d = q - p; long s = sizeof *p; " ++
  "int x = p[1][0]; return 0; }"

/-- **A row pointer's stride is the frontend's, a row's 12 bytes**: `p +
1` and `p[1]` add 12, `q - p` divides by 12 (6.5.6p8, p9), and `sizeof
*p` is 12, folded (6.5.3.4p2). The intake's `Slice.Ty.size` of the
pointee (`Ty.arr`, a placeholder 1) is no input to these nodes, nor to
the lowering, which takes the scale from the node (`Lower`'s `ptrAdd` and
`ptrDiff` cases), so it cannot stand in for 12. -/
theorem frontend_row_stride : True := by
  run_tac do
    let want := ["add12(lv(p), 1)", "diff12(lv(q), lv(p))", "assign(sizeof=12):long",
      "lv(*(add4(decay(*(add12(lv(p), 1)):[3]int):ptr(int), 0)):int)", "0"]
    match fBody src5 with
    | .ok b => expectEq ((exprs b.body).map shape) want
    | .error e => throwError m!"{e}"
  trivial

/-- Nested initialisers with designators (C11 6.7.9p17–p20, p6): `[1][2]`
and `[0]` with a brace list of a row, `{{{1}}}` and `[1][1]` with a brace
list in `int [2][2][2]`, `[1][0].x` and `[0][1]` in `struct S [2][2]`. -/
def src2 : String :=
  "int f(void) { int a[2][3] = {[1][2] = 5, [0] = {1, 2}}; int b[2][2][2] = {{{1}}, [1][1] = {7, 8}}; " ++
  "struct S { char c; int x; } s[2][2] = {[1][0].x = 3, [0][1] = {4}}; return 0; }"

/-- The steps of the local `x`'s initialiser in a source, each with the
offset and type of the subobject its path names (`subobject`, with the
unit's table), marked when it has a volatile part (`hasVolatile`, so a
zero step over it splits, `Step.initZeroSplit`). -/
def initOffsets (src x : String) : Except String (List String) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (fun (d : FunctionDecl) => d.name == "f") with
    | some { body := some b, .. } =>
      match b.locals.toList.find? (fun (l : LocalVar) => l.name == x), (inits b.body).find? (·.1 == x) with
      | some lv, some (_, steps) => .ok (steps.map fun st =>
          let path := match st with | .store p _ | .zero p | .string p _ _ => p
          s!"{stepStr st}@" ++ match subobject T p.composites p.enums lv.type path.toList with
            | some (o, t) => s!"{o}:{qtStr t}" ++ (if hasVolatile t then " (volatile part)" else "")
            | none => "none")
      | _, _ => .error s!"no {x}"
    | _ => .error "no f"

/-- **The frontend's paths through arrays of arrays all name subobjects**,
at the offsets C gives them: the designators are resolved into one step
per scalar or per zeroed aggregate (C11 6.7.9p19, p21), and `subobject`
places each, through every dimension and into the structure's members
(the frontend's table: `struct S` is entry 1, `x` at 4), in
initialiser-list order (lean-c-frontend#166: `[1][2] = 5` first; a zero
step right after the explicit step before it in layout, or first). Every
step therefore has a rule (`Step.initStore`, `Step.initZero`). -/
theorem frontend_init_paths : True := by
  run_tac do
    let check (x : String) (want : List String) : TacticM Unit :=
      match initOffsets src2 x with
      | .ok got => expectEq got want
      | .error e => throwError m!"{e}"
    check "a" ["[1][2]=5@20:int", "[0][0]=1@0:int", "[0][1]=2@4:int", "[0][2]=0@8:int", "[1][0]=0@12:int",
      "[1][1]=0@16:int"]
    check "b" ["[0][0][0]=1@0:int", "[0][0][1]=0@4:int", "[0][1]=0@8:[2]int", "[1][0]=0@16:[2]int",
      "[1][1][0]=7@24:int", "[1][1][1]=8@28:int"]
    -- Brace elision across a row (C11 6.7.9p20): `4` is `[1][0]`, at 12.
    match initOffsets "int f(void) { int e[2][3] = {1, 2, 3, 4}; return 0; }" "e" with
    | .ok got => expectEq got ["[0][0]=1@0:int", "[0][1]=2@4:int", "[0][2]=3@8:int", "[1][0]=4@12:int",
        "[1][1]=0@16:int", "[1][2]=0@20:int"]
    | .error e => throwError m!"{e}"
    match initOffsets "int f(void) { volatile int v[2][2][2] = {{{1}}}; return 0; }" "v" with
    -- The frontend keeps `volatile` on every scalar leaf (C17 6.7.3p9), so the omitted plane `[1]` has a volatile part.
    | .ok got => expectEq got ["[0][0][0]=1@0:volatile int (volatile part)", "[0][0][1]=0@4:volatile int (volatile part)",
        "[0][1]=0@8:[2]volatile int (volatile part)", "[1]=0@16:[2][2]volatile int (volatile part)"]
    | .error e => throwError m!"{e}"
    -- A string literal per row of `char [2][4]` (C17 6.7.9p14): one string step for each, at 0 and 4.
    match initOffsets "int f(void) { char a[2][4] = {\"ab\", \"cd\"}; return 0; }" "a" with
    | .ok got => expectEq got ["[0]=str@0:[4]char", "[1]=str@4:[4]char"]
    | .error e => throwError m!"{e}"
    check "s" ["[0][0]=0@0:struct1", "[1][0].m1=3@20:int", "[1][1]=0@24:struct1", "[0][1].m0=assign(4):char@8:char",
      "[0][1].m1=0@12:int", "[1][0].m0=0@16:char"]
  trivial

/-- Static objects of arrays of arrays: `g` with designators, a `const`
one `c`, and a tentative definition `e` (C17 6.9.2p2: zero). -/
def src3 : String :=
  "int g[2][3] = {[1][2] = 5, [0] = {1, 2}}; const int c[2][2] = {{1, 2}, {3}}; int e[2][3]; " ++
  "int f(void) { return e[1][1]; }"

/-- **Static arrays of arrays have their size, bytes and writability**:
`g` is 24 bytes (`objSize`, what `Linked.WF.defTypes` asks of a
definition, and the size `InitBlock.objUnit` gives its block), and its
flattened initialiser gives exactly 24 bytes (`initBytes`,
`Linked.WF.initOK`): `1, 2`, twelve zeros, `5`; `c` is `const`
(`constObj`: `const` on its elements, C11 6.7.3p9); `e`, with no
initialiser, is 24 zero bytes. -/
theorem frontend_static : True := by
  run_tac do
    match parse src3 with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p =>
      let L : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [p] }
      let sizes := p.globals.toList.map fun (g : GlobalVar) => (objSize T p.composites p.enums g.type.ty).getD 0
      expectEq sizes [24, 16, 24]
      let lens := p.globals.toList.map fun (g : GlobalVar) =>
        ((initBytes L 0 g ((objSize T p.composites p.enums g.type.ty).getD 0)).map List.length).getD 0
      expectEq lens [24, 16, 24]
      let gBytes := p.globals.toList.head?.bind fun (g : GlobalVar) => initBytes L 0 g 24
      expectEq (gBytes.map fun bs => bs.map fun | .int v => v.toNat | _ => 999)
        (some ([1, 0, 0, 0, 2, 0, 0, 0] ++ List.replicate 12 0 ++ [5, 0, 0, 0]))
      let eBytes := p.globals.toList.getLast?.bind fun (g : GlobalVar) => initBytes L 0 g 24
      expectEq (eBytes.map fun bs => bs.map fun | .int v => v.toNat | _ => 999) (some (List.replicate 24 0))
      expectEq (p.globals.toList.map fun (g : GlobalVar) => constObj g.type) [false, true, false]
  trivial

/-- `&a[2]` and `&a[2][0]` as static initialisers of `int a[2][3]`. -/
def src4 : String := "int a[2][3]; int (*p)[3] = &a[2]; int *q = &a[2][0];"

/-- **One-past row addresses in static initialisers**: the frontend
flattens `&a[2]` and `&a[2][0]` to the same relocation, `a + 24`, so the
flattened items alone (`InitAddrsOK`) cannot tell them apart; the typed
initialisers it keeps, which `InitExprsOK` evaluates (C17 6.6p9), differ
as at block scope: `&*(a + 2)` with no row decay (`row_addr_one_past`),
and `&*(*(a + 2) + 0)`, which decays the row one past the end
(`row_decay_one_past`, more defined than C17 6.5.6p8, `c17-160`; the
rules are the same in the static context, `staticCtx`, which has no
activation: `static_row_one_past_decays`). -/
theorem frontend_static_one_past : True := by
  run_tac do
    match parse src4 with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p =>
      let gs := p.globals.toList.filter fun (g : GlobalVar) => g.init.isSome
      unless (gs.map fun (g : GlobalVar) => g.init.map (·.flat.toList)) == [some [.addr "a" 24], some [.addr "a" 24]] do
        throwError "the flattened items are not both a + 24"
      expectEq (gs.map fun (g : GlobalVar) => (g.init.map fun i => (staticScalars i.typed).map shape).getD [])
        [["&(*(add12(decay(a):ptr([3]int), 2)):[3]int)"],
          ["&(*(add4(decay(*(add12(decay(a):ptr([3]int), 2)):[3]int):ptr(int), 0)):int)"]]
  trivial

/-! ### At startup: `int a[2][3]; int *q = &a[2][0];` -/

def aVarG : Ast.Expr := .mk (.var (.global "a")) mat .lvalue default
def decayG : Ast.Expr := .mk (.conv .arrayDecay aVarG false false []) rowPtrTy .rvalue default
def rowAddG : Ast.Expr := .mk (.ptrAdd decayG (ex (.intConst 2)) 12 false) rowPtrTy .rvalue default
def rowG : Ast.Expr := .mk (.deref rowAddG true) row3 .lvalue default
def rowDecayG : ExprNode := .conv .arrayDecay rowG false false []
def elemG : Ast.Expr := .mk (.ptrAdd (.mk rowDecayG ptrTy .rvalue default) (ex (.intConst 0)) 4 false) ptrTy .rvalue default
/-- `&a[2][0]`, as the frontend keeps it (`frontend_static_one_past`). -/
def qExpr : Ast.Expr := .mk (.addrOf (.mk (.deref elemG true) intTy .lvalue default)) ptrTy .rvalue default

def gMat : GlobalVar := { gv "a" .external .tentative with type := mat, align := 16 }
def qInit : GlobalInit := { typed := .scalar qExpr, flat := #[.addr "a" 24] }
def gQ : GlobalVar := { gv "q" .external .definition with type := ptrTy, align := 8, init := some qInit }
def unitQ : Program :=
  { target := "x86_64-linux", composites := #[], enums := #[], strings := #[], globals := #[gMat, gQ], functions := #[] }
def LQ : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitQ] }

/-- **`int *q = &a[2][0];` at startup** (C17 6.6p9): its typed
initialiser evaluates `a + 2`, one past the last row, then decays the
row there, which steps in the static context (`staticCtx`, which has no
activation) as at block scope (`row_decay_one_past`): the decay asks no
bytes, so `*(a + 2) + 0` and `&` give the pointer 24 bytes into `a`, the
relocation the frontend flattens it to and the one `&a[2]` has
(`row_addr_one_past`). An evaluation of the whole initialiser to that
value (a witness, not `InitExprsOK`, which quantifies over every
evaluation). More defined than C17 6.5.6p8 (docs/C-SEMANTICS.md,
`c17-160`). -/
theorem static_row_one_past_decays :
    ∃ fp m', RedStar (staticCtx LQ 0) (.src qExpr) matObj (.val (.ptr (.blk 0 24 .whole)) fp) m' := by
  have hres : LQ.resolve 0 "a" = some 0 := by decide
  have hb : matObj.blocks 0 = some (blk0 (fixTy mat) 24 16 (.object true) .unit none false) := rfl
  exact ⟨_, _,
      .step .here (.unfold rfl)
      (.step (.kid (i := 0) rfl .here) (.unfold rfl)
      (.step (.kid (i := 0) rfl (.kid (i := 0) rfl .here)) (.unfold rfl)
      (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here))) (.unfold rfl)
      (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))) (.unfold rfl)
      (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))))
        (.unfold rfl)
      (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl
          (.kid (i := 0) rfl .here)))))) (.unfold rfl)
      (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl
          (.kid (i := 0) rfl (.kid (i := 0) rfl .here))))))) (.globalVar hres)
      (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl
          (.kid (i := 0) rfl .here))))))
        (.arrayDecay rfl (.blk hb rfl rfl (by decide) (aligned_mat 0 (by decide))))
      (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl
          (.kid (i := 1) rfl .here)))))) .intConst
      (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))))
        (.ptrAdd noConflict_nil2 (.blk hb rfl rfl (by decide) (by decide) (by decide)))
      (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))) .deref
      (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))
        (.arrayDecay rfl (.blk hb rfl rfl (by decide) (aligned_mat 24 (by decide))))
      (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 1) rfl .here))) .intConst
      (.step (.kid (i := 0) rfl (.kid (i := 0) rfl .here))
        (.ptrAdd noConflict_nil2 (.blk hb rfl rfl (by decide) (by decide) (by decide)))
      (.step (.kid (i := 0) rfl .here) .deref
      (.step .here .addrOf .refl))))))))))))))))⟩

end VerifiedCC.C.SemTestsMultidim
