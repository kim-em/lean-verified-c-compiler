/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsLinkAttrs
import VerifiedCCSpec.Correctness

/-!
# `ForeignFor`'s commons fields at the premise level (issue #1076)

Tests of three fields of `Main.ForeignFor` (docs/design/COMMONS.md,
section 3), each stated here by a local copy of the field's proposition,
tied to the field by an `example` that projects it (so the copy is the
field's type, by definition), over source units (ASTs) and foreign
components:

* **`providersApart`**: one foreign `.data` piece labels `x` at `a` and
  `y` at `a + 4`. Against `EXT int x; EXT int y;` (two four-byte
  needs) the extents are apart (`apart_two_ints`); against
  `EXT int x[2]; EXT int y;` (an eight-byte need at `a`) they
  overlap, and the field refuses the foreign components
  (`apart_eight_refused`, so `not_foreignFor_eight`);
* **`commonValid`**: a foreign common request that is weak, of size
  zero, of an alignment that is not a power of two, or that names a
  label of its component fails `Link.SymDef.commonValid`, and the field
  refuses it (`commonValid_*`); the valid `.comm c,4,4` passes
  (`commonValid_ok`);
* **`defsApart`**: a foreign `.comm u1.slot,4,4`, a definition with no
  label in the link's input, is of a name in the compiler's namespace
  (`Reserved`, unit tag `u1`), and the field refuses it
  (`defsApart_tag_refused`), as it does a regular `.Lvx`
  (`defsApart_lv_refused`); `.comm slot,4,4` passes (`defsApart_ok`).

The inherited-size case (an unsized input definition fits no positive
storage need; an explicitly sized one does) is `ProviderFitTests.unsized` and
`ProviderFitTests.sized`.

`EXT` in these comments stands for the C storage-class specifier that the
audit forbids spelling in Lean source (C17 6.7.1). Every declaration
written with it here is at file scope with no earlier declaration of its
name in view, so it has external linkage (C17 6.2.2p4; after a visible
declaration with internal linkage it would take that linkage instead).
-/

namespace VerifiedCC.Main.ForeignForTests

open VerifiedCC.Target LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsLinkAttrs

/-- The options of each test unit. -/
def o : Compile.Opts :=
  { debugLines := false, debugPrefixMap := [], unitTag := "u1", profile := VerifiedCC.C.Profile.base,
    codeModel := .nonPic }

/-! ## `providersApart` -/

/-- `ForeignFor.providersApart`'s proposition. -/
def ApartOf (units : List (Compile.Opts × Ast.Program)) (foreign : List Link.Component) : Prop :=
  ∀ n ∈ interfaceNames units, ∀ m ∈ interfaceNames units, n ≠ m →
    ∀ sz al w sz' al' w' a a', need units n = some (.storage sz al w) → need units m = some (.storage sz' al' w') →
      ForeignAt units foreign n a → ForeignAt units foreign m a' → a + sz ≤ a' ∨ a' + sz' ≤ a

example {units foreign commons envRet prof} (h : ForeignFor units foreign commons envRet prof) :
    ApartOf units foreign := h.providersApart

/-- `int *`. -/
def intPtr : QualType := .mk (.pointer intTy) {} none

/-- `return v;` for the `int` `v`, as the frontend gives it: the load of
the lvalue `v` (lvalue conversion, C17 6.3.2.1p2). -/
def retScalar (v : String) : Stmt :=
  .ret (some (.mk (.conv .lvalue (.mk (.var (.global v)) intTy .lvalue default) false false []) intTy .rvalue default))

/-- `return v[0];` for the `int[2]` `v`, as the frontend gives it: the
array's decay to a pointer to its first element (C17 6.3.2.1p3), plus
`0` (scaled by 4), the subscript's indirection and its load (6.5.2.1p2). -/
def retElem0 (v : String) : Stmt :=
  let decay : Ast.Expr :=
    .mk (.conv .arrayDecay (.mk (.var (.global v)) (fxArr intTy 2) .lvalue default) false false []) intPtr .rvalue default
  let add : Ast.Expr := .mk (.ptrAdd decay (.mk (.intConst 0) intTy .rvalue default) 4 false) intPtr .rvalue default
  .ret (some (.mk (.conv .lvalue (.mk (.deref add true) intTy .lvalue default) false false []) intTy .rvalue default))

/-- `int name(void) { body }`. -/
def fnOf (name : String) (body : Stmt) : FunctionDecl :=
  { fd name .external .external (some { mainRet0 with body := body }) with type := mainTy }

/-- `int name(void) { return v; }`: a function that reads the `int` `v`. -/
def reader (name v : String) : FunctionDecl := fnOf name (retScalar v)

/-- `int name(void) { return v[0]; }`: a function that reads the array `v`. -/
def readerElem (name v : String) : FunctionDecl := fnOf name (retElem0 v)

/-- `EXT int x; EXT int y;`, both read. -/
def uInts : List (Compile.Opts × Ast.Program) :=
  [(o, unitOf #[gv "x" .external .declaration, gv "y" .external .declaration] #[reader "g" "x", reader "h" "y"])]

/-- `EXT int x[2]; EXT int y;`, both read. -/
def uEight : List (Compile.Opts × Ast.Program) :=
  [(o, unitOf #[{ gv "x" .external .declaration with type := fxArr intTy 2 }, gv "y" .external .declaration]
    #[readerElem "g" "x", reader "h" "y"])]

/-- One foreign `.data` piece of 8 bytes at `0x2000`, labelling `x` at
`0x2000` and `y` at `0x2004`, each a strong four-byte object. -/
def pXY : Link.Piece := Link.opaquePiece .data 0x2000 8 [("x", 0), ("y", 4)]

def fXY : Link.Component where
  relro := []
  foreign := true
  pieces := [pXY]
  defs := [{ name := "x", func := false, size := 4 }, { name := "y", func := false, size := 4 }]

theorem names_eight_x : "x" ∈ interfaceNames uEight := List.elem_iff.mp (by decide +kernel)
theorem names_eight_y : "y" ∈ interfaceNames uEight := List.elem_iff.mp (by decide +kernel)

theorem need_ints_x : need uInts "x" = some (.storage 4 4 true) := by decide +kernel
theorem need_ints_y : need uInts "y" = some (.storage 4 4 true) := by decide +kernel
theorem need_eight_x : need uEight "x" = some (.storage 8 4 true) := by decide +kernel
theorem need_eight_y : need uEight "y" = some (.storage 4 4 true) := by decide +kernel

/-- The labels of `pXY`, with their addresses. -/
theorem pXY_labels :
    pXY.withAddrs.filterMap (fun e => match e.2.directive with | .label l => some (l, e.1) | _ => none) =
      [("x", 0x2000), ("y", 0x2004)] := by decide +kernel

theorem labelAt_pXY {n : Label} {a : Nat} (h : LabelAt pXY n a) : (n, a) = ("x", 0x2000) ∨ (n, a) = ("y", 0x2004) := by
  obtain ⟨sz, hm⟩ := h
  have : (n, a) ∈ pXY.withAddrs.filterMap (fun e => match e.2.directive with | .label l => some (l, e.1) | _ => none) :=
    List.mem_filterMap.mpr ⟨_, hm, rfl⟩
  rw [pXY_labels] at this
  simpa using this

/-- Where `fXY` labels a name, for any units. -/
theorem foreignAt_fXY {units : List (Compile.Opts × Ast.Program)} {n : Label} {a : Nat}
    (h : ForeignAt units [fXY] n a) : (n, a) = ("x", 0x2000) ∨ (n, a) = ("y", 0x2004) := by
  obtain ⟨x, c, p, -, -, hc, hp, hl⟩ := h
  have hc' : c = fXY := by simpa using List.mem_of_getElem? hc
  subst hc'
  have hp' : p = pXY := by simpa [fXY] using hp
  subst hp'
  exact labelAt_pXY hl

/-- **Two four-byte needs at `a` and `a + 4` are apart.** -/
theorem apart_two_ints : ApartOf uInts [fXY] := by
  intro n hn m hm hne sz al w sz' al' w' a a' hk hk' ha ha'
  rcases foreignAt_fXY ha with h | h <;> rcases foreignAt_fXY ha' with h' | h' <;>
    simp only [Prod.mk.injEq] at h h' <;> obtain ⟨rfl, rfl⟩ := h <;> obtain ⟨rfl, rfl⟩ := h'
  · exact absurd rfl hne
  · rw [need_ints_x, Option.some.injEq, Need.storage.injEq] at hk; omega
  · rw [need_ints_x, Option.some.injEq, Need.storage.injEq] at hk'; omega
  · exact absurd rfl hne

/-- `x` and `y` resolve to `fXY`'s rows. -/
theorem foreignAt_eight_x : ForeignAt uEight [fXY] "x" 0x2000 :=
  ⟨⟨1, "x", 0⟩, fXY, pXY, by decide +kernel, by decide, rfl, List.mem_singleton_self _,
    ⟨0, by simp [pXY, Link.Piece.withAddrs, Link.opaquePiece, Link.blank]⟩⟩

theorem foreignAt_eight_y : ForeignAt uEight [fXY] "y" 0x2004 :=
  ⟨⟨1, "y", 0⟩, fXY, pXY, by decide +kernel, by decide, rfl, List.mem_singleton_self _,
    ⟨0, by simp [pXY, Link.Piece.withAddrs, Link.opaquePiece, Link.blank]⟩⟩

/-- **An eight-byte need at `a` meets `y` at `a + 4`**: the field refuses
the foreign components. -/
theorem apart_eight_refused : ¬ ApartOf uEight [fXY] := by
  intro h
  have := h "x" names_eight_x "y" names_eight_y (by decide) 8 4 true 4 4 true
    0x2000 0x2004 need_eight_x need_eight_y foreignAt_eight_x foreignAt_eight_y
  omega

theorem not_foreignFor_eight {commons envRet prof} : ¬ ForeignFor uEight [fXY] commons envRet prof :=
  fun h => apart_eight_refused h.providersApart

/-! ## `commonValid` -/

/-- `ForeignFor.commonValid`'s proposition. -/
def CommonValidOf (foreign : List Link.Component) : Prop := ∀ c ∈ foreign, ∀ d ∈ c.defs, d.commonValid c = true

instance (foreign : List Link.Component) : Decidable (CommonValidOf foreign) := by
  unfold CommonValidOf; infer_instance

example {units foreign commons envRet prof} (h : ForeignFor units foreign commons envRet prof) :
    CommonValidOf foreign := h.commonValid

/-- A foreign component whose only row is `d`, with the labels `ls` in
one empty `.bss` piece. -/
def fOne (d : Link.SymDef) (ls : List Label := []) : Link.Component where
  relro := []
  foreign := true
  pieces := [Link.opaquePiece .bss 0x3000 0 (ls.map (·, 0))]
  defs := [d]

/-- `.comm c,4,4` -/
def cc : Link.SymDef := { name := "c", func := false, size := 4, form := .common 4 }

theorem commonValid_ok : CommonValidOf [fOne cc] := by decide +kernel
theorem commonValid_weak : ¬ CommonValidOf [fOne { cc with weak := true }] := by decide +kernel
theorem commonValid_func : ¬ CommonValidOf [fOne { cc with func := true }] := by decide +kernel
theorem commonValid_size0 : ¬ CommonValidOf [fOne { cc with size := 0 }] := by decide +kernel
theorem commonValid_align3 : ¬ CommonValidOf [fOne { cc with form := .common 3 }] := by decide +kernel
theorem commonValid_align0 : ¬ CommonValidOf [fOne { cc with form := .common 0 }] := by decide +kernel
theorem commonValid_label : ¬ CommonValidOf [fOne cc ["c"]] := by decide +kernel

/-- The field refuses an invalid common, whatever the units. -/
theorem not_foreignFor_weak_common {units commons envRet prof} :
    ¬ ForeignFor units [fOne { cc with weak := true }] commons envRet prof :=
  fun h => commonValid_weak h.commonValid

/-! ## `defsApart` -/

/-- `ForeignFor.defsApart`'s proposition. -/
def DefsApartOf (units : List (Compile.Opts × Ast.Program)) (foreign : List Link.Component) : Prop :=
  ∀ c ∈ foreign, ∀ d ∈ c.defs, ¬ Reserved units d.name

example {units foreign commons envRet prof} (h : ForeignFor units foreign commons envRet prof) :
    DefsApartOf units foreign := h.defsApart

/-- `EXT int x;`, read, in unit `u1`. -/
def uX : List (Compile.Opts × Ast.Program) := [(o, unitOf #[gv "x" .external .declaration] #[reader "g" "x"])]

theorem reserved_tag : Reserved uX "u1.slot" :=
  Or.inr (Or.inr ⟨_, List.mem_singleton_self _, by rw [String.startsWith_string_iff]; decide⟩)
theorem reserved_lv : Reserved uX ".Lvx" := Or.inl (by rw [String.startsWith_string_iff]; decide)

theorem not_reserved_slot : ¬ Reserved uX "slot" := by
  rintro (h | ⟨s, hs, h⟩ | ⟨u, hu, h⟩)
  · exact absurd h (by rw [String.startsWith_string_iff]; decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> exact absurd h (by rw [String.startsWith_string_iff]; decide)
  · simp only [uX, List.mem_singleton] at hu; subst hu; exact absurd h (by rw [String.startsWith_string_iff]; decide)

/-- **A foreign `.comm u1.slot,4,4`** has no label among the input's,
but its name is the compiler's: refused. -/
theorem defsApart_tag_refused : ¬ DefsApartOf uX [fOne { cc with name := "u1.slot" }] :=
  fun h => h _ (List.mem_singleton_self _) _ (List.mem_singleton_self _) reserved_tag

/-- A regular foreign `.Lvx` is refused too. -/
theorem defsApart_lv_refused : ¬ DefsApartOf uX [fOne { name := ".Lvx", func := false, size := 4 } [".Lvx"]] :=
  fun h => h _ (List.mem_singleton_self _) _ (List.mem_singleton_self _) reserved_lv

/-- The control: `.comm slot,4,4`. -/
theorem defsApart_ok : DefsApartOf uX [fOne { cc with name := "slot" }] := by
  intro c hc d hd
  simp only [List.mem_singleton] at hc; subst hc
  simp only [fOne, List.mem_singleton] at hd; subst hd
  exact not_reserved_slot

theorem not_foreignFor_tag_common {commons envRet prof} :
    ¬ ForeignFor uX [fOne { cc with name := "u1.slot" }] commons envRet prof :=
  fun h => defsApart_tag_refused h.defsApart

end VerifiedCC.Main.ForeignForTests
