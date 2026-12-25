/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.StartSize
import VerifiedCC.Proof.Lower.VolWhole
import VerifiedCC.Proof.Lower.DesigMem
import VerifiedCC.Proof.Lower.Admit
import VerifiedCC.Proof.Lower.CommonsAt

/-!
# A volatile byte of the layout inside a startup block is the block's (`vols_correspond`)

A byte of the layout's volatile ranges (`Open.volRangesOf`) inside the
startup block of a static object, at the address the layout gives the
object's symbol, is a volatile byte of the block. The range is the
extent of a kept global `g` with a volatile part (`volEntry_of`);
under the pipeline's and the loaded link's premises, distinct symbols of
the units (`Bridge.symsOf`, at the sizes it gives them) have disjoint
extents (`Proof.Emit.disjoint_of`), and the
block's symbol has the block's size
among the units' symbols (`startSize_at`; a string literal's,
`lit_symsOf_at`), so the block is `g`'s object (a literal's symbol is no
global's, `lit_ne_symOf`). Every byte of its startup block is then
volatile (`volHit_initBlock`, `Block.VolBits`): the block has the type of
a complete declaration of the symbol (the definition's, or for an object
no unit defines one of the declarations'), of the block's size, and
every bit of it is volatile when the symbol's declarations are volatile
throughout (`VolsCoveredAt`). That is a hypothesis of `vols_correspond`
(`VolsCovered`), discharged at the composition point (`volsCovered`):
the lowering admits only volatile globals of the shape
`Compile.volScopeB` accepts (non-enumerated integer (`.int`) and
pointer scalars, and arrays of fixed length of them; `Proof.Iface.global_volScope`), every declaration
compatible with one of those has a volatile part
(`hasVolatile_of_compat`), and one that has a size (`C.typedSize`) has
the same size and a volatile leaf at every bit
(`volsCoveredAt_of_volScope`).
-/

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Main

variable {prof : VerifiedCC.Target.Link.Profile}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem VerifiedCC.Target VerifiedCC.IR VerifiedCC.Compile
  VerifiedCC.Compile.Lower VerifiedCC.Backend
open VerifiedCC.Proof.Lower.VolWhole (hasVolatile_of_compat)

/-- The object type of the declaration `d` (its type in its unit's
tables): the type a startup block of the declaration's type has
(`C.Linked.declTy`). -/
def declObj (S : C.Linked) (d : Nat × GlobalVar) : C.ObjType :=
  ⟨S.target, d.1, S.comps d.1, S.enums d.1, d.2.type⟩

/-- **The declarations of `s` are volatile throughout**: every
declaration of the object `s` that has a size (`C.typedSize`, in its
unit's tables) has a size `n` that some declaration's `C.objSize` also
gives, and every bit of its `n` bytes is volatile (`C.VolatileAt`, at
the declaration's type in its unit's tables). The size witness is what
ties `n` to a startup block's size (`volHit_initBlock`): a block of an
object no unit defines (`InitBlock.objEnv`) has the size of every
declaration `objSize` sizes, so `n`; a block of a definition has the
definition's own `objSize`, which is its `typedSize`. -/
def VolsCoveredAt (S : C.Linked) (s : C.Sym) : Prop :=
  ∀ d ∈ S.objDecls s, (C.typedSize S.target (S.comps d.1) (S.enums d.1) d.2.type.ty).isSome = true →
    ∃ n, C.typedSize S.target (S.comps d.1) (S.enums d.1) d.2.type.ty = some n ∧
      (∃ d' ∈ S.objDecls s, C.objSize S.target (S.comps d'.1) (S.enums d'.1) d'.2.type.ty = some n) ∧
      ∀ j < n, ∀ k < 8,
        C.VolatileAt .empty (declObj S d) n j k

/-- **The startup block of an object whose declarations are volatile
throughout is volatile throughout**: in a well-formed link
(`C.Linked.WF`), every byte of the startup block of `s` (`C.InitBlock`)
is a volatile byte (`Block.VolBits`), when `s` is an object (`hd`) whose
declarations are volatile throughout (`VolsCoveredAt`): the block has the type of one of
them (the definition's, or for an object no unit defines one of the
declarations' that has a size), of the block's size. -/
theorem volHit_initBlock {S : C.Linked} (hwf : S.WF) {s : C.Sym} (hs : s ∈ S.syms) {blk : C.Block}
    (hib : C.InitBlock S s blk) {d₀ : Nat × GlobalVar} (hd : d₀ ∈ S.objDecls s) (hcov : VolsCoveredAt S s) {i : Nat} (hi : i < blk.size) :
    blk.VolBits i 1 (fun _ => 255) := by
  have hfun : S.funDecls s = [] := by
    rcases hwf.oneKind s hs with h | h
    · rw [h] at hd; cases hd
    · exact h
  -- The declaration whose type the block has, of the block's size.
  obtain ⟨d, -, hty, hva⟩ : ∃ d ∈ S.objDecls s, blk.ty = S.declTy d.1 d.2.type ∧
      ∀ j < blk.size, ∀ k < 8,
        C.VolatileAt .empty (declObj S d) blk.size j k := by
    cases hib with
    | fnUnit hd' =>
      unfold C.Linked.funDefs at hd'
      rw [hfun] at hd'; cases hd'
    | fnEnv hdecl => exact absurd hfun hdecl
    | @objUnit u₀ g₀ n₀ bs _ hd₀ hsz _ hsize _ _ _ _ hty =>
      have hdef : (u₀, g₀) ∈ S.objDecls s := (C.Linked.mem_objDefs (hd₀ ▸ List.mem_singleton_self _)).1
      have hts := Proof.CStep.typedSize_of_objSize (es := S.enums u₀) _ (hsize ▸ hsz)
      obtain ⟨n, hn, -, hva⟩ := hcov _ hdef (by rw [hts]; rfl)
      rw [hts] at hn; cases hn
      exact ⟨_, hdef, hty, hva⟩
    | objEnv _ _ hsizes _ _ _ _ _ hty =>
      obtain ⟨d, hdd, hty, hts⟩ := hty
      obtain ⟨n, -, ⟨d', hd', hn'⟩, hva⟩ := hcov d hdd hts
      have := hsizes d' hd' n hn'
      subst this
      exact ⟨d, hdd, hty, hva⟩
  refine ⟨i, 0, Nat.le_refl _, by omega, by simp, ?_⟩
  unfold C.Block.VolatileAt
  rw [hty]
  exact ⟨hi, hva i hi 0 (by decide)⟩

/-- **The declarations of an admitted volatile object are volatile
throughout**: in a well-formed link, for a declaration `(u, g)` of `s`
whose type has a volatile part (`C.hasVolatile`) and is one the lowering
admits (`Compile.volScopeB`: non-enumerated integer (`.int`) and pointer
scalars and arrays of fixed length of them), every declaration of `s` is compatible with it
(`Linked.WF.sameObjType`, C17 6.2.7p2), so has a volatile part
(`hasVolatile_of_compat`) and, when it has a size, `g`'s size
(`Proof.Lower.VolWhole.typedSize_of_compat_volScope`), and every bit of its bytes is
volatile (`VolWhole.volatileAt_of_volScope`). This holds whatever the
other declarations' units are, an unused declaration included: the
slice's type check of a global (`Slice.checkGlobal`) runs on every
definition (`Slice.defsCheck`) but on a declaration that is not a
definition only when its unit refers to it (`Slice.checkAt`),
but `objDecls` lists it, `Linked.WF.sameObjType` compares it, and the
startup block of an object no unit defines may have its type. -/
theorem volsCoveredAt_of_volScope {S : C.Linked} (hwf : S.WF) {s : C.Sym} (hs : s ∈ S.syms)
    {u : Nat} {g : GlobalVar} (hd : (u, g) ∈ S.objDecls s) (hv : C.hasVolatile g.type = true)
    (hsc : volScopeB constCoverFuel g.type = true) : VolsCoveredAt S s := by
  intro d hdd hts
  obtain ⟨hcvr, R, -, -, hc⟩ := hwf.sameObjType s hs (u, g) hd d hdd
  have hE : ∀ e k, (S.enumRel u d.1).right e = some k →
      C.typedSize S.target (S.comps d.1) (S.enums d.1) (.enum e) = some (S.target.intLayout k).size := by
    intro e k he
    simp only [C.Linked.enumRel, C.Linked.enumInt] at he
    simp [C.typedSize, C.layoutSize, C.scalarSize, he]
  have hn := Proof.Lower.VolWhole.typedSize_of_compat_volScope (cs' := S.comps u) (es' := S.enums u) hE constCoverFuel hsc hc hts
  obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.1 hts
  refine ⟨n, hn', ⟨(u, g), hd, hn ▸ hn'⟩, fun j hj k hk => ?_⟩
  have hq := congrArg Quals.volatile hcvr
  exact Proof.Lower.VolWhole.volatileAt_of_volScope hsc hc (hasVolatile_of_compat hq hc hv) hn' hj hk

/-- **Every volatile object the pipeline lowers is covered**: for a
global `g` of unit `u` that the lowering keeps and lowers
(`Lower.global`) with a volatile part (`C.hasVolatile`), the declarations
of its symbol are volatile throughout (`VolsCoveredAt`), so every byte of
its startup block is volatile (`volHit_initBlock`). The gap this closes:
a volatile union whose members are all unnamed bit-fields (`union U {
int : 3; }`, of size 1 in GCC's default x86-64 System V layout; C17
6.7.2.1p8 leaves a member list with no named member undefined) has, in
the model, bytes with no leaf (`C.Leaf`), so not volatile, while the layout marks its whole extent volatile;
the lowering admits only the volatile objects `Compile.volScopeB`
accepts (`Proof.Iface.global_volScope`), and every declaration
compatible with one of those is volatile throughout
(`volsCoveredAt_of_volScope`). -/
def VolsCovered (units : List (Opts × Ast.Program)) (foreign : List Link.Component) : Prop :=
  ∀ (u : Nat) (P : Ast.Program) (g : GlobalVar) (y : Lc.Global), (units.map (·.2))[u]? = some P →
    g ∈ P.globals.toList → Proof.Iface.kept P g = true → Lower.global Target.x86_64_linux P.composites P.enums g = .ok y →
    C.hasVolatile g.type = true → C.symOf u g.symbol g.linkage ∈ (srcAt .x86_64_linux units foreign).syms →
    VolsCoveredAt (srcAt .x86_64_linux units foreign) (C.symOf u g.symbol g.linkage)

/-- `VolsCovered`, from the shape of the volatile globals the lowering
admits (`Proof.Iface.global_volScope`) and the link's compatible
declarations (`volsCoveredAt_of_volScope`), of the entry `srcAt` makes
of the global, of its type (`Proof.Iface.linkRw_srcAt`). -/
theorem volsCovered {units : List (Opts × Ast.Program)} {foreign : List Link.Component}
    (hwf : (srcAt .x86_64_linux units foreign).WF) : VolsCovered units foreign :=
  fun _ _ g _ hP hg _ hgy hv hs =>
    have hS := Proof.Iface.linkRw_srcAt units foreign
    volsCoveredAt_of_volScope hwf hs (hS.mem_objDecls hP hg) (by rw [hS.rw.type]; exact hv)
      (by rw [hS.rw.type]; exact Proof.Iface.global_volScope hgy hv)

/-- **A volatile byte of the layout inside a startup block is a volatile byte of the block**
(`Bridge.StartBlock`'s `vol`, so `Bridge.VolAt` at startup): for the
pipeline's emitted units, linked and loaded with the units' interface,
a byte of a volatile range inside the block of a static object of a
startup memory, at the address the layout gives the object's symbol, is
a volatile byte of the block (`Block.VolBits`), given the coverage of
those objects (`VolsCovered`). The other premises are those of its
call sites: the link's placement (distinct symbols of the units at
disjoint extents, `Proof.Emit.disjoint_of`) ties the range to the object whose label it is
the extent of (`volEntry_of`), and the startup memory (`C.InitMem`)
gives that object's volatile bytes (`volHit_initBlock`). -/
theorem vols_correspond {prof : Link.Profile} {units : List (Opts × Ast.Program)} {lcs objs} {bases : List (List Nat)}
    {commons : List (_root_.Label × Nat)} {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked} {st : Link.Linked.Stack}
    {s₀ : MachineState} (hp : Pipeline units lcs objs) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : X64.Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.linkWith commons ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet prof = .ok L)
    (hwf : (srcAt .x86_64_linux units foreign).WF) (hld : Open.LinkLoaded L st (ifaceAt .x86_64_linux units foreign) s₀ prof)
    (hos : Proof.Iface.OneStrong units foreign)
    {m₀ : C.Mem} (hm : C.InitMem (srcAt .x86_64_linux units foreign) m₀) (hcov : VolsCovered units foreign) :
    ∀ (b : C.BlockId) (s : C.Sym) (blk : C.Block) (a i : Nat), (srcAt .x86_64_linux units foreign).statics[b]? = some s →
      m₀.blocks b = some blk → (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)).symAddr s = some a →
      i < blk.size → (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)).volB (a + i) = true →
      blk.VolBits i 1 (fun _ => 255) := by
  intro bk s blk a i hsb hbk ha hi hx
  have hl : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
  have he := (emit_of_pipeline hp).1
  have hlen := (emit_of_pipeline hp).2
  have hI := iface_lower units foreign lcs objs hp hwf
  obtain ⟨u, P, U, g, y, a', hP, hU, hg, hv, hk, hgy, hy, hmem, ha', h1, h2⟩ :=
    volEntry_of hp hb hbs hf hL hwf hld hos hx
  have hdis := Proof.Emit.disjoint_of he hlen hb hbs hf (linkOut_of_pipeline hp hf hL) hld hI (commEnv_lower hp hos hwf)
  -- The block's symbol is the global's: their extents meet at `a + i`.
  have hsame : ∀ n, (s, n) ∈ Bridge.symsOf (middles (units.map (·.1)) lcs) → i < n → s = C.symOf u g.symbol g.linkage :=
    fun n hn hin => Classical.byContradiction fun hne =>
      hdis s n _ y.size a a' hn hmem hne ha ha' ⟨by omega, by omega⟩
  cases hsy : (srcAt .x86_64_linux units foreign).syms[bk]? with
  | some s' =>
    rw [Proof.Lower.statics_getElem?_syms hsy] at hsb
    cases hsb
    have hs : s ∈ (srcAt .x86_64_linux units foreign).syms := List.mem_of_getElem? hsy
    obtain ⟨blk', hb', hib, -⟩ := hm.blocks bk s hsy
    rw [hbk] at hb'; cases hb'
    have hsize := startSize_at (os := units.map (·.1)) hl hwf s hs blk hib
    have he' := hsame _ hsize hi
    subst he'
    exact volHit_initBlock hwf hs hib ((Proof.Iface.linkRw_srcAt units foreign).mem_objDecls hP hg)
      (hcov u P g y hP hg hk hgy hv hs) hi
  | none =>
    rw [Proof.Lower.statics_lit hsy] at hsb
    obtain ⟨x, hx', rfl⟩ := Option.map_eq_some_iff.1 hsb
    obtain ⟨blk', hb', hS, -⟩ := hm.strs _ x hx'
    have hlen' : (srcAt .x86_64_linux units foreign).syms.length ≤ bk := List.getElem?_eq_none_iff.1 hsy
    rw [Nat.add_sub_cancel' hlen', hbk] at hb'; cases hb'
    have hlit := lit_symsOf_at (os := units.map (·.1)) hl (List.mem_of_getElem? hx')
    have hsz' : blk.size = x.2.units.size * C.unitSize Target.x86_64_linux x.2.elem := hS.size
    rw [← hsz'] at hlit
    have he' := hsame _ hlit hi
    obtain ⟨Px, hPx, hd⟩ := strs_mem_at (List.mem_of_getElem? hx')
    obtain ⟨Ux, -, hlowx⟩ := Proof.Iface.lower_get_left hl hPx
    exact absurd he' (Proof.Iface.lit_ne_symOf hPx hP hlowx hd (.inl ⟨g, hg, rfl⟩))


/-- **Every volatile bit of a startup block is in the layout's volatile
bytes** (`Bridge.StartBlock`'s `cover`, so `Bridge.VolCover` at startup;
docs/design/ATOMICS.md, A5-1c-iii), the converse of `vols_correspond`:
for the pipeline's emitted units, linked and loaded with the units'
interface, a volatile bit (`Block.VolatileAt`) at byte `j` of the block
of a static object at the address the layout gives its symbol has
`a + j` in a volatile range. A block with a volatile bit has a declared
type with a volatile part itself (`Proof.Lower.volDeclOK_init`, with
`Admit` of every unit of `srcAt`, `admit_of_intake`): a structure or
union with a volatile member, or an array of them, and no volatile
qualifier of its own (`C.hasVolatile` does not look into members) is
one the slice refuses (`Slice.checkComps`' `compOk` and `memberOk`
refuse a volatile member of a structure or union an object of the
unit has, so a kept global's type is `Good`, `VolFree.noVolTy_good`),
and an object no unit defines has a block of one of its declarations'
types, compatible with a kept one (`VolFree.kept_decl`,
`C.Linked.WF.sameObjType`), which has a volatile part too
(`VolFree.compat_transfer`). That kept declaration is in the interface's
volatile objects (`Open.volsOf`), at its symbol's address, for its
lowered size (`volEntry_at`), which is the block's (`startSize_at`,
`Proof.Emit.oneSize_of`). A string literal's block has no volatile part. -/
theorem vols_cover {units : List (Opts × Ast.Program)} {lcs objs}
    {foreign : List Link.Component} {L : Link.Linked} {st : Link.Linked.Stack}
    (hp : Pipeline units lcs objs) (hwf : (srcAt .x86_64_linux units foreign).WF)
    {m₀ : C.Mem} (hm : C.InitMem (srcAt .x86_64_linux units foreign) m₀) :
    ∀ (b : C.BlockId) (s : C.Sym) (blk : C.Block) (a j k : Nat), (srcAt .x86_64_linux units foreign).statics[b]? = some s →
      m₀.blocks b = some blk → (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)).symAddr s = some a →
      blk.VolatileAt j k → (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)).volB (a + j) = true := by
  intro bk s blk a j k hsb hbk ha hv
  have hl : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
  have hI := iface_lower units foreign lcs objs hp hwf
  have hD := Proof.Lower.volDeclOK_init hwf (Proof.Lower.retainedOK_srcAt hp.1)
    (fun _ _ hP => Proof.Lower.admit_of_intake (Proof.Lower.VolFree.inSlice_of_lowers (Proof.Lower.lowersAt_srcAt hp.1) hP)) hm
  have hv' := hv
  unfold C.Block.VolatileAt at hv'
  cases hty : blk.ty with
  | untyped => rw [hty] at hv'; exact hv'.elim
  | unknown => rw [hty] at hv'; exact hv'.elim
  | declared O =>
  rw [hty] at hv'
  obtain ⟨hj, -⟩ := hv'
  have hvO : C.hasVolatile O.type = true := by
    rcases hD bk blk O hbk hty with h | h
    · exact absurd hv (h j k)
    · exact h
  cases hsy : (srcAt .x86_64_linux units foreign).syms[bk]? with
  | none =>
    exfalso
    rw [Proof.Lower.statics_lit hsy] at hsb
    obtain ⟨x, hx', rfl⟩ := Option.map_eq_some_iff.1 hsb
    obtain ⟨blk', hb', -, -, -, -, hty'⟩ := hm.strs _ x hx'
    have hlen' : (srcAt .x86_64_linux units foreign).syms.length ≤ bk := List.getElem?_eq_none_iff.1 hsy
    rw [Nat.add_sub_cancel' hlen', hbk] at hb'; cases hb'
    rw [hty'] at hty; cases hty
    simp [C.strTy, C.hasVolatile] at hvO
  | some s' =>
  rw [Proof.Lower.statics_getElem?_syms hsy] at hsb
  cases hsb
  have hs : s ∈ (srcAt .x86_64_linux units foreign).syms := List.mem_of_getElem? hsy
  obtain ⟨blk', hb', hib, -⟩ := hm.blocks bk s hsy
  rw [hbk] at hb'; cases hb'
  have hsize := startSize_at (os := units.map (·.1)) hl hwf s hs blk hib
  -- A kept declaration of the symbol with a volatile part.
  obtain ⟨d₀, hd₀, P₀, hP₀, hg₀, hc₀, hv₀⟩ : ∃ d₀ ∈ (srcAt .x86_64_linux units foreign).objDecls s, ∃ P,
      (srcAt .x86_64_linux units foreign).units[d₀.1]? = some P ∧ d₀.2 ∈ P.globals.toList ∧
      (d₀.2.status != .declaration || (C.usedSyms P).contains d₀.2.symbol ||
        ((srcAt .x86_64_linux units foreign).retained d₀.1).contains d₀.2.symbol) = true ∧
      C.hasVolatile d₀.2.type = true := by
    cases hib with
    | fnUnit _ _ _ _ _ hty' => rw [hty'] at hty; cases hty
    | fnEnv _ _ _ _ _ _ hty' => rw [hty'] at hty; cases hty
    | @objUnit u g n bs _ hd _ _ _ _ _ _ _ hty' =>
      obtain ⟨hdecl, hst⟩ := C.Linked.mem_objDefs (hd ▸ List.mem_singleton_self _)
      obtain ⟨P, hP, hg⟩ := Proof.Lower.VolFree.objDecls_mem hdecl
      rw [hty'] at hty; cases hty
      refine ⟨(u, g), hdecl, P, hP, hg, ?_, hvO⟩
      simp only [Bool.or_eq_true]
      exact .inl (.inl (by revert hst; cases g.status <;> decide))
    | @objEnv u g _ hd0 _ _ _ _ _ _ _ hdt =>
      obtain ⟨d, hd, hdty, -⟩ := hdt
      rw [hdty] at hty; cases hty
      obtain ⟨d₀, hd₀, P₀, hP₀, hg₀, hk₀⟩ := Proof.Lower.VolFree.kept_decl hwf hs (List.ne_nil_of_mem hd0)
      have hv₀ : C.hasVolatile d₀.2.type = true := by
        obtain ⟨hcvr, -, -, -, -⟩ := hwf.sameObjType _ hs d₀ hd₀ d hd
        cases h₀ : C.hasVolatile d₀.2.type
        · have := (Proof.Lower.VolFree.compat_transfer (congrArg Quals.volatile hcvr).symm
            ((hwf.sameObjType _ hs d hd d₀ hd₀).2.choose_spec.2.2) h₀).1
          rw [hvO] at this; cases this
        · rfl
      exact ⟨d₀, hd₀, P₀, hP₀, hg₀, Bool.or_eq_true_iff.2 hk₀, hv₀⟩
  have hsd : C.symOf d₀.1 d₀.2.symbol d₀.2.linkage = s := by
    unfold C.Linked.objDecls at hd₀
    obtain ⟨⟨u', P⟩, -, hg⟩ := List.mem_flatMap.1 hd₀
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact of_decide_eq_true (List.mem_filter.1 hg').2
  rw [← hsd] at ha
  obtain ⟨n, hmem, hvol⟩ := volEntry_at hp hP₀ hg₀ hv₀ hc₀ ha
  rw [hsd] at hmem
  have := Proof.Emit.oneSize_of hI s _ _ hsize hmem
  exact hvol _ (Nat.le_add_right _ _) (by omega)

end VerifiedCC.Main
