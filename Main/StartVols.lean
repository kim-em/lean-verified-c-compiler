/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.StartSize
import VerifiedCC.Proof.Lower.VolWhole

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
among the units' symbols (`startSize_of`; a string literal's,
`lit_symsOf`), so the block is `g`'s object (a literal's symbol is no
global's, `lit_ne_symOf`). Every byte of its startup block is then
volatile (`volHit_initBlock`, `Block.VolBits`): the block has the type of
a complete declaration of the symbol (the definition's, or for an object
no unit defines one of the declarations'), which has a volatile part as
`g`'s does (`hasVolatile_of_compat`), so every bit of its bytes is
volatile where the type is covered (`VolWhole.volatileAt_of_coversB`). That coverage is a
hypothesis (`VolsCovered`), not proved here: the composition point
discharges it (`volsCovered`).
-/

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Main

variable {prof : VerifiedCC.Target.Link.Profile}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem VerifiedCC.Target VerifiedCC.IR VerifiedCC.Compile
  VerifiedCC.Compile.Lower VerifiedCC.Backend
open VerifiedCC.Proof.Lower.VolWhole (hasVolatile_of_compat volatileAt_of_coversB)

/-- **The startup block of an object declared with a volatile part is
volatile throughout**: in a well-formed link (`C.Linked.WF`, whose
`sameObjType` makes the declarations of one object compatible, C17
6.2.7p2, so the declaration whose type the block has is volatile where
`g` is), for a declaration `(u, g)` of the symbol `s` whose type has a
volatile part (`C.hasVolatile`), every byte of the startup block of `s`
(`C.InitBlock`) is a volatile byte (`Block.VolBits`), when every complete
declaration of `s` with a volatile part has a leaf at every bit of its
bytes (`hcov`, `Compile.coversB`). Without that, a byte with no leaf is
not volatile: a volatile union whose members are all unnamed bit-fields,
or one with no members (6.7.2.1p8 leaves both undefined), has none. -/
theorem volHit_initBlock {S : C.Linked} (hwf : S.WF) {s : C.Sym} (hs : s ∈ S.syms) {blk : C.Block}
    (hib : C.InitBlock S s blk) {u : Nat} {g : GlobalVar} (hd : (u, g) ∈ S.objDecls s)
    (hv : C.hasVolatile g.type = true)
    (hcov : ∀ d ∈ S.objDecls s, C.hasVolatile d.2.type = true →
      (C.typedSize S.target (S.comps d.1) (S.enums d.1) d.2.type.ty).isSome = true →
      coversB S.target (S.comps d.1) constCoverFuel d.2.type = true)
    {i : Nat} (hi : i < blk.size) : blk.VolBits i 1 (fun _ => 255) := by
  have hfun : S.funDecls s = [] := by
    rcases hwf.oneKind s hs with h | h
    · rw [h] at hd; cases hd
    · exact h
  -- The declaration whose type the block has, of the block's size.
  obtain ⟨d, hdd, hty, hcd, hsz⟩ : ∃ d ∈ S.objDecls s, blk.ty = S.declTy d.1 d.2.type ∧
      coversB S.target (S.comps d.1) constCoverFuel d.2.type = true ∧
      C.objSize S.target (S.comps d.1) d.2.type.ty = some blk.size := by
    have hvol : ∀ d ∈ S.objDecls s, C.hasVolatile d.2.type = true := fun d hd' => by
      obtain ⟨hcvr, R, -, -, hty⟩ := hwf.sameObjType s hs (u, g) hd d hd'
      have hq := congrArg Quals.volatile hcvr
      exact hasVolatile_of_compat hq hty hv
    cases hib with
    | fnUnit hd' =>
      unfold C.Linked.funDefs at hd'
      rw [hfun] at hd'; cases hd'
    | fnEnv hdecl => exact absurd hfun hdecl
    | @objUnit u₀ g₀ n₀ bs _ hd₀ hsz _ hsize _ _ _ _ hty =>
      have hdef : (u₀, g₀) ∈ S.objDecls s := (C.Linked.mem_objDefs (hd₀ ▸ List.mem_singleton_self _)).1
      refine ⟨_, hdef, hty, hcov _ hdef (hvol _ hdef) ?_, hsize ▸ hsz⟩
      rw [Proof.CStep.typedSize_of_objSize _ hsz]; rfl
    | objEnv _ _ hsizes _ _ _ _ _ _ hty =>
      obtain ⟨d, hdd, hty, hts⟩ := hty
      -- A used array of unknown length has no volatile part (`volSized`).
      have hts : (C.typedSize S.target (S.comps d.1) (S.enums d.1) d.2.type.ty).isSome = true := by
        rcases hts with hts | ⟨hu, hi', -⟩
        · exact hts
        · have := hwf.volSized s hs d hdd hu hi'; rw [hvol d hdd] at this; cases this
      have hcd := hcov d hdd (hvol d hdd) hts
      obtain ⟨sz, hsz⟩ := Proof.CStep.objSize_of_coversB _ _ hcd
      exact ⟨d, hdd, hty, hcd, (hsizes d hdd sz hsz) ▸ hsz⟩
  have hvd : C.hasVolatile d.2.type = true := by
    obtain ⟨hcvr, R, -, -, hty⟩ := hwf.sameObjType s hs (u, g) hd d hdd
    have hq := congrArg Quals.volatile hcvr
    exact hasVolatile_of_compat hq hty hv
  refine ⟨i, 0, Nat.le_refl _, by omega, by simp, ?_⟩
  unfold C.Block.VolatileAt
  rw [hty]
  exact ⟨hi, volatileAt_of_coversB hvd hcd hsz hi (by decide)⟩

/-- **Every volatile object the pipeline lowers is covered**: for a
global `g` of unit `u` that the lowering keeps and lowers
(`Lower.global`) with a volatile part (`C.hasVolatile`), every complete
declaration of its symbol with a volatile part has a leaf at every bit of
its bytes (`Compile.coversB`), so each of those bits is volatile
(`volHit_initBlock`). The gap this closes: a volatile union whose members
are all unnamed bit-fields, or one with no members (C17 6.7.2.1p8 leaves
both undefined), has bytes with no leaf, so not volatile, while the
layout marks its whole extent volatile; a lowering that accepts volatile
globals (c-2b-ii) must refuse those, and its check gives this fact. Until
then the lowering refuses every volatile global, and `volsCovered` gives
it from that refusal at the composition point only. -/
def VolsCovered (units : List (Opts × Ast.Program)) : Prop :=
  ∀ (u : Nat) (P : Ast.Program) (g : GlobalVar) (y : Lc.Global), (units.map (·.2))[u]? = some P →
    g ∈ P.globals.toList → Proof.Iface.kept P g = true → Lower.global Target.x86_64_linux P.composites g = .ok y →
    C.hasVolatile g.type = true →
    ∀ d ∈ (srcOf .x86_64_linux units).objDecls (C.symOf u g.symbol g.linkage), C.hasVolatile d.2.type = true →
      (C.typedSize (srcOf .x86_64_linux units).target ((srcOf .x86_64_linux units).comps d.1)
        ((srcOf .x86_64_linux units).enums d.1) d.2.type.ty).isSome = true →
      coversB (srcOf .x86_64_linux units).target ((srcOf .x86_64_linux units).comps d.1) constCoverFuel d.2.type = true

/-- `VolsCovered` today, from the lowering's refusal of every volatile
global (`Proof.Iface.global_noVol`): the one discharge c-2b-ii replaces. -/
theorem volsCovered (units : List (Opts × Ast.Program)) : VolsCovered units :=
  fun _ _ _ _ _ _ _ hgy hv => absurd hv (by rw [Proof.Iface.global_noVol hgy]; decide)

/-- **The layout's volatile bytes are the startup blocks' volatile bytes**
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
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked} {st : Link.Linked.Stack}
    {s₀ : MachineState} (hp : Pipeline units lcs objs) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : X64.Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet prof = .ok L)
    (hwf : (srcOf .x86_64_linux units).WF) (hld : Open.LinkLoaded L st (ifaceOf .x86_64_linux units) s₀ prof)
    {m₀ : C.Mem} (hm : C.InitMem (srcOf .x86_64_linux units) m₀) (hcov : VolsCovered units)
    (hext : ∀ b s blk, (srcOf .x86_64_linux units).syms[b]? = some s → m₀.blocks b = some blk →
      (srcOf .x86_64_linux units).objDefs s = [] → ∀ d ∈ (srcOf .x86_64_linux units).objDecls s,
      (srcOf .x86_64_linux units).DeclUsed d →
      C.objSize (srcOf .x86_64_linux units).target ((srcOf .x86_64_linux units).comps d.1) d.2.type.ty = none →
      (s, blk.size) ∈ (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)).ext) :
    ∀ (b : C.BlockId) (s : C.Sym) (blk : C.Block) (a i : Nat), (srcOf .x86_64_linux units).statics[b]? = some s →
      m₀.blocks b = some blk → (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)).symAddr s = some a →
      i < blk.size → (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)).volB (a + i) = true →
      blk.VolBits i 1 (fun _ => 255) := by
  intro bk s blk a i hsb hbk ha hi hx
  have hl : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
  have he := (emit_of_pipeline hp).1
  have hlen := (emit_of_pipeline hp).2
  have hI := iface_lower units lcs objs hp hwf
  obtain ⟨u, P, U, g, y, a', hP, hU, hg, hv, hk, hgy, hy, hmem, ha', h1, h2⟩ :=
    volEntry_of hp hb hbs hf hL hwf hld hx
  have hdis := Proof.Emit.disjoint_of he hlen hb hbs hf hL hld hI
  -- The block's symbol is the global's: their extents meet at `a + i`.
  have hsame : ∀ n, (s, n) ∈ (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)).syms (middles (units.map (·.1)) lcs) → i < n →
      s = C.symOf u g.symbol g.linkage :=
    fun n hn hin => Classical.byContradiction fun hne =>
      hdis s n _ y.size a a' hn (Bridge.FlatLayout.mem_syms_of hmem) hne ha ha' ⟨by omega, by omega⟩
  cases hsy : (srcOf .x86_64_linux units).syms[bk]? with
  | some s' =>
    rw [Proof.Lower.statics_getElem?_syms hsy] at hsb
    cases hsb
    have hs : s ∈ (srcOf .x86_64_linux units).syms := List.mem_of_getElem? hsy
    obtain ⟨blk', hb', hib, -⟩ := hm.blocks bk s hsy
    rw [hbk] at hb'; cases hb'
    have hsize := startSize_of (os := units.map (·.1)) hl hwf s hs blk hib (hext bk s blk hsy hbk)
    have he' := hsame _ hsize hi
    subst he'
    exact volHit_initBlock hwf hs hib (Proof.Iface.mem_objDecls hP hg) hv (hcov u P g y hP hg hk hgy hv) hi
  | none =>
    rw [Proof.Lower.statics_lit hsy] at hsb
    obtain ⟨x, hx', rfl⟩ := Option.map_eq_some_iff.1 hsb
    obtain ⟨blk', hb', hS, -⟩ := hm.strs _ x hx'
    have hlen' : (srcOf .x86_64_linux units).syms.length ≤ bk := List.getElem?_eq_none_iff.1 hsy
    rw [Nat.add_sub_cancel' hlen', hbk] at hb'; cases hb'
    have hlit := lit_symsOf (os := units.map (·.1)) hl (L := srcOf .x86_64_linux units) rfl (List.mem_of_getElem? hx')
    have hsz' : blk.size = x.2.units.size * C.unitSize Target.x86_64_linux x.2.elem := hS.size
    rw [← hsz'] at hlit
    have he' := hsame _ (Bridge.FlatLayout.mem_syms_of hlit) hi
    obtain ⟨Px, hPx, hd⟩ := Proof.Lower.strs_mem (List.mem_of_getElem? hx')
    obtain ⟨Ux, -, hlowx⟩ := Proof.Iface.lower_get_left hl hPx
    exact absurd he' (Proof.Iface.lit_ne_symOf hPx hP hlowx hd (.inl ⟨g, hg, rfl⟩))

end VerifiedCC.Main
