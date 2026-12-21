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
global's, `lit_ne_symOf`). Its startup block's volatile bytes are then
all of it (`volHit_initBlock`): those of the definition's type, which
has a volatile part as `g`'s does (`hasVolatile_of_compat`), and is
whole (`VolWhole.volRanges_whole`), or, for an object no unit defines,
those of every declaration's type, among them `g`'s, which is whole
(`g` has the block's size).
-/

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Main

variable {prof : VerifiedCC.Target.Link.Profile}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem VerifiedCC.Target VerifiedCC.IR VerifiedCC.Compile
  VerifiedCC.Compile.Lower VerifiedCC.Backend
open VerifiedCC.Proof.Lower.VolWhole (volRanges_whole volHit_wholeRange hasVolatile_of_compat)

/-- **The startup block of an object declared with a volatile part is
volatile throughout**: in a well-formed link (`C.Linked.WF`, whose
`sameObjType` makes the declarations of one object compatible, C17
6.2.7p2, so the definition's type is volatile where a declaration's is),
for a declaration `(u, g)` of the symbol `s` whose type has a volatile
part (`C.hasVolatile`) and the size `n`, every byte of the startup block
of `s` (`C.InitBlock`) is a volatile byte. This is the one place
the chain reads a startup block's volatile bytes (`Block.volatile`). -/
theorem volHit_initBlock {S : C.Linked} (hwf : S.WF) {s : C.Sym} (hs : s ∈ S.syms) {blk : C.Block}
    (hib : C.InitBlock S s blk) {u : Nat} {g : GlobalVar} (hd : (u, g) ∈ S.objDecls s)
    (hv : C.hasVolatile g.type = true) {n : Nat} (hn : C.objSize S.target (S.comps u) g.type.ty = some n)
    {i : Nat} (hi : i < blk.size) : C.VolHit blk.volatile i 1 := by
  have hfun : S.funDecls s = [] := by
    rcases hwf.oneKind s hs with h | h
    · rw [h] at hd; cases hd
    · exact h
  cases hib with
  | fnUnit hd' =>
    unfold C.Linked.funDefs at hd'
    rw [hfun] at hd'; cases hd'
  | fnEnv hdecl => exact absurd hfun hdecl
  | @objUnit u₀ g₀ n₀ bs _ hd₀ hsz _ hsize _ _ _ _ hvol _ =>
    have hdef : (u₀, g₀) ∈ S.objDecls s := (C.Linked.mem_objDefs (hd₀ ▸ List.mem_singleton_self _)).1
    obtain ⟨hcvr, R, -, -, hty⟩ := hwf.sameObjType s hs (u, g) hd (u₀, g₀) hdef
    have hq := congrArg Quals.volatile hcvr
    have hv₀ := hasVolatile_of_compat hq hty hv
    rw [hvol, volRanges_whole hv₀ hsz]
    exact volHit_wholeRange (hsize ▸ hi)
  | objEnv _ _ hsizes _ _ _ _ _ hvol _ =>
    have hsize := hsizes (u, g) hd n hn
    rw [hvol]
    obtain ⟨-, r, hr, h1⟩ := volHit_wholeRange (n := n) (i := i) (hsize ▸ hi)
    refine ⟨Nat.one_pos, r, List.mem_flatMap.2 ⟨(u, g), hd, ?_⟩, h1⟩
    rw [hsize, volRanges_whole hv hn]
    exact hr

/-- **The layout's volatile bytes are the startup blocks' volatile bytes**
(`Bridge.StartBlock`'s `vol`, so `Bridge.VolAt` at startup): for the
pipeline's emitted units, linked and loaded with the units' interface,
a byte of a volatile range inside the block of a static object of a
startup memory, at the address the layout gives the object's symbol, is
a volatile byte of the block (`C.VolHit`). The premises are those of its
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
    (hwf : (srcOf .x86_64_linux units).WF) (hld : Open.LinkLoaded L st (ifaceOfSrc .x86_64_linux units) s₀ prof)
    {m₀ : C.Mem} (hm : C.InitMem (srcOf .x86_64_linux units) m₀) :
    ∀ (b : C.BlockId) (s : C.Sym) (blk : C.Block) (a i : Nat), (srcOf .x86_64_linux units).statics[b]? = some s →
      m₀.blocks b = some blk → (X64.Emit.layout L objs st (ifaceOfSrc .x86_64_linux units)).symAddr s = some a →
      i < blk.size → (X64.Emit.layout L objs st (ifaceOfSrc .x86_64_linux units)).volB (a + i) = true →
      C.VolHit blk.volatile i 1 := by
  intro bk s blk a i hsb hbk ha hi hx
  have hl : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
  have he := (emit_of_pipeline hp).1
  have hlen := (emit_of_pipeline hp).2
  have hI := iface_lower units lcs objs hp hwf
  obtain ⟨u, P, U, g, y, a', hP, hU, hg, hv, hk, hgy, hy, hmem, ha', h1, h2⟩ :=
    volEntry_of hp hb hbs hf hL hwf hld hx
  have hdis := Proof.Emit.disjoint_of he hlen hb hbs hf (linkOut_of_pipeline hp hf hL) hld hI
  -- The block's symbol is the global's: their extents meet at `a + i`.
  have hsame : ∀ n, (s, n) ∈ Bridge.symsOf (middles (units.map (·.1)) lcs) → i < n → s = C.symOf u g.symbol g.linkage :=
    fun n hn hin => Classical.byContradiction fun hne =>
      hdis s n _ y.size a a' hn hmem hne ha ha' ⟨by omega, by omega⟩
  cases hsy : (srcOf .x86_64_linux units).syms[bk]? with
  | some s' =>
    rw [Proof.Lower.statics_getElem?_syms hsy] at hsb
    cases hsb
    have hs : s ∈ (srcOf .x86_64_linux units).syms := List.mem_of_getElem? hsy
    obtain ⟨blk', hb', hib, -⟩ := hm.blocks bk s hsy
    rw [hbk] at hb'; cases hb'
    have hsize := startSize_of (os := units.map (·.1)) hl hwf s hs blk hib
    have he' := hsame _ hsize hi
    subst he'
    refine volHit_initBlock hwf hs hib (Proof.Iface.mem_objDecls hP hg) hv (n := y.size) ?_ hi
    rw [Proof.CStep.comps_of_unit hP]
    exact (Proof.Iface.global_ok hgy).2.1
  | none =>
    rw [Proof.Lower.statics_lit hsy] at hsb
    obtain ⟨x, hx', rfl⟩ := Option.map_eq_some_iff.1 hsb
    obtain ⟨blk', hb', hS, -⟩ := hm.strs _ x hx'
    have hlen' : (srcOf .x86_64_linux units).syms.length ≤ bk := List.getElem?_eq_none_iff.1 hsy
    rw [Nat.add_sub_cancel' hlen', hbk] at hb'; cases hb'
    have hlit := lit_symsOf (os := units.map (·.1)) hl (L := srcOf .x86_64_linux units) rfl (List.mem_of_getElem? hx')
    have hsz' : blk.size = x.2.units.size * C.unitSize Target.x86_64_linux x.2.elem := hS.size
    rw [← hsz'] at hlit
    have he' := hsame _ hlit hi
    obtain ⟨Px, hPx, hd⟩ := Proof.Lower.strs_mem (List.mem_of_getElem? hx')
    obtain ⟨Ux, -, hlowx⟩ := Proof.Iface.lower_get_left hl hPx
    exact absurd he' (Proof.Iface.lit_ne_symOf hPx hP hlowx hd (.inl ⟨g, hg, rfl⟩))

end VerifiedCC.Main
