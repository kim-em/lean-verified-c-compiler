/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.StartVols

/-!
# Piece 2: the startup memory is of the shape of the units after the passes (`startBlocksPiece`)

A startup memory `m₀` of the linked source (`C.InitMem`) of the shape
`StartShape` is a `Bridge.StartMem` of the units after the passes
(`middles`, whose headers, globals and declarations are the lowered
units': `middleAt_unit`, `heads_middles`) under the
layout: the units' symbols are the source's (`syms_at`), and the startup
block of each symbol (`C.InitBlock`) is as `Bridge.StartBlock` describes,
by the lowering (`Lower.unit`: a defined object is a global with an
initialiser, a used declaration a global or a declaration, a defined
function a function), linking (`C.Linked.WF`: one kind, one definition,
compatible declarations), the startup memory's sharing (a block with no
address is no environment's, `C.InitMem.sharedIff`; a block with one is
placed there, `C.InitMem.placed`) and the emitted objects' alignment
(`Proof.Emit.globalAlign_of`).
-/

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Main

variable {prof : VerifiedCC.Target.Link.Profile}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.Lower (lower_ok unit_funcs unit_decls func_name srcL Profiles bind_ok)
open VerifiedCC.Proof.Iface (lower_get_left lower_get_right kept mem_of_global global_of_mem global_ok
  funcsOf_mem_left funcsOf_mem_right cfg_symOfRef_refOf mem_objDecls objDecls_inv mem_funDecls funDecls_inv
  funDefs_inv objDefs_mem objDefs_of kept_of_def eq_of_nodup_map typed_nodup)

/-! ### The C side -/

/-- Qualifiers equal by `==` are `const` together. -/
theorem const_of_quals_beq {qa qb : Quals} (h : (qa == qb) = true) : qa.const = qb.const := by
  obtain ⟨c1, v1, r1, a1⟩ := qa
  obtain ⟨c2, v2, r2, a2⟩ := qb
  revert h
  cases c1 <;> cases c2 <;> simp [BEq.beq, LeanCFrontend.Ast.instBEqQuals.beq]

/-- Compatible types under qualifiers that are `const` together are
`const` together, through arrays of arrays at any depth (C11 6.7.3p9: an
array's qualifiers are its elements'; `C.qtCompatIn` compares them). -/
theorem constObj_compat_ty {R : Nat → Nat → Bool} {E : VerifiedCC.C.EnumCmp} :
    ∀ (t t' : CType) (q q' : Quals) (w w' : Option String), q.const = q'.const →
      C.tyCompatIn R E t t' = true → C.constObj (.mk t q w) = C.constObj (.mk t' q' w')
  | .array (.mk ta qa wa) n, t', q, q', w, w', hq, hc => by
    cases t' with
    | array e' n' =>
      obtain ⟨tb, qb, wb⟩ := e'
      simp only [C.tyCompatIn, C.qtCompatIn, Bool.and_eq_true] at hc
      simp only [C.constObj, hq,
        constObj_compat_ty ta tb qa qb wa wb (const_of_quals_beq (qa := qa.cvr) (qb := qb.cvr) hc.1.1 : qa.const = qb.const) hc.1.2]
    | _ => simp [C.tyCompatIn] at hc
  | .void, t', q, q', w, w', hq, hc | .int _, t', q, q', w, w', hq, hc
  | .enum _, t', q, q', w, w', hq, hc | .float _, t', q, q', w, w', hq, hc
  | .complex _, t', q, q', w, w', hq, hc | .pointer _, t', q, q', w, w', hq, hc
  | .function _, t', q, q', w, w', hq, hc | .composite _, t', q, q', w, w', hq, hc
  | .nullptr, t', q, q', w, w', hq, hc | .atomic .., t', q, q', w, w', hq, hc => by
    cases t' <;> simp_all [C.tyCompatIn, C.constObj]

/-- Compatible types with the same C qualifiers are `const` together. -/
theorem constObj_compat {R : Nat → Nat → Bool} {E : VerifiedCC.C.EnumCmp} {a b : QualType} (hq : a.quals.cvr = b.quals.cvr)
    (hc : C.tyCompatIn R E a.ty b.ty = true) :
    C.constObj a = C.constObj b := by
  obtain ⟨t, q, w⟩ := a
  obtain ⟨t', q', w'⟩ := b
  have hc' : q.cvr.const = q'.cvr.const := congrArg Quals.const hq
  exact constObj_compat_ty t t' q q' w w' hc' hc

/-- A lowered declaration has no initialiser. -/
theorem global_init_decl {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {g : GlobalVar} {y : Lc.Global}
    (h : Lower.global T cs es g = .ok y) (hd : g.status = .declaration) : y.init = none := by
  unfold Lower.global at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨sz, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  show (if (g.status == .declaration) = true then _ else _) = none
  rw [hd]; rfl

theorem global_readOnly {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {g : GlobalVar} {y : Lc.Global} (h : Lower.global T cs es g = .ok y) :
    y.readOnly = (C.constObj g.type &&
      ((g.readOnly && Compile.constCovered T cs es g.type) || g.status == .declaration || g.isCommonDef)) := by
  unfold Lower.global at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨sz, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h; rfl

section
variable {ps : List Ast.Program} [Profiles ps] {lcs : List Lc.Unit} {os : List Opts}

theorem gs_get_inv {u : Nat} {G : Cfg.Unit} (h : (middles os lcs)[u]? = some G) :
    ∃ U, lcs[u]? = some U ∧ G = middleAt (optsAt os u) U :=
  middles_get_inv h

omit [Profiles ps] in
/-- A kept object of a unit is a global of its lowering. -/
theorem global_low (hl : ps.mapM lower = .ok lcs) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P)
    {g : GlobalVar} (hg : g ∈ P.globals.toList) (hk : kept P g = true) :
    ∃ G y, (middles os lcs)[u]? = some G ∧ y ∈ G.globals ∧
      Cfg.symOfRef u y.name = C.symOf u g.symbol g.linkage ∧ y.align = g.align ∧
      (y.init.isSome = true ↔ g.status ≠ .declaration) := by
  obtain ⟨U, hU, hlow⟩ := lower_get_left hl hP
  obtain ⟨y, hy, hgy⟩ := mem_of_global (lower_ok hlow).2.2 hg hk
  obtain ⟨hname, -, hal, hini⟩ := global_ok hgy
  exact ⟨middleAt (optsAt os u) U, y, gs_get hU, (middleAt_globals _ U).symm ▸ hy, by rw [hname, cfg_symOfRef_refOf], hal, hini⟩

omit [Profiles ps] in
/-- A global of the lowered units is the lowering of an object of the unit. -/
theorem global_src (hl : ps.mapM lower = .ok lcs) {u : Nat} {G : Cfg.Unit} (hG : (middles os lcs)[u]? = some G)
    {y : Lc.Global} (hy : y ∈ G.globals) :
    (∃ P g, ps[u]? = some P ∧ g ∈ P.globals.toList ∧ Lower.global Target.x86_64_linux P.composites P.enums g = .ok y) ∨
      ∃ P U d, ps[u]? = some P ∧ lower P = .ok U ∧ d ∈ P.strings.toList ∧ y = Lower.strGlobal Target.x86_64_linux d := by
  obtain ⟨U, hU, rfl⟩ := gs_get_inv hG
  obtain ⟨P, hP, hlow⟩ := lower_get_right hl hU
  rcases global_of_mem (lower_ok hlow).2.2 (y := y) (middleAt_globals _ U ▸ hy) with ⟨g, hg, -, hgy⟩ | ⟨d, hd, rfl⟩
  · exact .inl ⟨P, g, hP, hg, hgy⟩
  · exact .inr ⟨P, U, d, hP, hlow, hd, rfl⟩

theorem mem_funcsOf_of {u : Nat} {G : Cfg.Unit} (hG : (middles os lcs)[u]? = some G) {F : Cfg.Func}
    (hF : F ∈ G.funcs) : (u, F) ∈ Bridge.funcsOf (middles os lcs) := by
  unfold Bridge.funcsOf
  exact List.mem_flatMap.2 ⟨(G, u), List.mk_mem_zipIdx_iff_getElem?.2 hG, List.mem_map_of_mem hF⟩

omit [Profiles ps] in
/-- A defined function of a unit is a function of its lowering. -/
theorem func_low (hl : ps.mapM lower = .ok lcs) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P)
    {f : FunctionDecl} (hf : f ∈ P.functions.toList) {b : FunctionBody} (hb : f.body = some b) :
    ∃ G F, (middles os lcs)[u]? = some G ∧ F ∈ G.funcs ∧ Cfg.symOfRef u F.name = C.symOf u f.symbol f.linkage := by
  obtain ⟨U, hU, hlow⟩ := lower_get_left hl hP
  obtain ⟨fn, hfn, hfb⟩ := funcsOf_mem_left (unit_funcs (lower_ok hlow).2.2) f hf b hb
  exact ⟨middleAt (optsAt os u) U, postFunc (optsAt os u) U fn, gs_get hU, mem_middleAt_of hfn,
    by simp only [postFunc_name, func_name hfb, cfg_symOfRef_refOf]⟩

omit [Profiles ps] in
/-- A function of the lowered units is the lowering of a definition of the unit. -/
theorem funcsOf_src (hl : ps.mapM lower = .ok lcs) {u : Nat} {F : Cfg.Func}
    (h : (u, F) ∈ Bridge.funcsOf (middles os lcs)) :
    ∃ P f b, ps[u]? = some P ∧ f ∈ P.functions.toList ∧ f.body = some b ∧
      Cfg.symOfRef u F.name = C.symOf u f.symbol f.linkage := by
  simp only [Bridge.funcsOf, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨⟨G, u'⟩, hG, F', hF, rfl, rfl⟩ := h
  have hG := List.mk_mem_zipIdx_iff_getElem?.1 hG
  obtain ⟨U, hU, rfl⟩ := gs_get_inv hG
  obtain ⟨P, hP, hlow⟩ := lower_get_right hl hU
  obtain ⟨fn, hfn, rfl⟩ := (mem_middleAt_funcs (o := optsAt os u')).1 hF
  obtain ⟨f, hf, b, hb, hfb⟩ := funcsOf_mem_right (unit_funcs (lower_ok hlow).2.2) fn hfn
  exact ⟨P, f, b, hP, hf, hb, by simp only [postFunc_name, func_name hfb, cfg_symOfRef_refOf]⟩

omit [Profiles ps] in
/-- A used declaration of a `Typed` unit is a declaration of its lowering. -/
theorem decl_low (hl : ps.mapM lower = .ok lcs) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P)
    {f : FunctionDecl} (hf : f ∈ P.functions.toList) (hb : f.body = none)
    (hu : (C.usedSyms P).contains f.symbol = true) :
    ∃ G d, (middles os lcs)[u]? = some G ∧ d ∈ G.decls ∧ Cfg.symOfRef u d.name = C.symOf u f.symbol f.linkage := by
  obtain ⟨U, hU, hlow⟩ := lower_get_left hl hP
  obtain ⟨-, ht, hunit⟩ := lower_ok hlow
  have hok : Frontend.Typed.usedDeclsOk P true true = true := ht.usedDecls
  have hft : Frontend.Typed.sliceSig P.enums f.type true true = true := by
    have := List.all_eq_true.1 hok f hf
    simp only [hb, Option.isSome_none, hu, Bool.not_true, Bool.false_or] at this
    exact this
  obtain ⟨sig, hsig⟩ := Option.isSome_iff_exists.1 (sigOf?_of_sliceSig hft)
  have hd : ({ name := refOf f.symbol f.linkage, sig, variadic := declVariadic f.type } : Lc.FuncDecl) ∈ U.decls := by
    rw [unit_decls hunit, List.mem_filterMap]
    exact ⟨f, hf, by simp [hb, List.contains_iff_mem.1 hu, hsig]⟩
  exact ⟨middleAt (optsAt os u) U, _, gs_get hU, (middleAt_decls _ U).symm ▸ hd, by simp only [cfg_symOfRef_refOf]⟩

theorem isFuncSym_of {u : Nat} {G : Cfg.Unit} (hG : (middles os lcs)[u]? = some G) {s : C.Sym}
    (h : (∃ d ∈ G.decls, Cfg.symOfRef u d.name = s) ∨ (∃ F ∈ G.funcs, Cfg.symOfRef u F.name = s)) :
    Cfg.isFuncSym (middles os lcs) s = true := by
  unfold Cfg.isFuncSym
  refine List.any_eq_true.2 ⟨(G, u), List.mk_mem_zipIdx_iff_getElem?.2 hG, ?_⟩
  rcases h with ⟨d, hd, e⟩ | ⟨F, hF, e⟩
  · exact Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨d, hd, by simp [e]⟩))
  · exact Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨F, hF, by simp [e]⟩))

theorem findDef_of {gs : List Cfg.Unit} (hU : Bridge.FuncSymsUnique gs) {u : Nat} {F : Cfg.Func}
    (h : (u, F) ∈ Bridge.funcsOf gs) {s : C.Sym} (hs : Cfg.symOfRef u F.name = s) :
    Cfg.findDef gs s = some (u, F) := by
  unfold Cfg.findDef
  cases hf : (Bridge.funcsOf gs).find? (fun (u, f) => Cfg.symOfRef u f.name == s) with
  | none =>
    have := List.find?_eq_none.1 hf _ h
    simp [hs] at this
  | some y =>
    have hy := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [beq_iff_eq] at hp
    rw [eq_of_nodup_map hU hy h (by simp only; rw [hp, hs])]

/-- A definition of a `Typed` unit is the one `C.Linked.funDefIn` finds. -/
theorem funDefIn_of_def (hl : ps.mapM lower = .ok lcs) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P)
    {f : FunctionDecl} (hf : f ∈ P.functions.toList) {b : FunctionBody} (hb : f.body = some b) :
    (srcL ps).funDefIn u f.symbol = some (f, b) := by
  obtain ⟨U, -, hlow⟩ := lower_get_left hl hP
  have hnd := typed_nodup (lower_ok hlow).2.1
  unfold C.Linked.funDefIn
  show (match ps[u]? with
    | some P => match P.functions.toList.find? (·.symbol == f.symbol) with
      | some f => f.body.map (f, ·)
      | none => none
    | none => none) = some (f, b)
  rw [hP]
  cases hfd : P.functions.toList.find? (·.symbol == f.symbol) with
  | none =>
    have := List.find?_eq_none.1 hfd f hf
    simp at this
  | some f' =>
    have hm := List.mem_of_find?_eq_some hfd
    have hp := List.find?_some hfd
    simp only [beq_iff_eq] at hp
    have e := eq_of_nodup_map hnd hm hf hp
    subst e
    simp only [hfd, hb, Option.map_some]

theorem symOf_name (u : Nat) (n : String) (l : Linkage) : (C.symOf u n l).name = n := by
  unfold C.symOf; split <;> rfl

end

section At
variable {units : List (Opts × Ast.Program)} {foreign : List VerifiedCC.Target.Link.Component} {lcs : List Lc.Unit}
  {os : List Opts}

/-- The units' symbols after the passes are `srcAt`'s startup symbols
(`C.Linked.statics`: objects, functions and string literals; `lcSyms_at`). -/
theorem syms_at (hl : (units.map (·.2)).mapM lower = .ok lcs) :
    IR.Cfg.syms (middles os lcs) = (srcAt .x86_64_linux units foreign).statics := by
  have hl' : units.mapM (fun u => lower u.2) = .ok lcs := by rw [← hl, List.mapM_map]; rfl
  exact (syms_middles os lcs).trans <| (syms_middle lcs).trans ((Linearise.syms_linearise lcs).trans (lcSyms_at foreign hl'))

/-- An object a unit keeps has a positive size (`Frontend.Typed`'s `globalSize`). -/
theorem objDef_pos_at (hl : (units.map (·.2)).mapM lower = .ok lcs) {u : Nat} {P : Ast.Program}
    (hP : (units.map (·.2))[u]? = some P) {g : GlobalVar} (hg : g ∈ P.globals.toList) (hk : kept P g = true) {n : Nat}
    (hn : C.objSize Target.x86_64_linux P.composites P.enums g.type.ty = some n) : 0 < n := by
  obtain ⟨U, -, hlow⟩ := lower_get_left hl hP
  obtain ⟨sz, hsz, hpos⟩ := Proof.Lower.option_any
    (VerifiedCC.Frontend.TypedAt.globalSize (fl := true) (lower_ok hlow).2.1 g hg hk)
  rw [hn] at hsz; cases hsz
  exact of_decide_eq_true hpos

/-- **The one definition of a symbol of `srcAt` is each entry of it that
is no common definition and no declaration**: `srcAt` keeps such an entry
(`EntryRw.not_common`); one that is not common is a definition
(`Linked.mem_objDefs_of`), and a common one that is no common definition
has nonexternal linkage (`WF.commons`: tentative, with no initialiser), so is
its own unit's entry of the symbol, the definition's. -/
theorem def_eq_at (hl : (units.map (·.2)).mapM lower = .ok lcs) (hwf : (srcAt .x86_64_linux units foreign).WF)
    {s : C.Sym} (hs : s ∈ (srcAt .x86_64_linux units foreign).syms) {u' : Nat} {P' : Ast.Program} {g' : GlobalVar}
    (hP' : (units.map (·.2))[u']? = some P') (hg' : g' ∈ P'.globals.toList) (hys : C.symOf u' g'.symbol g'.linkage = s)
    (hst : g'.status ≠ .declaration) (hnc : g'.isCommonDef = false) {u : Nat} {g : GlobalVar}
    (hd : (srcAt .x86_64_linux units foreign).objDefs s = [(u, g)]) : (u, g) = (u', g') := by
  have hS := Proof.Iface.linkRw_srcAt units foreign
  have hx := hS.mem_objDecls hP' hg'
  rw [hS.rw.not_common hnc, hys] at hx
  cases hc : g'.common
  · exact (List.mem_singleton.1 (hd ▸ C.Linked.mem_objDefs_of hx hst hc)).symm
  · obtain ⟨htent, hinit, -⟩ := hwf.commons s hs _ hx hc
    have hlk : g'.linkage ≠ .external := by
      intro e
      unfold GlobalVar.isCommonDef at hnc
      simp only at htent hinit
      rw [e, htent, hc, hinit] at hnc
      exact absurd hnc (by decide)
    have hsu : s = ⟨some u', g'.symbol⟩ := by
      rw [← hys]; unfold C.symOf; simp [hlk]
    have hdm : (u, g) ∈ (srcAt .x86_64_linux units foreign).objDefs s := by rw [hd]; exact List.mem_singleton_self _
    obtain ⟨hdd, -⟩ := C.Linked.mem_objDefs hdm
    obtain ⟨P₀, g₀, hP₀, hg₀, rfl, hs₀⟩ := hS.objDecls_inv hdd
    rw [hsu] at hs₀
    obtain ⟨-, rfl, hn₀⟩ := Proof.Iface.symOf_some hs₀
    rw [hP'] at hP₀; cases hP₀
    obtain ⟨U, -, hlow⟩ := lower_get_left hl hP'
    have e := eq_of_nodup_map (nodup_of_lower hlow) hg₀ hg' hn₀
    subst e
    rw [hS.rw.not_common hnc]

/-! ### Each startup block -/

/-- **The startup block of a symbol** is as `Bridge.StartBlock` describes,
for units that retain nothing (as the compiler lowers them). -/
theorem startBlock_of (hl : (units.map (·.2)).mapM lower = .ok lcs) (hwf : (srcAt .x86_64_linux units foreign).WF)
    (hU' : Bridge.FuncSymsUnique (middles os lcs)) {FL : Bridge.FlatLayout}
    (halign : ∀ u G (y : Lc.Global), (middles os lcs)[u]? = some G → y ∈ G.globals → ∀ a,
      FL.symAddr (Cfg.symOfRef u y.name) = some a → 0 < y.align ∧ a % y.align = 0)
    {m₀ : C.Mem} (hm : C.InitMem (srcAt .x86_64_linux units foreign) m₀)
    (hrev : ∀ b s blk a, (srcAt .x86_64_linux units foreign).syms[b]? = some s → m₀.blocks b = some blk → blk.addr = some a →
      FL.symAddr s = some a)
    {b : C.BlockId} {s : C.Sym} (hbs : (srcAt .x86_64_linux units foreign).syms[b]? = some s) {blk : C.Block}
    (hb : m₀.blocks b = some blk) (hib : C.InitBlock (srcAt .x86_64_linux units foreign) s blk) (halive : blk.alive = true)
    (hborn : blk.born = 0) (hdied : blk.died = none)
    (hvol : ∀ a i, FL.symAddr s = some a → i < blk.size → FL.volB (a + i) = true → blk.VolBits i 1 (fun _ => 255))
    (hcover : ∀ a j k, FL.symAddr s = some a → blk.VolatileAt j k → FL.volB (a + j) = true) :
    Bridge.StartBlock (middles os lcs) FL s blk := by
  have hS := Proof.Iface.linkRw_srcAt units foreign
  have hs : s ∈ (srcAt .x86_64_linux units foreign).syms := List.mem_of_getElem? hbs
  have hsize := startSize_at (os := os) hl hwf s hs blk hib
  have hrevealed : ∀ a, blk.addr = some a → FL.symAddr s = some a := fun a ha => hrev b s blk a hbs hb ha
  have hexposed : blk.exposed = true → blk.addr.isSome := by
    intro he
    rw [hm.revealed b blk hb, ← hm.exposedShared b blk hb, he]
  -- A block with an address is placed, so aligned, there.
  have hplaced : ∀ a, blk.addr = some a → a % blk.align = 0 := by
    intro a ha
    obtain ⟨pl, hpl, -⟩ := hm.placed
    obtain ⟨h1, -, -, h2⟩ := hpl b blk hb
    rw [← h2 a ha]; exact h1
  -- A block of the environment has an address.
  have henvAddr : blk.owner = .env → ∃ a, blk.addr = some a := by
    intro ho
    have hsh := (hm.sharedIff b blk hb).2 (.env hb ho)
    rw [← hm.revealed b blk hb] at hsh
    exact Option.isSome_iff_exists.1 hsh
  -- The type of every lowered global of `s` is `const` as a declaration of `s` is.
  have hwrite : ∀ (u' : Nat) (g : GlobalVar), (u', g) ∈ (srcAt .x86_64_linux units foreign).objDecls s → C.constObj g.type = false →
      ∀ u G (y : Lc.Global), (middles os lcs)[u]? = some G → y ∈ G.globals →
      Cfg.symOfRef u y.name = s → y.readOnly = false := by
    intro u' g hg hg0 u G y hG hy hys
    rcases global_src hl hG hy with ⟨P, g', hP, hg', hgy⟩ | ⟨P, U, d, hP, hlow, hd, rfl⟩
    rotate_left
    · exfalso
      obtain ⟨u', P', hP', hn⟩ := sym_source_at hl hs
      rcases hn with ⟨g', hg', -, hgs⟩ | ⟨f, hf, -, hfs⟩
      · exact Proof.Iface.lit_ne_symOf hP hP' hlow hd (.inl ⟨g', hg', rfl⟩) (hys.trans hgs.symm)
      · exact Proof.Iface.lit_ne_symOf hP hP' hlow hd (.inr ⟨f, hf, rfl⟩) (hys.trans hfs.symm)
    obtain ⟨hname, -, -, -⟩ := global_ok hgy
    rw [hname, cfg_symOfRef_refOf] at hys
    have h2 := hS.mem_objDecls hP hg'
    rw [hys] at h2
    have hc := hwf.sameObjType s hs _ hg _ h2
    obtain ⟨R, -, -, hc2⟩ := hc.2
    have he := constObj_compat hc.1 hc2
    rw [hS.rw.type] at he
    rw [global_readOnly hgy, ← he, hg0, Bool.false_and]
  cases hib with
  | @fnUnit u f body _ hd hk ho hsz hal =>
    obtain ⟨hfd, hfb⟩ := Proof.Iface.funDefs_inv' (hd ▸ List.mem_singleton_self _)
    obtain ⟨P, hP, hf, rfl⟩ := hS.funDecls_inv hfd
    obtain ⟨U, hU, hlow⟩ := lower_get_left hl hP
    obtain ⟨fn, hfn, hfb'⟩ := funcsOf_mem_left (unit_funcs (lower_ok hlow).2.2) f hf body hfb
    haveI : Profiles (units.map (·.2)) := { profile := fun _ => C.Profile.base }
    obtain ⟨P', fn', hP', hfi, hlf⟩ := Proof.Lower.funcIn_of_funDefIn hl (funDefIn_of_def hl hP hf hfb)
    rw [hP] at hP'; cases hP'
    rw [hfb'] at hlf; cases hlf
    have hF : postFunc (optsAt os u) U fn ∈ (middleAt (optsAt os u) U).funcs := mem_middleAt_of hfn
    have hFs : Cfg.symOfRef u (postFunc (optsAt os u) U fn).name = C.symOf u f.symbol f.linkage := by
      simp only [postFunc_name, func_name hfb', cfg_symOfRef_refOf]
    refine ⟨halive, hborn, hdied, hsize, (by rw [hsz]; exact Nat.one_pos), (fun a _ => by rw [hal]; exact Nat.mod_one a),
      hrevealed, hexposed, fun _ => ho, fun _ => .inr ⟨u, _, mem_funcsOf_of (gs_get hU) hF, hFs⟩,
      (fun hw => by simp [Bridge.wSel, Bridge.kindWritable, hk] at hw), ?_, (by rw [ho]; decide), (fun w hk' => by rw [hk] at hk'; cases hk'), hvol, hcover⟩
    intro uo x hk'
    rw [hk] at hk'; cases hk'
    refine ⟨(by rw [ho]; decide), isFuncSym_of (gs_get hU) (.inr ⟨_, hF, hFs⟩), ⟨postFunc (optsAt os u) U fn,
      findDef_of hU' (mem_funcsOf_of (gs_get hU) hF) hFs, ?_⟩⟩
    rw [symOf_name, funcIn_middles_get hU]
    simp only [Lc.funcIn, hU] at hfi
    rw [hfi]; rfl
  | fnEnv hdecl hdefs hk ho hsz hal =>
    have hnoDef : ∀ u' F, (u', F) ∈ Bridge.funcsOf (middles os lcs) → Cfg.symOfRef u' F.name ≠ s := by
      intro u' F hF hFs
      obtain ⟨P, f, b', hP, hf, hb', hfs⟩ := funcsOf_src hl hF
      have := mem_funDefs_of (hS.mem_funDecls hP hf) hb'
      rw [← hfs, hFs, hdefs] at this; cases this
    have hfs : Cfg.isFuncSym (middles os lcs) s = true := by
      obtain ⟨u, P, hP, ⟨g, hg, -, hgs⟩ | ⟨f, hf, hkf, hfs⟩⟩ := sym_source_at hl hs
      · exfalso
        rcases hwf.oneKind _ hs with h | h
        · have := hS.mem_objDecls hP hg; rw [hgs, h] at this; cases this
        · exact hdecl h
      · cases hfb : f.body with
        | some b' =>
          have := mem_funDefs_of (hS.mem_funDecls hP hf) hfb
          rw [hfs, hdefs] at this; cases this
        | none =>
          rw [hfb] at hkf
          simp only [Option.isSome_none, Bool.false_or] at hkf
          obtain ⟨G, d, hG, hd, hds⟩ := decl_low hl hP hf hfb hkf
          exact isFuncSym_of hG (.inl ⟨d, hd, hds.trans hfs⟩)
    have hnoAddr : blk.addr = none → False := by
      intro hadd; obtain ⟨a, ha⟩ := henvAddr ho; rw [hadd] at ha; cases ha
    refine ⟨halive, hborn, hdied, hsize, (by rw [hsz]; exact Nat.one_pos), (fun a _ => by rw [hal]; exact Nat.mod_one a),
      hrevealed, hexposed, fun h => (hnoAddr h).elim, (fun h => by rw [ho] at h; cases h),
      (fun hw => by simp [Bridge.wSel, Bridge.kindWritable, hk] at hw), ?_, (by rw [ho]; decide), (fun w hk' => by rw [hk] at hk'; cases hk'), hvol, hcover⟩
    intro uo x hk'
    rw [hk] at hk'; cases hk'
    refine ⟨(by rw [ho]; decide), hfs, ?_, ?_, rfl⟩
    · cases hd : Cfg.findDef (middles os lcs) s with
      | none => rfl
      | some p =>
        exfalso
        obtain ⟨u', F⟩ := p
        have hm := List.mem_of_find?_eq_some hd
        have hp := List.find?_some hd
        simp only [beq_iff_eq] at hp
        exact hnoDef u' F hm hp
    · cases hsu : s.unit with
      | none => rfl
      | some v =>
        exfalso
        have hone := hwf.localDef s hs (by rw [hsu]; rfl)
        rw [hdefs, List.length_nil, Nat.add_zero] at hone
        obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (by omega : 0 < ((srcAt .x86_64_linux units foreign).objDefs s).length)
        have hx' := (C.Linked.mem_objDefs hx).1
        rcases hwf.oneKind _ hs with h | h
        · rw [h] at hx'; cases hx'
        · exact hdecl h
  | @objUnit u g n bs _ hd hsz' _ hsize' hal hk ho _ hty =>
    have hdef : (u, g) ∈ (srcAt .x86_64_linux units foreign).objDefs s := hd ▸ List.mem_singleton_self _
    obtain ⟨hdecl, hst⟩ := C.Linked.mem_objDefs hdef
    obtain ⟨P, g₀, hP, hg, hgg, hgs⟩ := hS.objDecls_inv hdecl
    have hgg' := hS.rw.status_ne (hgg ▸ hst)
    rw [hgg'] at hgg
    subst hgg
    obtain ⟨G, y, hG, hy, hys, hyal, hyini⟩ := global_low hl hP hg (kept_of_def hst)
    -- A block a store may write is not `const` at every bit, so the
    -- lowering did not place its definition read-only (`constCovered`).
    have hro : Bridge.wSel blk = true → ∀ u' G' (y' : Lc.Global), (middles os lcs)[u']? = some G' →
        y' ∈ G'.globals → y'.init.isSome → Cfg.symOfRef u' y'.name = s → y'.readOnly = false := by
      intro hw u' G' y' hG' hy' hini hys'
      have hcc : Compile.constCovered Target.x86_64_linux P.composites P.enums g.type = false := by
        simp only [Bridge.wSel, Bool.and_eq_true, Bool.not_eq_true'] at hw
        have h1 := hw.2
        rw [C.Block.allConstB, hty] at h1
        simp only [C.Linked.declTy, hS.comps hP, hS.enums hP, hS.target] at h1
        have hsz2 : C.objSize Target.x86_64_linux P.composites P.enums g.type.ty = some n := by
          rw [← hS.comps hP, ← hS.enums hP, ← hS.target]; exact hsz'
        rw [hsz2, hsize'] at h1
        simpa using h1
      rcases global_src hl hG' hy' with ⟨P', g', hP', hg', hgy⟩ | ⟨P', U, d, hP', hlow, hd', rfl⟩
      · obtain ⟨hname, -, -, -⟩ := global_ok hgy
        rw [hname, cfg_symOfRef_refOf] at hys'
        have hst' : g'.status ≠ .declaration := by
          intro he
          rw [global_init_decl hgy he] at hini; cases hini
        have hst'' : (g'.status == .declaration) = false := by revert hst'; cases g'.status <;> decide
        cases hnc : g'.isCommonDef
        · -- Kept by `srcAt`, `g'` is the definition.
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (def_eq_at hl hwf hs hP' hg' hys' hst' hnc hd)
          rw [hP] at hP'; cases hP'
          rw [global_readOnly hgy, hcc]
          simp [hst'', hnc]
        · -- A common definition, of no `const` type (`global_common_notConst`).
          rw [global_readOnly hgy, Proof.Iface.global_common_notConst hgy hnc, Bool.false_and]
      · exfalso
        obtain ⟨u₀, P₀, hP₀, hn⟩ := sym_source_at hl hs
        rcases hn with ⟨g₀, hg₀, -, hgs₀⟩ | ⟨f, hf, -, hfs⟩
        · exact Proof.Iface.lit_ne_symOf hP' hP₀ hlow hd' (.inl ⟨g₀, hg₀, rfl⟩) (hys'.trans hgs₀.symm)
        · exact Proof.Iface.lit_ne_symOf hP' hP₀ hlow hd' (.inr ⟨f, hf, rfl⟩) (hys'.trans hfs.symm)
    refine ⟨halive, hborn, hdied, hsize, (by rw [hsize']; exact objDef_pos_at hl hP hg (kept_of_def hst) (by rw [← hS.comps hP, ← hS.enums hP, ← hS.target]; exact hsz')), ?_,
      hrevealed, hexposed, fun _ => ho, fun _ => .inl ⟨u, G, y, hG, hy, hyini.2 hst, hys.trans hgs⟩,
      fun hw => ⟨hro hw, u, G, y, hG, hy, hys.trans hgs, hro hw u G y hG hy (hyini.2 hst) (hys.trans hgs)⟩,
      ?_, (by rw [ho]; decide), fun _ _ => ⟨u, G, y, hG, hy, hys.trans hgs⟩, hvol, hcover⟩
    · intro a ha
      rw [hal, ← hyal]
      exact (halign u G y hG hy a (by rw [hys, hgs]; exact ha)).2
    · intro uo x hk'
      rw [hk] at hk'; cases hk'
  | @objEnv u g _ hmem hdefs hsizes hal hdiv hk ho hpos =>
    have hnoAddr : blk.addr = none → False := by
      intro hadd; obtain ⟨a, ha⟩ := henvAddr ho; rw [hadd] at ha; cases ha
    have hobj : ∃ u G y, (middles os lcs)[u]? = some G ∧ y ∈ G.globals ∧ Cfg.symOfRef u y.name = s := by
      obtain ⟨u', P, hP, ⟨g', hg', hk', hgs⟩ | ⟨f, hf, -, hfs⟩⟩ := sym_source_at hl hs
      · obtain ⟨G, y, hG, hy, hys, -, -⟩ := global_low hl hP hg' hk'
        exact ⟨u', G, y, hG, hy, hys.trans hgs⟩
      · exfalso
        rcases hwf.oneKind _ hs with h | h
        · rw [h] at hmem; cases hmem
        · have := hS.mem_funDecls hP hf; rw [hfs, h] at this; cases this
    -- A block a store may write has a declaration that is not `const`,
    -- so no object of the units for its symbol is read-only.
    have hro : Bridge.wSel blk = true → ∀ u G (y : Lc.Global), (middles os lcs)[u]? = some G → y ∈ G.globals →
        Cfg.symOfRef u y.name = s → y.readOnly = false := by
      intro hw
      simp only [Bridge.wSel, Bool.and_eq_true, hk, Bridge.kindWritable, List.any_eq_true,
        Bool.not_eq_true'] at hw
      obtain ⟨⟨d, hd, hd0⟩, -⟩ := hw
      exact hwrite d.1 d.2 hd hd0
    refine ⟨halive, hborn, hdied, hsize, hpos, ?_, hrevealed, hexposed, fun h => (hnoAddr h).elim,
      (fun h => by rw [ho] at h; cases h),
      fun hw => ⟨fun u G y hG hy _ hys => hro hw u G y hG hy hys,
        by obtain ⟨u, G, y, hG, hy, hys⟩ := hobj; exact ⟨u, G, y, hG, hy, hys, hro hw u G y hG hy hys⟩⟩,
      ?_, (by rw [ho]; decide), fun _ _ => hobj, hvol, hcover⟩
    · intro a ha
      obtain ⟨a', ha'⟩ := henvAddr ho
      obtain rfl := Option.some.inj (ha.symm.trans (hrevealed a' ha'))
      exact hplaced a ha'
    · intro uo x hk'
      rw [hk] at hk'; cases hk'

/-- **The startup block of a string literal** (`C.StrBlock`) is as
`Bridge.StartBlock` describes: a read-only object of the units, the
literal's global (`Lower.strGlobal`), of its size and alignment. -/
theorem startBlock_lit (hl : (units.map (·.2)).mapM lower = .ok lcs) {FL : Bridge.FlatLayout}
    (halign : ∀ u G (y : Lc.Global), (middles os lcs)[u]? = some G → y ∈ G.globals → ∀ a,
      FL.symAddr (Cfg.symOfRef u y.name) = some a → 0 < y.align ∧ a % y.align = 0)
    {m₀ : C.Mem} (hm : C.InitMem (srcAt .x86_64_linux units foreign) m₀) {b : C.BlockId} {x : Nat × StringData}
    (hx : x ∈ (srcAt .x86_64_linux units foreign).strs) {blk : C.Block} (hb : m₀.blocks b = some blk)
    (hS : C.StrBlock (srcAt .x86_64_linux units foreign).target x.2 blk) (halive : blk.alive = true) (hborn : blk.born = 0)
    (hdied : blk.died = none) (hrevealed : ∀ a, blk.addr = some a → FL.symAddr ⟨some x.1, x.2.symbol⟩ = some a)
    (hvol : ∀ a i, FL.symAddr ⟨some x.1, x.2.symbol⟩ = some a → i < blk.size → FL.volB (a + i) = true →
      blk.VolBits i 1 (fun _ => 255))
    (hcover : ∀ a j k, FL.symAddr ⟨some x.1, x.2.symbol⟩ = some a → blk.VolatileAt j k → FL.volB (a + j) = true) :
    Bridge.StartBlock (middles os lcs) FL ⟨some x.1, x.2.symbol⟩ blk := by
  obtain ⟨P, hP, hd⟩ := strs_mem_at hx
  obtain ⟨U, hU, hlow, hy⟩ := lit_global hl hP hd
  have hG := gs_get (lcs := lcs) (os := os) hU
  have hy' : Lower.strGlobal Target.x86_64_linux x.2 ∈ (middleAt (optsAt os x.1) U).globals := by
    rw [middleAt_globals]; exact hy
  have hexposed : blk.exposed = true → blk.addr.isSome := by
    intro he
    rw [hm.revealed b blk hb, ← hm.exposedShared b blk hb, he]
  have hpos : 0 < blk.size := by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
    have hk := Frontend.Slice.strOk_of_stringsOk (Proof.Lower.lower_strings hlow) hi
    simp only [Frontend.Slice.strOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hk
    rw [hS.size]
    apply Nat.mul_pos (Nat.pos_of_ne_zero hk.1.1.2)
    unfold C.unitSize
    rcases hk.1.2 with (h | h) | h <;> (show 0 < (Target.x86_64_linux.intLayout x.2.elem).size; omega)
  refine ⟨halive, hborn, hdied, ?_, hpos, ?_, hrevealed, hexposed, fun _ => hS.owner,
    fun _ => .inl ⟨x.1, _, _, hG, hy', rfl, rfl⟩, (fun hw => by simp [Bridge.wSel, Bridge.kindWritable, hS.kind] at hw), ?_,
    (by rw [hS.owner]; decide), fun _ _ => ⟨x.1, _, _, hG, hy', rfl⟩, hvol, hcover⟩
  · rw [hS.size]
    exact lit_symsOf_at hl hx
  · intro a ha
    rw [hS.align]
    exact (halign x.1 _ _ hG hy' a ha).2
  · intro uo f hk
    rw [hS.kind] at hk; cases hk

/-- **The startup memory** is a `Bridge.StartMem` of the units after the
passes, for units that retain nothing (as the compiler lowers them). -/
theorem startMem_of (hl : (units.map (·.2)).mapM lower = .ok lcs) (hwf : (srcAt .x86_64_linux units foreign).WF)
    (hU' : Bridge.FuncSymsUnique (middles os lcs)) {FL : Bridge.FlatLayout}
    (halign : ∀ u G (y : Lc.Global), (middles os lcs)[u]? = some G → y ∈ G.globals → ∀ a,
      FL.symAddr (Cfg.symOfRef u y.name) = some a → 0 < y.align ∧ a % y.align = 0)
    {m₀ : C.Mem} (hm : C.InitMem (srcAt .x86_64_linux units foreign) m₀) (hnext : m₀.next = (srcAt .x86_64_linux units foreign).statics.length)
    (hrev : ∀ b s blk a, (srcAt .x86_64_linux units foreign).statics[b]? = some s → m₀.blocks b = some blk → blk.addr = some a →
      FL.symAddr s = some a)
    (hvc : ∀ b s blk a i, (srcAt .x86_64_linux units foreign).statics[b]? = some s → m₀.blocks b = some blk → FL.symAddr s = some a →
      i < blk.size → FL.volB (a + i) = true → blk.VolBits i 1 (fun _ => 255))
    (hcv : ∀ b s blk a j k, (srcAt .x86_64_linux units foreign).statics[b]? = some s → m₀.blocks b = some blk →
      FL.symAddr s = some a → blk.VolatileAt j k → FL.volB (a + j) = true) :
    Bridge.StartMem (middles os lcs) FL m₀ where
  next := by rw [syms_at hl]; exact hnext
  clock := hm.clock
  constraints c hc := by rw [hm.constraints] at hc; cases hc
  blocks b s hsb := by
    unfold Bridge.symAt at hsb
    rw [syms_at hl] at hsb
    cases hsy : (srcAt .x86_64_linux units foreign).syms[b]? with
    | some s' =>
      rw [Proof.Lower.statics_getElem?_syms hsy] at hsb; cases hsb
      obtain ⟨blk, hb, hib, ha, hbo, hd⟩ := hm.blocks b s hsy
      exact ⟨blk, hb, startBlock_of hl hwf hU' halign hm
        (fun b s blk a hs => hrev b s blk a (Proof.Lower.statics_getElem?_syms hs)) hsy hb hib ha hbo hd
        (fun a i => hvc b s blk a i (Proof.Lower.statics_getElem?_syms hsy) hb)
        (fun a j k => hcv b s blk a j k (Proof.Lower.statics_getElem?_syms hsy) hb)⟩
    | none =>
      rw [Proof.Lower.statics_lit hsy] at hsb
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hsb
      have hlen : (srcAt .x86_64_linux units foreign).syms.length ≤ b := List.getElem?_eq_none_iff.1 hsy
      obtain ⟨blk, hb, hS, ha, hbo, hd, -⟩ := hm.strs _ x hx
      rw [Nat.add_sub_cancel' hlen] at hb
      refine ⟨blk, hb, startBlock_lit hl halign hm (List.mem_of_getElem? hx) hb hS ha hbo hd
        (fun a h => hrev b _ blk a ?_ hb h) (fun a i => hvc b _ blk a i ?_ hb) (fun a j k => hcv b _ blk a j k ?_ hb)⟩
      all_goals rw [Proof.Lower.statics_lit hsy, hx]; rfl
  noOther b hb := by
    rw [syms_at hl] at hb
    exact hm.noOther b (by rw [hnext]; exact hb)

end At

/-- **Piece 2, `StartBlocksPiece`**: a startup memory of the source of the
shape `StartShape` is a `Bridge.StartMem` of the units after the passes
under the layout. -/
theorem startBlocksPiece : StartBlocksPiece := by
  intro prof units lcs objs bases commons foreign envRet L st s₀ m₀ hP hm₀ hsh
  obtain ⟨hp, hb, hbs, hal, hf, hL, hwf, hld, hos, -⟩ := hP
  have hl : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
  have he := (emit_of_pipeline hp).1
  have hlen := (emit_of_pipeline hp).2
  have hI := iface_lower units foreign lcs objs hp hwf
  exact startMem_of hl hwf (funcSymsUnique_at hp hwf)
    (Proof.Emit.globalAlign_of he hlen hb hbs hal (linkOut_of_pipeline hp hf hL) hld hI (commEnv_lower hp hos hwf))
    hm₀ hsh.next hsh.revealed
    (vols_correspond hp hb hbs hf hL hwf hld hos hm₀ (volsCovered hwf)) (vols_cover hp hwf hm₀)

end VerifiedCC.Main
