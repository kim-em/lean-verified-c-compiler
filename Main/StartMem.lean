/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.EmitLayout
import Main.StartSize
import Main.EnvExt
import VerifiedCC.Proof.Emit.TotalUnit
import VerifiedCC.Proof.CStep.Sub

/-!
# Piece 1 of `bridge_init`: the startup memory (`StartMemPiece`)

The startup memory of a loaded linked image (`startMem`): one block per
symbol of the source (`blockFor`, by the symbol's definitions and
declarations, as `C.InitBlock` describes it), no block of the
environment's own static storage; an object of the environment holds the
loaded bytes, as integers; a block is shared (and revealed, at the
symbol's address in the layout) exactly if the environment can reach it
(`C.ExportReach`, which reads no address, so it is computed on the
memory with every block unshared, `preMem`, `exportReach_similar`).

`startMem_spec` proves it a `C.InitMem` of the shape `StartShape` from
facts of the units (`BlockFacts`: linking's checks, `Bounds.alignPow2`,
and complete, positive sizes) and of the layout (`AddrFacts`, which
`addrFacts_of` derives from `FlatLayout.WF` and `LinkFacts`).
`startMemPiece_of` assembles `StartMemPiece` from the pipeline, given
the alignment of each symbol's address for its block and the mapping
of the environment's objects. `startAlign` and `startMapped` prove both
from the layout (`FlatLayout.WF.globalAlign`) and the link's
`Open.declsFit` (`declsFit_env`), so `startMemPiece` proves
`StartMemPiece`.
-/

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Main.StartBuild

variable {prof : VerifiedCC.Target.Link.Profile}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.Target VerifiedCC.Compile VerifiedCC.IR VerifiedCC.Backend

theorem symOf_unit {u : Nat} {n : String} {l : Linkage} {s : Sym} (h : symOf u n l = s) :
    s.unit = none ∨ s.unit = some u := by
  subst h; unfold symOf; split <;> simp

theorem mem_unitsOf {S : Linked} {u : Nat} {P : Ast.Program} (hP : S.units[u]? = some P) {s : Sym}
    (hs : s.unit = none ∨ s.unit = some u) : (u, P) ∈ S.unitsOf s := by
  unfold Linked.unitsOf
  rcases hs with hs | hs <;> rw [hs]
  · simp only [List.mem_map]
    exact ⟨(P, u), List.mk_mem_zipIdx_iff_getElem?.2 hP, rfl⟩
  · simp [hP]

theorem mem_objDecls {S : Linked} {u : Nat} {P : Ast.Program} (hP : S.units[u]? = some P) {g : GlobalVar}
    (hg : g ∈ P.globals.toList) : (u, g) ∈ S.objDecls (symOf u g.symbol g.linkage) := by
  unfold Linked.objDecls
  refine List.mem_flatMap.2 ⟨(u, P), mem_unitsOf hP (symOf_unit rfl), ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨g, ⟨hg, rfl⟩, rfl⟩

theorem mem_funDecls {S : Linked} {u : Nat} {P : Ast.Program} (hP : S.units[u]? = some P) {f : FunctionDecl}
    (hf : f ∈ P.functions.toList) : (u, f) ∈ S.funDecls (symOf u f.symbol f.linkage) := by
  unfold Linked.funDecls
  refine List.mem_flatMap.2 ⟨(u, P), mem_unitsOf hP (symOf_unit rfl), ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨f, ⟨hf, rfl⟩, rfl⟩

/-- A symbol of the program is declared as an object or as a function. -/
theorem decl_of_mem_syms {S : Linked} {s : Sym} (hs : s ∈ S.syms) : S.objDecls s ≠ [] ∨ S.funDecls s ≠ [] := by
  unfold Linked.syms at hs
  rw [Proof.Progress.mem_dedup] at hs
  obtain ⟨⟨P, u⟩, hPu, hs⟩ := List.mem_flatMap.1 hs
  have hP : S.units[u]? = some P := List.mk_mem_zipIdx_iff_getElem?.1 hPu
  unfold unitSyms at hs
  rcases List.mem_append.1 hs with h | h
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
    exact .inl (List.ne_nil_of_mem (mem_objDecls hP (List.mem_filter.1 hg).1))
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
    exact .inr (List.ne_nil_of_mem (mem_funDecls hP (List.mem_filter.1 hf).1))

theorem scalarSize_compat {T : Target} {R : Nat → Nat → Bool} {E : VerifiedCC.C.EnumCmp} {t t' : CType} (h : tyCompatIn R E t t' = true) {n n' : Nat}
    (hn : scalarSize T t = some n) (hn' : scalarSize T t' = some n') : n = n' := by
  cases t <;> cases t' <;> simp [scalarSize, tyCompatIn] at hn hn' h
  · rw [← hn, ← hn', IntKind.eq_of_beq' h]
  · rename_i a b
    obtain ⟨-, rfl⟩ := hn; obtain ⟨-, rfl⟩ := hn'
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  · rename_i a b
    obtain ⟨-, rfl⟩ := hn; obtain ⟨-, rfl⟩ := hn'
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  · rw [← hn, ← hn']
  · rw [← hn, ← hn']
  · rcases h.2 with hs | hs
    · rw [← hn.2, ← hn'.2, hs]
    · rename_i a _ _ _ _ _
      cases a <;> simp_all [atomicScalarOk]

theorem sizeOf_compat {T : Target} {R : Nat → Nat → Bool} {E : VerifiedCC.C.EnumCmp} {t t' : CType} (h : tyCompatIn R E t t' = true) {n n' : Nat}
    (hn : C.sizeOf T t = some n) (hn' : C.sizeOf T t' = some n') : n = n' := by
  cases t with
  | array e k =>
    cases t' with
    | array e' k' =>
      obtain ⟨t, q, w⟩ := e; obtain ⟨t', q', w'⟩ := e'
      cases k <;> cases k' <;> simp [C.sizeOf, scalarSize, tyCompatIn, qtCompatIn] at hn hn' h
      rename_i a b
      obtain ⟨⟨-, hc⟩, hk⟩ := h
      have hab : a = b := by simpa [arrayLenCompat] using hk
      obtain ⟨x, hx, rfl⟩ := hn; obtain ⟨y, hy, rfl⟩ := hn'
      rw [scalarSize_compat hc hx hy, hab]
    | _ => simp [tyCompatIn] at h
  | _ =>
    cases t' with
    | array => simp [tyCompatIn] at h
    | _ => exact scalarSize_compat (T := T) h hn hn'

/-- The declaration with the largest alignment (the first such). -/
def maxDecl : List (Nat × GlobalVar) → Option (Nat × GlobalVar)
  | [] => none
  | d :: ds => match maxDecl ds with
    | some d' => if d.2.align < d'.2.align then some d' else some d
    | none => some d

theorem maxDecl_mem : ∀ {ds : List (Nat × GlobalVar)} {d}, maxDecl ds = some d → d ∈ ds
  | [], _, h => by simp [maxDecl] at h
  | x :: ds, d, h => by
    simp only [maxDecl] at h
    split at h
    · rename_i d' hd'
      split at h
      · cases h; exact List.mem_cons_of_mem _ (maxDecl_mem hd')
      · cases h; exact List.mem_cons_self
    · cases h; exact List.mem_cons_self

theorem maxDecl_isSome : ∀ {ds : List (Nat × GlobalVar)}, ds ≠ [] → (maxDecl ds).isSome
  | [], h => absurd rfl h
  | x :: ds, _ => by simp only [maxDecl]; split <;> (try split) <;> rfl

theorem maxDecl_le : ∀ {ds : List (Nat × GlobalVar)} {d}, maxDecl ds = some d → ∀ d' ∈ ds, d'.2.align ≤ d.2.align
  | [], _, h => by simp [maxDecl] at h
  | x :: ds, d, h => by
    simp only [maxDecl] at h
    intro d' hd'
    split at h
    · rename_i e he
      have ih := maxDecl_le he
      split at h <;> cases h
      · rcases List.mem_cons.1 hd' with rfl | hd'
        · omega
        · exact ih d' hd'
      · rcases List.mem_cons.1 hd' with rfl | hd'
        · exact Nat.le_refl _
        · have := ih d' hd'; omega
    · cases h
      rename_i hn
      rcases List.mem_cons.1 hd' with rfl | hd'
      · exact Nat.le_refl _
      · cases ds with
        | nil => simp at hd'
        | cons y ys => exact absurd (maxDecl_isSome (List.cons_ne_nil y ys)) (by rw [hn]; simp)

def Pow2 (a : Nat) : Prop := 0 < a ∧ 2 ^ Nat.log2 a = a

theorem pow2_dvd {a b : Nat} (ha : Pow2 a) (hb : Pow2 b) (h : a ≤ b) : a ∣ b := by
  rw [← ha.2, ← hb.2] at h ⊢
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).1 h)

theorem maxDecl_dvd {ds : List (Nat × GlobalVar)} {d} (h : maxDecl ds = some d) (hp : ∀ d ∈ ds, Pow2 d.2.align) :
    ∀ d' ∈ ds, d'.2.align ∣ d.2.align :=
  fun d' hd' => pow2_dvd (hp d' hd') (hp d (maxDecl_mem h)) (maxDecl_le h d' hd')

/-- The size of the startup block of an object the units declare and no
unit defines: that of a declaration of complete type; with none (every
unit declares it `T a[];`), the layout's extent of it
(`Bridge.FlatLayout.ext`: under `Emit.layout`, the size of the object
symbol the link selects; issue #1207). -/
def envSize (S : Linked) (FL : Bridge.FlatLayout) (s : Sym) : Nat :=
  match (S.objDecls s).findSome? fun d => C.objSize S.target (S.comps d.1) d.2.type.ty with
  | some n => n
  | none => (FL.ext.lookup s).getD 1

/-- The declaration giving an environment object's alignment and kind. -/
def envDecl (S : Linked) (s : Sym) : GlobalVar := ((maxDecl (S.objDecls s)).map (·.2)).getD default

open Classical in
/-- The declaration giving an environment object's declared type: the
first complete one, as `typedSize` sizes it, else the first used
declaration of an array of unknown length (`InitBlock.objEnv`). -/
noncomputable def envTyDecl (S : Linked) (s : Sym) : Option (Nat × GlobalVar) :=
  ((S.objDecls s).find? fun d => (C.typedSize S.target (S.comps d.1) (S.enums d.1) d.2.type.ty).isSome).or
    ((S.objDecls s).find? fun d => decide (S.DeclUsed d) && (C.incElemSize S.target (S.comps d.1) d.2.type.ty).isSome)

/-- An environment object's declared type (`Block.ty`). -/
noncomputable def envTy (S : Linked) (s : Sym) : DeclTy :=
  match envTyDecl S s with
  | some d => S.declTy d.1 d.2.type
  | none => .unknown

/-- The revealed address of a block: the layout's, if shared. -/
def revealAt (FL : Bridge.FlatLayout) (sh : Bool) (s : Sym) : Option Nat := if sh then FL.symAddr s else none

/-- The startup block of symbol `s`, shared (and revealed at the layout's
address) or not. An object of the environment holds the loaded bytes. -/
noncomputable def blockFor (S : Linked) (FL : Bridge.FlatLayout) (f₀ : Nat → Option (BitVec 8)) (sh : Bool)
    (s : Sym) : Block :=
  match S.funDefs s with
  | [(u, _, _)] =>
    { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := revealAt FL sh s, exposed := sh, born := 0,
      died := none, shared := sh, kind := .function (some u) s.name, owner := .unit, ty := .untyped }
  | _ =>
    if S.funDecls s ≠ [] then
      { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := revealAt FL sh s, exposed := sh, born := 0,
        died := none, shared := sh, kind := .function none s.name, owner := .env, ty := .untyped }
    else match S.objDefs s with
    | [(u, g)] =>
      let n := (C.objSize S.target (S.comps u) g.type.ty).getD 0
      let bs := (initBytes S u g n).getD []
      { size := n, align := g.align, contents := fun i => bs.getD i .undef, alive := true, addr := revealAt FL sh s, exposed := sh,
        born := 0, died := none, shared := sh, kind := .object true, owner := .unit, ty := S.declTy u g.type }
    | _ =>
      { size := envSize S FL s, align := (envDecl S s).align,
        contents := fun i => match FL.symAddr s with
          | some a => match f₀ (a + i) with
            | some w => .int w
            | none => .int 0
          | none => .int 0,
        alive := true, addr := revealAt FL sh s, exposed := sh, born := 0, died := none, shared := sh,
        kind := .object ((S.objDecls s).any fun d => !constObj d.2.type),
        owner := .env, ty := envTy S s }

/-- The facts of the program the startup blocks need: linking's checks,
power-of-two alignments (`Bounds.alignPow2`), and a declaration of
complete, positive size of every object symbol (the lowering's), or,
when no declaration has a size, a used one of an array of unknown length
(issue #1207). -/
structure BlockFacts (S : Linked) : Prop where
  wf : S.WF
  pow2 : ∀ s ∈ S.syms, ∀ d ∈ S.objDecls s, Pow2 d.2.align
  complete : ∀ s ∈ S.syms, S.objDecls s ≠ [] →
    (∃ d ∈ S.objDecls s, ∃ n, C.objSize S.target (S.comps d.1) d.2.type.ty = some n ∧ 0 < n) ∨
    ((∀ d ∈ S.objDecls s, C.objSize S.target (S.comps d.1) d.2.type.ty = none) ∧
      ∃ d ∈ S.objDecls s, S.DeclUsed d ∧ (C.incElemSize S.target (S.comps d.1) d.2.type.ty).isSome)

/-- The facts of the layout the startup block of an object no declaration
sizes needs: a layout extent of it (`Bridge.FlatLayout.ext`), positive
and a multiple of each used declaration's element size (from
`Open.declsFit`'s (f), `EnvExt.ext_free`). -/
structure ExtFacts (S : Linked) (FL : Bridge.FlatLayout) : Prop where
  ext : ∀ s ∈ S.syms, S.objDefs s = [] → (∀ d ∈ S.objDecls s, C.objSize S.target (S.comps d.1) d.2.type.ty = none) →
    ∀ d ∈ S.objDecls s, S.DeclUsed d → ∀ e, C.incElemSize S.target (S.comps d.1) d.2.type.ty = some e →
    ∃ n, FL.ext.lookup s = some n ∧ 0 < n ∧ e ∣ n

theorem findSome_spec {α β : Type} {f : α → Option β} : ∀ {l : List α} {b : β}, l.findSome? f = some b →
    ∃ a ∈ l, f a = some b
  | [], _, h => by simp at h
  | x :: l, b, h => by
    simp only [List.findSome?_cons] at h
    split at h
    · rename_i hx; cases h; exact ⟨x, List.mem_cons_self, hx⟩
    · obtain ⟨a, ha, hfa⟩ := findSome_spec h; exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

theorem findSome_isSome {α β : Type} {f : α → Option β} : ∀ {l : List α} {a : α}, a ∈ l → (f a).isSome →
    (l.findSome? f).isSome
  | [], _, h, _ => by simp at h
  | x :: l, a, h, ha => by
    simp only [List.findSome?_cons]
    split
    · rfl
    · rename_i hx
      rcases List.mem_cons.1 h with rfl | h
      · rw [hx] at ha; cases ha
      · exact findSome_isSome h ha

/-- An environment object's size, when a declaration gives one, is every
complete declaration's. -/
theorem envSize_sized {S : Linked} (hwf : S.WF) (FL : Bridge.FlatLayout) {s : Sym} (hs : s ∈ S.syms)
    {d₀ : Nat × GlobalVar} (hd₀ : d₀ ∈ S.objDecls s) {n₀ : Nat}
    (hn₀ : C.objSize S.target (S.comps d₀.1) d₀.2.type.ty = some n₀) :
    ∀ d ∈ S.objDecls s, ∀ n, C.objSize S.target (S.comps d.1) d.2.type.ty = some n → envSize S FL s = n := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1
    (findSome_isSome (f := fun d : Nat × GlobalVar => C.objSize S.target (S.comps d.1) d.2.type.ty) hd₀
      (by rw [hn₀]; rfl))
  obtain ⟨d₁, hd₁, hm₁⟩ := findSome_spec hm
  have hsz : envSize S FL s = m := by unfold envSize; rw [hm]
  exact fun d hd n hn => hsz.trans (hwf.sameSize s hs d₁ hd₁ d hd _ _ hm₁ hn)

/-- An environment object's size when no declaration gives one: the
layout's extent (`ExtFacts`). -/
theorem envSize_free {S : Linked} {FL : Bridge.FlatLayout} (hX : ExtFacts S FL) {s : Sym} (hs : s ∈ S.syms)
    (hdefs : S.objDefs s = []) (hnone : ∀ d ∈ S.objDecls s, C.objSize S.target (S.comps d.1) d.2.type.ty = none)
    {d : Nat × GlobalVar} (hd : d ∈ S.objDecls s) (hu : S.DeclUsed d) {e : Nat}
    (he : C.incElemSize S.target (S.comps d.1) d.2.type.ty = some e) :
    FL.ext.lookup s = some (envSize S FL s) ∧ 0 < envSize S FL s ∧
      ∀ d ∈ S.objDecls s, S.DeclUsed d → ∀ e, C.incElemSize S.target (S.comps d.1) d.2.type.ty = some e →
        e ∣ envSize S FL s := by
  obtain ⟨n, hl, hpos, -⟩ := hX.ext s hs hdefs hnone d hd hu e he
  have hf : ((S.objDecls s).findSome? fun d => C.objSize S.target (S.comps d.1) d.2.type.ty) = none :=
    List.findSome?_eq_none_iff.2 hnone
  have hsz : envSize S FL s = n := by unfold envSize; rw [hf, hl]; rfl
  refine ⟨by rw [hsz, hl], hsz ▸ hpos, fun d' hd' hu' e' he' => ?_⟩
  obtain ⟨n', hl', -, hdiv⟩ := hX.ext s hs hdefs hnone d' hd' hu' e' he'
  rw [hl] at hl'; cases hl'
  rw [hsz]; exact hdiv

theorem initBlock_blockFor {S : Linked} (hF : BlockFacts S) {FL : Bridge.FlatLayout} (hX : ExtFacts S FL)
    {s : Sym} (hs : s ∈ S.syms) (f₀ : Nat → Option (BitVec 8)) (sh : Bool) : InitBlock S s (blockFor S FL f₀ sh s) := by
  have hone := hF.wf.oneDef s hs
  unfold blockFor
  split
  · rename_i u f b hfd
    exact .fnUnit hfd rfl rfl rfl rfl rfl
  · rename_i hfd
    have hfd0 : S.funDefs s = [] := by
      match h : S.funDefs s, hfd with
      | [], _ => rfl
      | [(u, f, b)], hne => exact absurd rfl (hne u f b)
      | _ :: _ :: _, _ => rw [h] at hone; simp at hone; omega
    split
    · rename_i hdecl
      exact .fnEnv hdecl hfd0 rfl rfl rfl rfl rfl
    · rename_i hdecl
      have hdecl : S.funDecls s = [] := by simpa using hdecl
      split
      · rename_i u g hod
        have hmem : (u, g) ∈ S.objDefs s := by rw [hod]; exact List.mem_singleton_self _
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (hF.wf.defTypes s hs (u, g) hmem)
        obtain ⟨bs, hbs, -⟩ := hF.wf.initOK s hs (u, g) hmem n hn
        refine .objUnit hod hn hbs ?_ rfl rfl rfl ?_ rfl
        · simp [hn]
        · intro i; simp [hn, hbs]
      · rename_i hod
        have hod0 : S.objDefs s = [] := by
          match h : S.objDefs s, hod with
          | [], _ => rfl
          | [(u, g)], hne => exact absurd rfl (hne u g)
          | _ :: _ :: _, _ => rw [h] at hone; simp at hone; omega
        have hd : S.objDecls s ≠ [] := by
          rcases decl_of_mem_syms hs with h | h
          · exact h
          · exact absurd hdecl h
        obtain ⟨d, hdm⟩ := Option.isSome_iff_exists.1 (maxDecl_isSome hd)
        have he : envDecl S s = d.2 := by unfold envDecl; rw [hdm]; rfl
        -- The size: a declaration's (positive, and a multiple of each used
        -- element size, `Linked.WF.elemDiv`), or the layout's extent.
        have hsize : (∀ d ∈ S.objDecls s, ∀ n, C.objSize S.target (S.comps d.1) d.2.type.ty = some n →
              envSize S FL s = n) ∧
            (∀ d ∈ S.objDecls s, S.DeclUsed d → ∀ e, C.incElemSize S.target (S.comps d.1) d.2.type.ty = some e →
              e ∣ envSize S FL s) ∧ 0 < envSize S FL s := by
          rcases hF.complete s hs hd with ⟨d₀, hd₀, n₀, hn₀, hpos⟩ | ⟨hnone, d₀, hd₀, hu₀, hi₀⟩
          · have hsz := envSize_sized hF.wf FL hs hd₀ hn₀
            refine ⟨hsz, fun d' hd' hu' e he' => ?_, by rw [hsz d₀ hd₀ n₀ hn₀]; exact hpos⟩
            rw [hsz d₀ hd₀ n₀ hn₀]
            exact (hF.wf.elemDiv s hs d' hd' hu' d₀ hd₀ e n₀ he'
              (VerifiedCC.Proof.CStep.typedSize_of_objSize _ hn₀)).2.1
          · obtain ⟨e₀, he₀⟩ := Option.isSome_iff_exists.1 hi₀
            obtain ⟨-, hpos, hdiv⟩ := envSize_free hX hs hod0 hnone hd₀ hu₀ he₀
            refine ⟨fun d' hd' n hn => ?_, hdiv, hpos⟩
            rw [hnone d' hd'] at hn; cases hn
        refine .objEnv (u := d.1) (g := d.2) (maxDecl_mem hdm) hod0 hsize.1 hsize.2.1 (by rw [he]) ?_ (by rw [he]) rfl
          hsize.2.2 ?_
        · rw [he]; exact maxDecl_dvd hdm (hF.pow2 s hs)
        · -- The type: the first complete declaration's, else a used one's
          -- of an array of unknown length.
          cases ht : ((S.objDecls s).find? fun d =>
              (C.typedSize S.target (S.comps d.1) (S.enums d.1) d.2.type.ty).isSome) with
          | some d' =>
            have he' : envTyDecl S s = some d' := by unfold envTyDecl; rw [ht]; rfl
            refine ⟨d', List.mem_of_find?_eq_some ht, by simp only [envTy, he'], .inl ?_⟩
            simpa using List.find?_some ht
          | none =>
            rcases hF.complete s hs hd with ⟨d₀, hd₀, n₀, hn₀, -⟩ | ⟨hnone, d₀, hd₀, hu₀, hi₀⟩
            · exfalso
              have ht₀ := VerifiedCC.Proof.CStep.typedSize_of_objSize (es := S.enums d₀.1) _ hn₀
              rw [List.find?_eq_none] at ht
              exact absurd (by simp [ht₀]) (ht d₀ hd₀)
            · classical
              have hne : ((S.objDecls s).find? fun d => decide (S.DeclUsed d) &&
                  (C.incElemSize S.target (S.comps d.1) d.2.type.ty).isSome) ≠ none := by
                rw [Ne, List.find?_eq_none]; intro h; exact absurd (by simp [hu₀, hi₀]) (h d₀ hd₀)
              obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.1 hne
              have he' : envTyDecl S s = some d' := by
                unfold envTyDecl; rw [ht, Option.none_or]; exact hd'
              have hp := List.find?_some hd'
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
              exact ⟨d', List.mem_of_find?_eq_some hd', by simp only [envTy, he'], .inr ⟨hp.1, hp.2, hnone⟩⟩

/-! ### Reachability by the environment depends on no address -/

/-- The parts of a block that reachability reads. -/
def key (blk : Block) : Owner × Nat × (Nat → AByte) × Bool := (blk.owner, blk.size, blk.contents, blk.alive)

/-- Two memories that agree on what reachability reads. -/
def Similar (m m' : Mem) : Prop :=
  (∀ b, (m.blocks b).map key = (m'.blocks b).map key) ∧ m.ambChoice = m'.ambChoice ∧ m.ambRep = m'.ambRep

theorem Similar.symm {m m' : Mem} (h : Similar m m') : Similar m' m := ⟨fun b => (h.1 b).symm, h.2.1.symm, h.2.2.symm⟩

theorem Similar.block {m m' : Mem} (h : Similar m m') {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    ∃ blk', m'.blocks b = some blk' ∧ key blk' = key blk := by
  have := h.1 b
  rw [hb] at this
  cases h' : m'.blocks b with
  | none => rw [h'] at this; cases this
  | some blk' => rw [h'] at this; exact ⟨blk', rfl, (Option.some.inj this).symm⟩

theorem Similar.norm {m m' : Mem} (h : Similar m m') : m.norm = m'.norm := by
  have hs : ∀ b, m.blockSize b = m'.blockSize b := fun b => by
    have := h.1 b; unfold Mem.blockSize
    cases h1 : m.blocks b <;> cases h2 : m'.blocks b <;> rw [h1, h2] at this <;> simp_all [key]
  have ha : ∀ b, m.aliveB b = m'.aliveB b := fun b => by
    have := h.1 b; unfold Mem.aliveB
    cases h1 : m.blocks b <;> cases h2 : m'.blocks b <;> rw [h1, h2] at this <;> simp_all [key]
  funext p
  cases p <;> simp only [Mem.norm, Mem.choiceOf, h.2.1, h.2.2, hs, ha]

theorem exportReach_similar {S : Linked} {m m' : Mem} (h : Similar m m') {b : BlockId} (hr : ExportReach S m b) :
    ExportReach S m' b := by
  induction hr with
  | sym hs hu => exact .sym hs hu
  | env hb ho =>
    obtain ⟨blk', hb', hk⟩ := h.block hb
    have : blk'.owner = _ := congrArg (·.1) hk
    exact .env hb' (this.trans ho)
  | word _ hb' hsz hw ih =>
    obtain ⟨blk'', hb'', hk⟩ := h.block hb'
    have hsz' : blk''.size = _ := congrArg (·.2.1) hk
    have hc : blk''.contents = _ := congrArg (·.2.2.1) hk
    refine .word ih hb'' (by rw [hsz']; exact hsz) ?_
    obtain ⟨p, hp, hpb⟩ := hw
    refine ⟨p, ?_, by rw [← h.norm]; exact hpb⟩
    unfold Mem.getBytes; rw [hc]; exact hp

/-! ### The blocks' fields -/

section
variable {S : Linked} {FL : Bridge.FlatLayout} {f₀ : Nat → Option (BitVec 8)} {sh : Bool} {s : Sym}

theorem blockFor_shared : (blockFor S FL f₀ sh s).shared = sh := by
  unfold blockFor; split <;> (try split) <;> (try split) <;> rfl
theorem blockFor_exposed : (blockFor S FL f₀ sh s).exposed = sh := by
  unfold blockFor; split <;> (try split) <;> (try split) <;> rfl
theorem blockFor_addr : (blockFor S FL f₀ sh s).addr = revealAt FL sh s := by
  unfold blockFor; split <;> (try split) <;> (try split) <;> rfl
theorem blockFor_alive : (blockFor S FL f₀ sh s).alive = true := by
  unfold blockFor; split <;> (try split) <;> (try split) <;> rfl
theorem blockFor_born : (blockFor S FL f₀ sh s).born = 0 := by
  unfold blockFor; split <;> (try split) <;> (try split) <;> rfl
theorem blockFor_died : (blockFor S FL f₀ sh s).died = none := by
  unfold blockFor; split <;> (try split) <;> (try split) <;> rfl
theorem blockFor_regLike : (blockFor S FL f₀ sh s).regLike = false := by
  unfold blockFor; split <;> (try split) <;> (try split) <;> rfl
theorem blockFor_eff : (blockFor S FL f₀ sh s).eff = fun _ => none := by
  unfold blockFor; split <;> (try split) <;> (try split) <;> rfl
theorem blockFor_key (sh' : Bool) : key (blockFor S FL f₀ sh s) = key (blockFor S FL f₀ sh' s) := by
  unfold blockFor; split <;> (try split) <;> (try split) <;> rfl
theorem blockFor_size (sh' : Bool) (f₀' : Nat → Option (BitVec 8)) :
    (blockFor S FL f₀ sh s).size = (blockFor S FL f₀' sh' s).size := by
  unfold blockFor; split <;> (try split) <;> (try split) <;> rfl
theorem blockFor_align (sh' : Bool) (FL' : Bridge.FlatLayout) (f₀' : Nat → Option (BitVec 8)) :
    (blockFor S FL f₀ sh s).align = (blockFor S FL' f₀' sh' s).align := by
  unfold blockFor; split <;> (try split) <;> (try split) <;> rfl

theorem blockFor_kind (sh' : Bool) : (blockFor S FL f₀ sh s).kind = (blockFor S FL f₀ sh' s).kind := by
  unfold blockFor; split <;> (try split) <;> (try split) <;> rfl

/-- An object of the environment holds the loaded bytes, as integers. -/
theorem blockFor_env (ho : (blockFor S FL f₀ sh s).owner = .env) (hobj : (blockFor S FL f₀ sh s).isObject = true)
    (i : Nat) : (blockFor S FL f₀ sh s).contents i =
      match FL.symAddr s with
      | some a => match f₀ (a + i) with
        | some w => .int w
        | none => .int 0
      | none => .int 0 := by
  revert ho hobj
  unfold blockFor; split
  · intro ho; cases ho
  · split
    · intro _ hobj; simp [Block.isObject] at hobj
    · split
      · intro ho; cases ho
      · intro _ _; rfl

/-- The block of an object no unit defines and no unit declares a
function: the environment's, of size `envSize`. -/
theorem blockFor_env_size (hdefs : S.objDefs s = []) (hfd : S.funDecls s = []) :
    (blockFor S FL f₀ sh s).size = envSize S FL s := by
  have hfdefs : S.funDefs s = [] := by unfold Linked.funDefs; rw [hfd]; rfl
  unfold blockFor
  rw [hfdefs, hdefs]
  simp [hfd]

/-- An object of the environment: no unit defines it, none declares a
function of its name, and its block has size `envSize`. -/
theorem blockFor_envObj (hwf : S.WF) (hs : s ∈ S.syms) (ho : (blockFor S FL f₀ sh s).owner = .env)
    (hobj : (blockFor S FL f₀ sh s).isObject = true) :
    S.objDefs s = [] ∧ S.funDecls s = [] ∧ (blockFor S FL f₀ sh s).size = envSize S FL s := by
  have hone := hwf.oneDef s hs
  revert ho hobj
  unfold blockFor
  split
  · intro ho; cases ho
  · rename_i hfd
    split
    · intro _ hobj; simp [Block.isObject] at hobj
    · rename_i hdecl
      have hdecl : S.funDecls s = [] := by simpa using hdecl
      split
      · intro ho; cases ho
      · rename_i hod
        intro _ _
        have hod0 : S.objDefs s = [] := by
          match h : S.objDefs s, hod with
          | [], _ => rfl
          | [(u, g)], hne => exact absurd rfl (hne u g)
          | _ :: _ :: _, _ => rw [h] at hone; simp at hone; omega
        exact ⟨hod0, hdecl, rfl⟩
end

/-- The size of the startup block of `s` (as `blockFor`, under the
layout `FL`, whose extents size an object no declaration sizes). -/
noncomputable def symSize (S : Linked) (FL : Bridge.FlatLayout) (s : Sym) : Nat :=
  (blockFor S FL (fun _ => none) false s).size
/-- The alignment of the startup block of `s` (as `blockFor`). -/
noncomputable def symAlign (S : Linked) (s : Sym) : Nat := (blockFor S ⟨fun _ => none, fun _ => none, 0, 0, [], []⟩ (fun _ => none) false s).align

/-! ### The string literals' blocks -/

/-- The startup block of the string literal `d` of unit `u` (`C.StrBlock`),
shared (and revealed at the layout's address) or not. -/
def litBlock (S : Linked) (FL : Bridge.FlatLayout) (sh : Bool) (u : Nat) (d : StringData) : Block :=
  { size := d.units.size * unitSize S.target d.elem, align := (S.target.intLayout d.elem).align,
    contents := fun i => (unitBytes (unitSize S.target d.elem) d.units.toList).getD i .undef, alive := true,
    addr := revealAt FL sh ⟨some u, d.symbol⟩, exposed := sh, born := 0, died := none, shared := sh,
    kind := .object false, owner := .unit, ty := S.declTy u (strTy d) }

/-- The startup block of static object `b` (`Linked.statics`): a
symbol's (`blockFor`), then a string literal's (`litBlock`). -/
noncomputable def blockAt (S : Linked) (FL : Bridge.FlatLayout) (f₀ : Nat → Option (BitVec 8)) (sh : Bool)
    (b : Nat) : Option Block :=
  match S.syms[b]? with
  | some s => some (blockFor S FL f₀ sh s)
  | none => (S.strs[b - S.syms.length]?).map fun x => litBlock S FL sh x.1 x.2

/-- The block at a static object's index: its symbol's, or its literal's. -/
theorem blockAt_cases {S : Linked} {FL : Bridge.FlatLayout} {f₀ : Nat → Option (BitVec 8)} {sh : Bool} {b : Nat}
    {blk : Block} (h : blockAt S FL f₀ sh b = some blk) :
    (∃ s, S.syms[b]? = some s ∧ S.statics[b]? = some s ∧ blk = blockFor S FL f₀ sh s) ∨
      ∃ x, S.syms[b]? = none ∧ S.strs[b - S.syms.length]? = some x ∧
        S.statics[b]? = some ⟨some x.1, x.2.symbol⟩ ∧ blk = litBlock S FL sh x.1 x.2 := by
  unfold blockAt at h
  split at h
  · rename_i s hs
    cases h
    exact .inl ⟨s, hs, Proof.Lower.statics_getElem?_syms hs, rfl⟩
  · rename_i hs
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨x, hs, hx, by rw [Proof.Lower.statics_lit hs, hx]; rfl, rfl⟩

theorem blockAt_isSome {S : Linked} {FL : Bridge.FlatLayout} {f₀ : Nat → Option (BitVec 8)} {sh : Bool} {b : Nat}
    {s : Sym} (h : S.statics[b]? = some s) : (blockAt S FL f₀ sh b).isSome := by
  unfold blockAt
  split
  · rfl
  · rename_i hs
    rw [Proof.Lower.statics_lit hs] at h
    obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 h
    simp [hx]

theorem blockAt_none {S : Linked} {FL : Bridge.FlatLayout} {f₀ : Nat → Option (BitVec 8)} {sh : Bool} {b : Nat}
    (h : S.statics.length ≤ b) : blockAt S FL f₀ sh b = none := by
  rw [Linked.statics_length] at h
  unfold blockAt
  split
  · rename_i s hs; have := (List.getElem?_eq_some_iff.1 hs).1; omega
  · rw [List.getElem?_eq_none (by omega)]; rfl

theorem blockAt_map {α : Type} {S : Linked} {FL FL' : Bridge.FlatLayout} {f₀ f₀' : Nat → Option (BitVec 8)} {sh sh' : Bool}
    {b : Nat} {F : Block → α} (hF : ∀ s, F (blockFor S FL f₀ sh s) = F (blockFor S FL' f₀' sh' s))
    (hL : ∀ u d, F (litBlock S FL sh u d) = F (litBlock S FL' sh' u d)) :
    (blockAt S FL f₀ sh b).map F = (blockAt S FL' f₀' sh' b).map F := by
  unfold blockAt
  split
  · simp [hF]
  · cases S.strs[b - S.syms.length]? with
    | none => rfl
    | some x => simp [hL]

/-- The size of the startup block of static object `b`, under the layout `FL`. -/
noncomputable def stSize (S : Linked) (FL : Bridge.FlatLayout) (b : Nat) : Nat :=
  ((blockAt S FL (fun _ => none) false b).map (·.size)).getD 0
/-- The alignment of the startup block of static object `b`. -/
noncomputable def stAlign (S : Linked) (b : Nat) : Nat :=
  ((blockAt S ⟨fun _ => none, fun _ => none, 0, 0, [], []⟩ (fun _ => none) false b).map (·.align)).getD 0

theorem blockAt_size {S : Linked} {FL : Bridge.FlatLayout} {f₀ : Nat → Option (BitVec 8)} {sh : Bool} {b : Nat}
    {blk : Block} (h : blockAt S FL f₀ sh b = some blk) : blk.size = stSize S FL b := by
  have := blockAt_map (F := (·.size)) (S := S) (b := b) (FL := FL) (f₀ := f₀) (sh := sh)
    (FL' := FL) (f₀' := fun _ => none) (sh' := false)
    (fun _ => blockFor_size _ _) (fun _ _ => rfl)
  rw [h] at this
  unfold stSize; rw [← this]; rfl

theorem blockAt_align {S : Linked} {FL : Bridge.FlatLayout} {f₀ : Nat → Option (BitVec 8)} {sh : Bool} {b : Nat}
    {blk : Block} (h : blockAt S FL f₀ sh b = some blk) : blk.align = stAlign S b := by
  have := blockAt_map (F := (·.align)) (S := S) (b := b) (FL := FL) (f₀ := f₀) (sh := sh)
    (FL' := ⟨fun _ => none, fun _ => none, 0, 0, [], []⟩) (f₀' := fun _ => none) (sh' := false)
    (fun _ => blockFor_align _ _ _) (fun _ _ => rfl)
  rw [h] at this
  unfold stAlign; rw [← this]; rfl

theorem stSize_sym {S : Linked} {FL : Bridge.FlatLayout} {b : Nat} {s : Sym} (h : S.syms[b]? = some s) :
    stSize S FL b = symSize S FL s := by
  unfold stSize blockAt; rw [h]; rfl

theorem stAlign_sym {S : Linked} {b : Nat} {s : Sym} (h : S.syms[b]? = some s) : stAlign S b = symAlign S s := by
  unfold stAlign blockAt; rw [h]; rfl

theorem stSize_lit {S : Linked} {FL : Bridge.FlatLayout} {b : Nat} {x : Nat × StringData} (h : S.syms[b]? = none)
    (hx : S.strs[b - S.syms.length]? = some x) : stSize S FL b = x.2.units.size * unitSize S.target x.2.elem := by
  unfold stSize blockAt; rw [h, hx]; rfl

theorem stAlign_lit {S : Linked} {b : Nat} {x : Nat × StringData} (h : S.syms[b]? = none)
    (hx : S.strs[b - S.syms.length]? = some x) : stAlign S b = (S.target.intLayout x.2.elem).align := by
  unfold stAlign blockAt; rw [h, hx]; rfl

/-! ### The startup memory -/

/-- The startup memory, every block unshared. -/
noncomputable def preMem (S : Linked) (FL : Bridge.FlatLayout) (f₀ : Nat → Option (BitVec 8)) : Mem :=
  { blocks := blockAt S FL f₀ false, next := S.statics.length, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

open Classical in
/-- **The startup memory**'s blocks: one per static object (a symbol or a
string literal), shared (and revealed at its address in the layout) if
the environment can reach it. -/
noncomputable def startMem₀ (S : Linked) (FL : Bridge.FlatLayout) (f₀ : Nat → Option (BitVec 8)) : Mem :=
  { blocks := fun b => blockAt S FL f₀ (decide (ExportReach S (preMem S FL f₀) b)) b,
    next := S.statics.length, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- **The startup memory**: `startMem₀`, with its own shared view as the
one view at a handoff (`C.InitMem.handoffViews`, #699). -/
noncomputable def startMem (S : Linked) (FL : Bridge.FlatLayout) (f₀ : Nat → Option (BitVec 8)) : Mem :=
  { startMem₀ S FL f₀ with handoffViews := [(startMem₀ S FL f₀).sharedView] }

theorem similar_pre (S : Linked) (FL : Bridge.FlatLayout) (f₀ : Nat → Option (BitVec 8)) :
    Similar (preMem S FL f₀) (startMem S FL f₀) := by
  refine ⟨fun b => ?_, rfl, rfl⟩
  simp only [preMem, startMem, startMem₀]
  exact blockAt_map (fun _ => blockFor_key _) (fun _ _ => rfl)

theorem startMem_reach {S : Linked} {FL : Bridge.FlatLayout} {f₀ : Nat → Option (BitVec 8)} {b : BlockId} :
    ExportReach S (startMem S FL f₀) b ↔ ExportReach S (preMem S FL f₀) b :=
  ⟨exportReach_similar (similar_pre S FL f₀).symm, exportReach_similar (similar_pre S FL f₀)⟩

/-- The facts of the layout and the loaded memory the startup memory
needs: every static object has an address in the layout, aligned for its
block, positive and within the address space; distinct static objects'
blocks are disjoint; an object of the environment is mapped. -/
structure AddrFacts (S : Linked) (FL : Bridge.FlatLayout) (f₀ : Nat → Option (BitVec 8)) : Prop where
  addr : ∀ (b : Nat) s, S.statics[b]? = some s → ∃ a, FL.symAddr s = some a ∧ a % stAlign S b = 0 ∧ 0 < a ∧
    a + stSize S FL b ≤ Mem.addrBound
  disjoint : ∀ (b b' : Nat) s s' a a', b ≠ b' → S.statics[b]? = some s → S.statics[b']? = some s' →
    FL.symAddr s = some a → FL.symAddr s' = some a' → a + stSize S FL b ≤ a' ∨ a' + stSize S FL b' ≤ a
  envMapped : ∀ (b : Nat) s a, S.syms[b]? = some s → (blockFor S FL f₀ false s).owner = .env →
    (blockFor S FL f₀ false s).isObject = true → FL.symAddr s = some a → ∀ i, i < symSize S FL s → (f₀ (a + i)).isSome

open Classical in
theorem startMem_blocks {S : Linked} {FL : Bridge.FlatLayout} {f₀ : Nat → Option (BitVec 8)} {b : BlockId}
    {blk : Block} (h : (startMem S FL f₀).blocks b = some blk) :
    blockAt S FL f₀ (decide (ExportReach S (preMem S FL f₀) b)) b = some blk := h

/-- The address of a static object's block, if revealed, is its address in the layout. -/
theorem blockAt_addr {S : Linked} {FL : Bridge.FlatLayout} {f₀ : Nat → Option (BitVec 8)} {sh : Bool} {b : Nat}
    {blk : Block} (h : blockAt S FL f₀ sh b = some blk) :
    ∃ s, S.statics[b]? = some s ∧ blk.addr = revealAt FL sh s ∧ blk.shared = sh ∧ blk.exposed = sh := by
  rcases blockAt_cases h with ⟨s, -, hs, rfl⟩ | ⟨x, -, -, hs, rfl⟩
  · exact ⟨s, hs, blockFor_addr, blockFor_shared, blockFor_exposed⟩
  · exact ⟨_, hs, rfl, rfl, rfl⟩

open Classical in
/-- **Piece 1, from the facts**: the startup memory is a `C.InitMem` of
the program, of the shape `StartShape`. -/
theorem startMem_spec {S : Linked} {FL : Bridge.FlatLayout} {f₀ : Nat → Option (BitVec 8)} (hB : BlockFacts S)
    (hX : ExtFacts S FL) (hA : AddrFacts S FL f₀) :
    C.InitMem S (startMem S FL f₀) ∧ StartShape S FL f₀ (startMem S FL f₀) := by
  have hsz : ∀ {sh s}, (blockFor S FL f₀ sh s).size = symSize S FL s := blockFor_size _ _
  have hal : ∀ {sh s}, (blockFor S FL f₀ sh s).align = symAlign S s := blockFor_align _ _ _
  refine ⟨⟨by simp [startMem, startMem₀, Linked.statics_length], rfl, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl, ?_, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ hb => by
      rcases blockAt_cases (startMem_blocks hb) with ⟨_, -, -, rfl⟩ | ⟨_, -, -, -, rfl⟩
      · exact blockFor_regLike
      · rfl,
    fun _ _ hb => by
      rcases blockAt_cases (startMem_blocks hb) with ⟨_, -, -, rfl⟩ | ⟨_, -, -, -, rfl⟩
      · exact blockFor_eff
      · rfl⟩, ⟨rfl, ?_, ?_, ?_⟩⟩
  · intro b s hs
    refine ⟨_, by simp only [startMem, startMem₀, blockAt, hs]; rfl, initBlock_blockFor hB hX (List.mem_of_getElem? hs) f₀ _, blockFor_alive,
      blockFor_born, blockFor_died⟩
  · intro i x hx
    have hs : S.syms[S.syms.length + i]? = none := List.getElem?_eq_none (by omega)
    refine ⟨_, by simp only [startMem, startMem₀, blockAt, hs, Nat.add_sub_cancel_left, hx]; rfl,
      ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  · intro b h1 h2; exact absurd h2 (by simp [startMem, startMem₀, Linked.statics_length]; omega)
  · intro b h; exact blockAt_none (by simpa [startMem, startMem₀] using h)
  · intro b blk hb ho hobj i _
    rcases blockAt_cases (startMem_blocks hb) with ⟨s, -, -, rfl⟩ | ⟨x, -, -, -, rfl⟩
    · refine .inl ?_
      rw [blockFor_env ho hobj]
      split
      · split
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · cases ho
  · intro b blk hb
    obtain ⟨s, -, -, hsh, -⟩ := blockAt_addr (startMem_blocks hb)
    rw [hsh, startMem_reach]; simp
  · intro b blk hb
    obtain ⟨s, -, -, hsh, hex⟩ := blockAt_addr (startMem_blocks hb)
    rw [hsh, hex]
  · intro b blk hb
    obtain ⟨s, hs, had, hsh, -⟩ := blockAt_addr (startMem_blocks hb)
    rw [hsh, had]
    unfold revealAt
    split
    · rename_i h; rw [h]; obtain ⟨a, ha, -⟩ := hA.addr b s hs; simp [ha]
    · rename_i h; simp at h; simp [h]
  · refine ⟨fun b => ((S.statics[b]?).bind FL.symAddr).getD 0, ⟨?_, ?_, fun c hc => by simp [startMem, startMem₀] at hc⟩⟩
    · intro b blk hb
      obtain ⟨s, hs, had, -, -⟩ := blockAt_addr (startMem_blocks hb)
      obtain ⟨a, ha, h1, h2, h3⟩ := hA.addr b s hs
      simp only [hs, Option.bind_some, ha, Option.getD_some,
        blockAt_align (startMem_blocks hb)]
      have hx : ∀ a', blk.addr = some a' → a = a' := by
        intro a' ha'
        rw [had] at ha'; unfold revealAt at ha'
        split at ha' <;> simp_all
      exact ⟨h1, h2, Block.fits_of_le (by simpa [blockAt_align (startMem_blocks hb)] using h1) h2
        (by simpa [blockAt_size (startMem_blocks hb)] using h3) hx, hx⟩
    · intro b b' blk blk' hne hb hb' _ _
      obtain ⟨s, hs, -⟩ := blockAt_addr (startMem_blocks hb)
      obtain ⟨s', hs', -⟩ := blockAt_addr (startMem_blocks hb')
      obtain ⟨a, ha, -⟩ := hA.addr b s hs
      obtain ⟨a', ha', -⟩ := hA.addr b' s' hs'
      simp only [hs, hs', Option.bind_some, ha, ha', Option.getD_some, blockAt_size (startMem_blocks hb),
        blockAt_size (startMem_blocks hb')]
      exact hA.disjoint b b' s s' a a' hne hs hs' ha ha'
  · intro b s blk a hs hb ha
    obtain ⟨s', hs', had, -⟩ := blockAt_addr (startMem_blocks hb)
    rw [hs] at hs'; cases hs'
    rw [had] at ha; unfold revealAt at ha
    split at ha <;> simp_all
  · intro b s blk hs hb ho hobj i hi
    rcases blockAt_cases (startMem_blocks hb) with ⟨s', hs', -, rfl⟩ | ⟨x, hx, -⟩
    rotate_left
    · rw [hs] at hx; cases hx
    rw [hs] at hs'; cases hs'
    have hsz : (blockFor S FL f₀ (decide (ExportReach S (preMem S FL f₀) b)) s).size = symSize S FL s :=
      blockFor_size _ _
    obtain ⟨a, ha, -⟩ := hA.addr b s (Proof.Lower.statics_getElem?_syms hs)
    have ho' : (blockFor S FL f₀ false s).owner = .env := by
      have := congrArg (·.1) (blockFor_key (S := S) (FL := FL) (f₀ := f₀) (s := s) (sh := decide (ExportReach S (preMem S FL f₀) b)) false)
      simp only [key] at this; rw [← this]; exact ho
    have hobj' : (blockFor S FL f₀ false s).isObject = true := by
      unfold Block.isObject at hobj ⊢; rw [blockFor_kind (sh := false) (decide (ExportReach S (preMem S FL f₀) b))]
      exact hobj
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hA.envMapped b s a hs ho' hobj' ha i (hsz ▸ hi))
    refine ⟨a, w, ha, hw, ?_⟩
    rw [blockFor_env ho hobj, ha]; simp [hw]
  · -- An object no declaration sizes: the layout's extent.
    intro b s blk hs hb ho hobj hf
    rcases blockAt_cases (startMem_blocks hb) with ⟨s', hs', -, rfl⟩ | ⟨x, hx, -⟩
    rotate_left
    · rw [hs] at hx; cases hx
    rw [hs] at hs'; cases hs'
    have hsm := List.mem_of_getElem? hs
    obtain ⟨hdefs, hfd, hsize⟩ := blockFor_envObj hB.wf hsm ho hobj
    rw [hsize]
    have hne : S.objDecls s ≠ [] := (decl_of_mem_syms hsm).resolve_right (fun h => h hfd)
    rcases hB.complete s hsm hne with ⟨d, hd, n, hn, -⟩ | ⟨hnone, d, hd, hu, hi⟩
    · rw [List.findSome?_eq_none_iff.1 hf d hd] at hn; cases hn
    · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hi
      exact EnvExt.lookup_mem (envSize_free hX hsm hdefs hnone hd hu he).1

/-! ### The facts of the addresses, from the layout -/

/-- The facts of the link the startup memory needs beyond the layout's
well-formedness: every symbol's block size is among the layout's sizes
of it (`FlatLayout.syms`: the units', or a layout extent), every
symbol's address is aligned for its block, and the objects of the
environment are mapped. -/
structure LinkFacts (S : Linked) (gs : List IR.Cfg.Unit) (FL : Bridge.FlatLayout) (f₀ : Nat → Option (BitVec 8)) :
    Prop where
  statics : S.statics = IR.Cfg.syms gs
  size : ∀ (b : Nat) s, S.statics[b]? = some s → (s, stSize S FL b) ∈ FL.syms gs
  align : ∀ (b : Nat) s, S.statics[b]? = some s → ∀ a, FL.symAddr s = some a → a % stAlign S b = 0
  envMapped : ∀ (b : Nat) s a, S.syms[b]? = some s → (blockFor S FL f₀ false s).owner = .env →
    (blockFor S FL f₀ false s).isObject = true → FL.symAddr s = some a → ∀ i, i < symSize S FL s → (f₀ (a + i)).isSome

theorem addrFacts_of {S : Linked} {gs : List IR.Cfg.Unit} {FL : Bridge.FlatLayout} {f₀ : Nat → Option (BitVec 8)}
    (hwf : FL.WF gs) (h : LinkFacts S gs FL f₀) : AddrFacts S FL f₀ where
  addr b s hs := by
    have hm := List.mem_of_getElem? hs
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hwf.symAddr s _ (h.size b s hs) (h.statics ▸ hm))
    obtain ⟨h1, h2, -⟩ := hwf.sym s _ a (h.size b s hs) ha
    exact ⟨a, ha, h.align b s hs a ha, h1, h2⟩
  disjoint b b' s s' a a' hne hs hs' ha ha' := by
    have hss : s ≠ s' := by
      intro e; subst e
      have hn : S.statics.Nodup := h.statics ▸ Bridge.syms_nodup gs
      obtain ⟨hb, -⟩ := List.getElem?_eq_some_iff.1 hs
      exact hne (hn.eq_of_getElem?_eq hb (hs.trans hs'.symm))
    have := hwf.disjoint s _ s' _ a a' (h.size b s hs) (h.size b' s' hs') hss ha ha'
    unfold Bridge.Meets at this
    omega
  envMapped := h.envMapped

/-! ### The facts of the blocks, from the units -/

theorem mem_objDecls_iff {S : Linked} {s : Sym} {d : Nat × GlobalVar} (h : d ∈ S.objDecls s) :
    ∃ P, S.units[d.1]? = some P ∧ d.2 ∈ P.globals.toList ∧ symOf d.1 d.2.symbol d.2.linkage = s := by
  unfold Linked.objDecls at h
  obtain ⟨⟨u, P⟩, hu, hd⟩ := List.mem_flatMap.1 h
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hd
  obtain ⟨hg, he⟩ := List.mem_filter.1 hg
  refine ⟨P, ?_, hg, of_decide_eq_true he⟩
  unfold Linked.unitsOf at hu
  split at hu
  · split at hu
    · rename_i hP; simp at hu; obtain ⟨rfl, rfl⟩ := hu; exact hP
    · simp at hu
  · obtain ⟨⟨P', u'⟩, hm, he'⟩ := List.mem_map.1 hu
    cases he'; exact List.mk_mem_zipIdx_iff_getElem?.1 hm

theorem blockFacts_of {S : Linked} (hwf : S.WF)
    (hpow : ∀ (u : Nat) P, S.units[u]? = some P → ∀ g ∈ P.globals.toList, Pow2 g.align)
    (hpos : ∀ (u : Nat) P, S.units[u]? = some P → ∀ g ∈ P.globals.toList,
      (g.status != .declaration || (usedSyms P).contains g.symbol) = true →
      ((C.objSize S.target P.composites g.type.ty).any (0 < ·) ||
        (g.status == .declaration && (C.incElemSize S.target P.composites g.type.ty).isSome)) = true) :
    BlockFacts S where
  wf := hwf
  pow2 s _ d hd := by
    obtain ⟨P, hP, hg, -⟩ := mem_objDecls_iff hd
    exact hpow _ P hP _ hg
  complete s hs hne := by
    unfold Linked.syms at hs
    rw [Proof.Progress.mem_dedup] at hs
    obtain ⟨⟨P, u⟩, hPu, hs⟩ := List.mem_flatMap.1 hs
    have hP : S.units[u]? = some P := List.mk_mem_zipIdx_iff_getElem?.1 hPu
    unfold unitSyms at hs
    rcases List.mem_append.1 hs with h | h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
      obtain ⟨hg, hk⟩ := List.mem_filter.1 hg
      -- A kept object's type has a positive size if it has one.
      have hsized : ∀ (u : Nat) P, S.units[u]? = some P → ∀ g ∈ P.globals.toList,
          (g.status != .declaration || (usedSyms P).contains g.symbol) = true →
          (g.status ≠ .declaration ∨ (C.objSize S.target P.composites g.type.ty).isSome) →
          ∃ n, C.objSize S.target P.composites g.type.ty = some n ∧ 0 < n := by
        intro u P hP g hg hk hd
        have := hpos u P hP g hg hk
        cases h' : C.objSize S.target P.composites g.type.ty with
        | none =>
          rcases hd with hd | hd
          · rw [h'] at this
            have hd' : (g.status == .declaration) = false := by
              revert hd; cases g.status <;> decide
            simp [hd'] at this
          · rw [h'] at hd; cases hd
        | some n => rw [h'] at this; exact ⟨n, rfl, by simpa [VerifiedCC.C.incElemSize_eq_none (t := g.type.ty) (by rw [h']; rfl)] using this⟩
      have hused : S.DeclUsed (u, g) := by
        rcases Bool.or_eq_true_iff.1 hk with h | h
        · exact .inl (fun he => by rw [he] at h; exact absurd h (by decide))
        · exact .inr ⟨P, hP, List.contains_iff_mem.1 h⟩
      have hsm : symOf u g.symbol g.linkage ∈ S.syms := by
        unfold Linked.syms; rw [Proof.Progress.mem_dedup]
        exact List.mem_flatMap.2 ⟨(P, u), hPu, by unfold unitSyms; exact List.mem_append_left _ (List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, hk⟩, rfl⟩)⟩
      cases hdefs : S.objDefs (symOf u g.symbol g.linkage) with
      | nil =>
        -- No unit defines it: the used declaration has a size, positive, or
        -- is of an array of unknown length (`TypedAt.globalSize`), beside
        -- which every declared size is positive (`Linked.WF.elemDiv`).
        cases hgs : C.objSize S.target P.composites g.type.ty with
        | some n =>
          obtain ⟨n', hn, hn0⟩ := hsized u P hP g hg hk (.inr (by rw [hgs]; rfl))
          exact .inl ⟨(u, g), mem_objDecls hP hg, n', by rw [Proof.CStep.comps_of_unit hP]; exact hn, hn0⟩
        | none =>
          have hie : (C.incElemSize S.target P.composites g.type.ty).isSome = true := by
            have := hpos u P hP g hg hk
            rw [hgs] at this
            simp only [Option.any_none, Bool.false_or, Bool.and_eq_true] at this
            exact this.2
          obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hie
          have he' : C.incElemSize S.target (S.comps (u, g).1) (u, g).2.type.ty = some e := by
            rw [Proof.CStep.comps_of_unit hP]; exact he
          by_cases hex : ∃ d ∈ S.objDecls (symOf u g.symbol g.linkage), ∃ n,
              C.objSize S.target (S.comps d.1) d.2.type.ty = some n
          · obtain ⟨d', hd', n', hn'⟩ := hex
            exact .inl ⟨d', hd', n', hn',
              (hwf.elemDiv _ hsm (u, g) (mem_objDecls hP hg) hused d' hd' e n' he'
                (VerifiedCC.Proof.CStep.typedSize_of_objSize _ hn')).2.2⟩
          · refine .inr ⟨fun d hd => ?_, (u, g), mem_objDecls hP hg, hused, by rw [he']; rfl⟩
            cases h : C.objSize S.target (S.comps d.1) d.2.type.ty with
            | none => rfl
            | some n => exact absurd ⟨d, hd, n, h⟩ hex
      | cons d _ =>
        -- Its definition has one (`Linked.WF.defTypes`), positive as the unit's.
        have hd : d ∈ S.objDefs (symOf u g.symbol g.linkage) := by rw [hdefs]; exact List.mem_cons_self
        obtain ⟨hdd, hst⟩ := Linked.mem_objDefs hd
        obtain ⟨P', hP', hg', -⟩ := mem_objDecls_iff hdd
        have hk' : (d.2.status != .declaration || (usedSyms P').contains d.2.symbol) = true := by
          have : (d.2.status != .declaration) = true := by
            revert hst; cases d.2.status <;> decide
          simp [this]
        obtain ⟨n, hn, hn0⟩ := hsized d.1 P' hP' d.2 hg' hk' (.inl hst)
        exact .inl ⟨d, hdd, n, by rw [Proof.CStep.comps_of_unit hP']; exact hn, hn0⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
      have hfd := mem_funDecls hP (List.mem_filter.1 hf).1
      have hsm : symOf u f.symbol f.linkage ∈ S.syms := by
        unfold Linked.syms; rw [Proof.Progress.mem_dedup]
        exact List.mem_flatMap.2 ⟨(P, u), hPu, by unfold unitSyms; exact List.mem_append_right _ h⟩
      rcases hwf.oneKind _ hsm with h1 | h1
      · exact absurd h1 hne
      · rw [h1] at hfd; simp at hfd


/-- **The layout's extents, from `Open.declsFit`** (`ExtFacts`). -/
theorem extFacts_of {S : Linked} {tags : List String} {L : Link.Linked} {objs : List X64.Obj} {st : Link.Linked.Stack}
    (hwf : S.WF) (hfit : Open.declsFit L (Open.ifaceOf S tags) = true) :
    ExtFacts S (X64.Emit.layout L objs st (Open.ifaceOf S tags)) where
  ext s hs hdefs hnone d hd hu e he := by
    obtain ⟨n, -, hl, hpos, hdiv, -⟩ := EnvExt.ext_free (objs := objs) (st := st) hwf hfit hs hdefs hnone hd hu he
    exact ⟨n, hl, hpos, hdiv⟩

/-- **The size of an object's block whose used declaration has no size**
(an array of unknown length, issue #1207) is a layout extent of it: the
declared size another declaration gives (`EnvExt.ext_of_sized`), else the
selected symbol's (`ExtFacts`). -/
theorem blockFor_ext {S : Linked} {tags : List String} {L : Link.Linked} {objs : List X64.Obj} {st : Link.Linked.Stack}
    (hB : BlockFacts S) (hX : ExtFacts S (X64.Emit.layout L objs st (Open.ifaceOf S tags))) (hwf : S.WF)
    {s : Sym} (hs : s ∈ S.syms) (hdefs : S.objDefs s = []) {d : Nat × GlobalVar} (hd : d ∈ S.objDecls s)
    (hu : S.DeclUsed d) (hn : C.objSize S.target (S.comps d.1) d.2.type.ty = none)
    (f₀ : Nat → Option (BitVec 8)) (sh : Bool) :
    (s, (blockFor S (X64.Emit.layout L objs st (Open.ifaceOf S tags)) f₀ sh s).size) ∈
      (X64.Emit.layout L objs st (Open.ifaceOf S tags)).ext := by
  have hfd : S.funDecls s = [] := by
    rcases hwf.oneKind s hs with h | h
    · rw [h] at hd; cases hd
    · exact h
  rw [blockFor_env_size hdefs hfd]
  obtain ⟨e, he⟩ : ∃ e, C.incElemSize S.target (S.comps d.1) d.2.type.ty = some e := by
    rcases hwf.objTypes s hs d hd hu with h | h
    · rw [hn] at h; cases h
    · exact Option.isSome_iff_exists.1 h
  rcases hB.complete s hs (List.ne_nil_of_mem hd) with ⟨d', hd', n', hn', -⟩ | ⟨hnone, -⟩
  · exact EnvExt.ext_of_sized hwf hs hdefs hd hu he hd' hn' (fun d hd n hn => envSize_sized hwf _ hs hd' hn' d hd n hn)
  · exact EnvExt.lookup_mem (envSize_free hX hs hdefs hnone hd hu he).1

/-! ### Piece 1 -/

/-- Every global of a unit that lowers has a positive power-of-two
alignment: the intake's `Bounds` (`Bounds.alignPow2`). -/
theorem pow2_of_lowered {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit}
    (hl : (units.map (·.2)).mapM lower = .ok lcs) {u : Nat} {P : Ast.Program}
    (hP : (srcOf .x86_64_linux units).units[u]? = some P) : ∀ g ∈ P.globals.toList, Pow2 g.align := by
  obtain ⟨U, -, hU⟩ := Proof.Iface.lower_get_left hl hP
  have := Proof.Emit.bounds_aligns (Proof.Emit.src_of_lower hU).2.1
  simp only [Frontend.Bounds.alignPow2, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this

theorem typed_of_units {units : List (Opts × Ast.Program)} (h : ∀ u ∈ units, Frontend.Typed u.2 ∧ Proof.Progress.Scoped u.2)
    {u : Nat} {P : Ast.Program} (hP : (srcOf .x86_64_linux units).units[u]? = some P) : Frontend.Typed P := by
  have hm : P ∈ units.map (·.2) := List.mem_of_getElem? hP
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
  exact (h x hx).1

/-- **Piece 1** from the alignment of every symbol's address for its
startup block and the mapping of the environment's objects (both from
`Open.declsFit` and the layout). -/
theorem startMemPiece_of
    (halign : ∀ (prof : Link.Profile) (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀,
      StartPremises prof units lcs objs bases foreign envRet L st s₀ →
      ∀ (b : Nat) s, (srcOf .x86_64_linux units).statics[b]? = some s → ∀ a,
        (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)).symAddr s = some a → a % stAlign (srcOf .x86_64_linux units) b = 0)
    (hmapped : ∀ (prof : Link.Profile) (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀,
      StartPremises prof units lcs objs bases foreign envRet L st s₀ →
      ∀ (b : Nat) s a, (srcOf .x86_64_linux units).syms[b]? = some s →
        (blockFor (srcOf .x86_64_linux units) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) (Proof.Emit.flatOf s₀) false s).owner = .env →
        (blockFor (srcOf .x86_64_linux units) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) (Proof.Emit.flatOf s₀) false s).isObject = true →
        (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)).symAddr s = some a →
        ∀ i, i < symSize (srcOf .x86_64_linux units) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) s →
        (Proof.Emit.flatOf s₀ (a + i)).isSome) :
    StartMemPiece := by
  intro prof units lcs objs bases foreign envRet L st s₀ hP
  obtain ⟨hp, hb, hbs, hal, hf, hl, hwf, hld⟩ := hP
  have hB : BlockFacts (srcOf .x86_64_linux units) := blockFacts_of hwf
    (fun _ _ hP g hg => pow2_of_lowered (by rw [List.mapM_map]; exact hp.1) hP g hg)
    (fun _ _ hP g hg hk => VerifiedCC.Frontend.TypedAt.globalSize (fl := true) (typed_of_units hp.2.2.2.1 hP) g hg hk)
  have he := (emit_of_pipeline hp).1
  have hlen := (emit_of_pipeline hp).2
  have hI := iface_lower units lcs objs hp hwf
  have hWF := layout_wf hp hb hbs hl hld
    (Proof.Emit.layoutGaps_of he hlen hb hbs hf hl hld hI (Proof.Emit.globalAlign_of he hlen hb hbs hal hl hld hI)
      (vols_in hp hb hbs hf hl hwf hld))
  have hlw : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
  have hX := extFacts_of (objs := objs) (st := st) hwf hld.declsFit
  have hLF : LinkFacts (srcOf .x86_64_linux units) (middles (units.map (·.1)) lcs) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) (Proof.Emit.flatOf s₀) := {
    statics := by
      rw [syms_middles, Compile.syms_middle, Compile.Linearise.syms_linearise, Proof.Lower.lower_syms (T := Target.x86_64_linux) hlw]; rfl
    size b s hs := by
      cases hsb : (srcOf .x86_64_linux units).syms[b]? with
      | some s' =>
        rw [Proof.Lower.statics_getElem?_syms hsb] at hs; cases hs
        rw [stSize_sym hsb]
        exact startSize prof units lcs objs bases foreign envRet L st s₀ ⟨hp, hb, hbs, hal, hf, hl, hwf, hld⟩ s
          (List.mem_of_getElem? hsb) _ (initBlock_blockFor hB hX (List.mem_of_getElem? hsb) _ false)
          (fun hdefs d hd hu hn => blockFor_ext hB hX hwf (List.mem_of_getElem? hsb) hdefs hd hu hn _ _)
      | none =>
        rw [Proof.Lower.statics_lit hsb] at hs
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hs
        rw [stSize_lit hsb hx]
        exact Bridge.FlatLayout.mem_syms_of (lit_symsOf hlw rfl (List.mem_of_getElem? hx))
    align := halign prof units lcs objs bases foreign envRet L st s₀ ⟨hp, hb, hbs, hal, hf, hl, hwf, hld⟩
    envMapped b s a hs ho hobj ha i hi :=
      hmapped prof units lcs objs bases foreign envRet L st s₀ ⟨hp, hb, hbs, hal, hf, hl, hwf, hld⟩ b s a hs ho hobj ha i hi }
  exact ⟨_, startMem_spec hB hX (addrFacts_of hWF hLF)⟩

/-! ### The alignments and the mapping, from the link -/

open Proof.Lower (lower_ok srcL)
open Proof.Iface (lower_get_left mem_of_global global_ok cfg_symOfRef_refOf objDecls_inv objDefs_mem kept_of_def)

/-- An object no unit defines is of external linkage (`Linked.WF.localDef`). -/
theorem env_external {S : Linked} (hwf : S.WF) {s : Sym} (hs : s ∈ S.syms) (hdefs : S.objDefs s = [])
    {d : Nat × GlobalVar} (hd : d ∈ S.objDecls s) : d.2.linkage = .external ∧ s = ⟨none, d.2.symbol⟩ := by
  obtain ⟨P, hP, hg, he⟩ := mem_objDecls_iff hd
  by_cases hl : d.2.linkage = .external
  · refine ⟨hl, ?_⟩; rw [← he]; unfold symOf; simp [hl]
  · exfalso
    have hu : s.unit.isSome := by rw [← he]; unfold symOf; simp [hl]
    have h1 := hwf.localDef s hs hu
    rw [hdefs] at h1
    rcases hwf.oneKind s hs with h | h
    · rw [h] at hd; cases hd
    · have : S.funDefs s = [] := by unfold Linked.funDefs; rw [h]; rfl
      rw [this] at h1; simp at h1

/-- **The environment's objects, from `Open.declsFit`**: an object no unit
defines lies at an address aligned for every declaration of it
(`objsOf` and `objAlignsOf`), inside a foreign piece of data of the
link for the size of each complete declaration. -/
theorem declsFit_env {units : List (Opts × Ast.Program)} {L : Link.Linked}
    (hfit : Open.declsFit L (ifaceOf .x86_64_linux units) = true) (hwf : (srcOf .x86_64_linux units).WF) {s : Sym} (hs : s ∈ (srcOf .x86_64_linux units).syms)
    (hdefs : (srcOf .x86_64_linux units).objDefs s = []) {d : Nat × GlobalVar} (hd : d ∈ (srcOf .x86_64_linux units).objDecls s)
    (objs : List X64.Obj) (st : Link.Linked.Stack) (a : Nat) (ha : (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)).symAddr s = some a) :
    a % d.2.align = 0 ∧ ∀ n, C.objSize Target.x86_64_linux ((srcOf .x86_64_linux units).comps d.1) d.2.type.ty = some n →
      ∃ p ∈ L.pieces, p.kind ≠ .text ∧ p.base ≤ a ∧ a + n ≤ p.hi := by
  obtain ⟨hext, rfl⟩ := env_external hwf hs hdefs hd
  have ha' : Open.addrNat L d.2.symbol = some a := ha
  obtain ⟨P, hP, hg, -⟩ := mem_objDecls_iff hd
  rw [Proof.CStep.comps_of_unit hP]
  have hcond : (d.2.linkage == .external && ((srcOf .x86_64_linux units).objDefs ⟨none, d.2.symbol⟩).isEmpty &&
      (srcOf .x86_64_linux units).syms.contains ⟨none, d.2.symbol⟩) = true := by
    have he : (d.2.linkage == .external) = true := by rw [hext]; rfl
    simp [he, hdefs, hs]
  simp only [Open.declsFit, Bool.and_eq_true, List.all_eq_true] at hfit
  obtain ⟨⟨⟨⟨⟨hA, -⟩, -⟩, -⟩, hD⟩, -⟩ := hfit
  cases hn : C.objSize Target.x86_64_linux P.composites d.2.type.ty with
  | some n =>
    have hm : (d.2.symbol, n, d.2.align) ∈ (ifaceOf .x86_64_linux units).objs := by
      show _ ∈ Open.objsOf (srcOf .x86_64_linux units)
      unfold Open.objsOf
      exact List.mem_flatMap.2 ⟨P, List.mem_of_getElem? hP, List.mem_filterMap.2 ⟨d.2, hg,
        by rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]; simp [srcOf, hn]⟩⟩
    have h := hA _ hm
    simp only [ha', Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨-, ⟨hmod, ⟨p, hp, ⟨⟨⟨-, hk⟩, hb⟩, hh⟩⟩⟩, -⟩ := h
    refine ⟨hmod, fun n' hn' => ?_⟩
    cases hn'
    exact ⟨p, hp, hk, hb, hh⟩
  | none =>
    have hm : (d.2.symbol, d.2.align) ∈ (ifaceOf .x86_64_linux units).objAligns := by
      show _ ∈ Open.objAlignsOf (srcOf .x86_64_linux units)
      unfold Open.objAlignsOf
      refine List.mem_flatMap.2 ⟨P, List.mem_of_getElem? hP, List.mem_filterMap.2 ⟨d.2, hg, ?_⟩⟩
      have hc : (d.2.linkage == .external && ((srcOf .x86_64_linux units).objDefs ⟨none, d.2.symbol⟩).isEmpty &&
          (srcOf .x86_64_linux units).syms.contains ⟨none, d.2.symbol⟩ &&
          (C.objSize (srcOf .x86_64_linux units).target P.composites d.2.type.ty).isNone) = true := by
        rw [hcond]; simp [srcOf, hn]
      rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
    have h := hD _ hm
    simp only [ha', decide_eq_true_eq] at h
    exact ⟨h.2, fun n' hn' => by cases hn'⟩

/-- **The alignment of a startup block's address**: a function's is 1; a
unit's object is aligned by the layout (`FlatLayout.WF.globalAlign`) to
its lowered global's alignment, its definition's; an environment's
object is aligned to its declarations' (`declsFit_env`). -/
theorem startAlign_of {ps : List Ast.Program} [Proof.Lower.Profiles ps] {lcs : List Lc.Unit} {os : List Opts} (hl : ps.mapM lower = .ok lcs)
    {FL : Bridge.FlatLayout} (hFL : FL.WF (middles os lcs))
    (henv : ∀ s ∈ (srcL ps).syms, (srcL ps).objDefs s = [] → ∀ d ∈ (srcL ps).objDecls s, ∀ a,
      FL.symAddr s = some a → a % d.2.align = 0) :
    ∀ s ∈ (srcL ps).syms, ∀ blk, C.InitBlock (srcL ps) s blk → ∀ a, FL.symAddr s = some a → a % blk.align = 0 := by
  intro s hs blk hib a ha
  cases hib with
  | fnUnit _ _ _ _ hal => rw [hal]; exact Nat.mod_one a
  | fnEnv _ _ _ _ _ hal => rw [hal]; exact Nat.mod_one a
  | objUnit hd _ _ _ hal _ _ _ =>
    rw [hal]
    obtain ⟨hdecl, hst⟩ := objDefs_mem (hd ▸ List.mem_singleton_self _)
    obtain ⟨P, hP, hg, rfl⟩ := objDecls_inv hdecl
    obtain ⟨U, hU, hlow⟩ := lower_get_left hl hP
    obtain ⟨y, hy, hgy⟩ := mem_of_global (lower_ok hlow).2.2 hg (kept_of_def hst)
    obtain ⟨hname, -, hya, -⟩ := global_ok hgy
    rw [← hya]
    exact (hFL.globalAlign _ _ y (gs_get hU) ((middleAt_globals _ U).symm ▸ hy) a (by rw [hname, cfg_symOfRef_refOf]; exact ha)).2
  | objEnv hmem hdefs _ _ hal _ _ _ _ =>
    rw [hal]; exact henv s hs hdefs _ hmem a ha

/-- The facts of the premises the startup memory uses: the lowering, the
blocks' facts, and the layout's well-formedness. -/
theorem premises_facts {units : List (Opts × Ast.Program)} {lcs objs bases foreign envRet L st s₀}
    (hP : StartPremises prof units lcs objs bases foreign envRet L st s₀) :
    (units.map (·.2)).mapM lower = .ok lcs ∧ BlockFacts (srcOf .x86_64_linux units) ∧
      ExtFacts (srcOf .x86_64_linux units) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) ∧
      (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)).WF (middles (units.map (·.1)) lcs) := by
  obtain ⟨hp, hb, hbs, hal, hf, hl, hwf, hld⟩ := hP
  have hB : BlockFacts (srcOf .x86_64_linux units) := blockFacts_of hwf
    (fun _ _ hP g hg => pow2_of_lowered (by rw [List.mapM_map]; exact hp.1) hP g hg)
    (fun _ _ hP g hg hk => VerifiedCC.Frontend.TypedAt.globalSize (fl := true) (typed_of_units hp.2.2.2.1 hP) g hg hk)
  have he := (emit_of_pipeline hp).1
  have hlen := (emit_of_pipeline hp).2
  have hI := iface_lower units lcs objs hp hwf
  have hWF := layout_wf hp hb hbs hl hld
    (Proof.Emit.layoutGaps_of he hlen hb hbs hf hl hld hI (Proof.Emit.globalAlign_of he hlen hb hbs hal hl hld hI)
      (vols_in hp hb hbs hf hl hwf hld))
  exact ⟨by rw [List.mapM_map]; exact hp.1, hB, extFacts_of hwf hld.declsFit, hWF⟩

/-- **`halign`**: under the premises, every static object's address is
aligned for its startup block (a literal's, by the layout, to its lowered
global's alignment, `Lower.strGlobal`). -/
theorem startAlign : ∀ (prof : Link.Profile) (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀,
    StartPremises prof units lcs objs bases foreign envRet L st s₀ →
    ∀ (b : Nat) s, (srcOf .x86_64_linux units).statics[b]? = some s → ∀ a,
      (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)).symAddr s = some a → a % stAlign (srcOf .x86_64_linux units) b = 0 := by
  intro prof units lcs objs bases foreign envRet L st s₀ hP b s hs a ha
  obtain ⟨hl, hB, hX, hWF⟩ := premises_facts hP
  have hwf := hP.2.2.2.2.2.2.1
  have hld := hP.2.2.2.2.2.2.2
  cases hsb : (srcOf .x86_64_linux units).syms[b]? with
  | some s' =>
    rw [Proof.Lower.statics_getElem?_syms hsb] at hs; cases hs
    rw [stAlign_sym hsb]
    have hsm := List.mem_of_getElem? hsb
    have hib := initBlock_blockFor hB hX hsm (Proof.Emit.flatOf s₀) false
    rw [show symAlign (srcOf .x86_64_linux units) s = (blockFor (srcOf .x86_64_linux units) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) (Proof.Emit.flatOf s₀) false s).align
      from blockFor_align _ _ _]
    exact startAlign_of hl hWF (fun s hs hdefs d hd a ha => (declsFit_env hld.declsFit hwf hs hdefs hd objs st a ha).1)
      s hsm _ hib a ha
  | none =>
    rw [Proof.Lower.statics_lit hsb] at hs
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hs
    rw [stAlign_lit hsb hx]
    obtain ⟨P, hP, hd⟩ := Proof.Lower.strs_mem (List.mem_of_getElem? hx)
    obtain ⟨U, hU, -, hy⟩ := lit_global hl hP hd
    exact (hWF.globalAlign _ _ (Lower.strGlobal Target.x86_64_linux x.2) (gs_get hU) ((middleAt_globals _ U).symm ▸ hy) a ha).2

/-- **`hmapped`**: under the premises, an object of the environment is
mapped in the loaded memory (`declsFit_env`, `Link.InitMem.mapped`). -/
theorem startMapped : ∀ (prof : Link.Profile) (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀,
    StartPremises prof units lcs objs bases foreign envRet L st s₀ →
    ∀ (b : Nat) s a, (srcOf .x86_64_linux units).syms[b]? = some s →
      (blockFor (srcOf .x86_64_linux units) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) (Proof.Emit.flatOf s₀) false s).owner = .env →
      (blockFor (srcOf .x86_64_linux units) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) (Proof.Emit.flatOf s₀) false s).isObject = true →
      (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)).symAddr s = some a →
        ∀ i, i < symSize (srcOf .x86_64_linux units) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) s →
      (Proof.Emit.flatOf s₀ (a + i)).isSome := by
  intro prof units lcs objs bases foreign envRet L st s₀ hP b s a hs ho hobj ha i hi
  obtain ⟨-, hB, hX, -⟩ := premises_facts hP
  have hwf := hP.2.2.2.2.2.2.1
  have hld := hP.2.2.2.2.2.2.2
  have hsm := List.mem_of_getElem? hs
  obtain ⟨hdefs, hfd, hsize⟩ := blockFor_envObj hwf hsm ho hobj
  have hi' : i < envSize (srcOf .x86_64_linux units) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) s := by
    rw [← hsize]; unfold symSize at hi; rw [blockFor_size (f₀' := fun _ => none) (sh' := false)]; exact hi
  have hne : (srcOf .x86_64_linux units).objDecls s ≠ [] := (decl_of_mem_syms hsm).resolve_right (fun h => h hfd)
  rcases hB.complete s hsm hne with ⟨d, hd, n, hn, -⟩ | ⟨hnone, d, hd, hu, hie⟩
  · -- A declaration gives the size: inside a foreign piece (`Open.declsFit` (a)).
    rw [envSize_sized hwf _ hsm hd hn d hd n hn] at hi'
    obtain ⟨p, hp, hk, hb, hh⟩ := (declsFit_env hld.declsFit hwf hsm hdefs hd objs st a ha).2 n hn
    exact hld.link.init.mapped p hp hk (a + i) (by omega) (by omega)
  · -- None does: the selected symbol's extent, inside a foreign piece (`Open.declsFit` (f)).
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hie
    obtain ⟨n, a', hl, -, -, ha', p, hp, -, hk, hb, hh⟩ :=
      EnvExt.ext_free (objs := objs) (st := st) hwf hld.declsFit hsm hdefs hnone hd hu he
    obtain ⟨-, rfl⟩ := EnvExt.env_external hwf hsm hdefs hd
    have haa : a = a' := by
      have : Open.addrNat L d.2.symbol = some a := ha
      rw [ha'] at this; exact (Option.some.inj this).symm
    subst haa
    have hsz := (envSize_free hX hsm hdefs hnone hd hu he).1
    have hne' := Option.some.inj (hl.symm.trans hsz)
    rw [← hne'] at hi'
    exact hld.link.init.mapped p hp hk (a + i) (by omega) (by omega)

/-- **Piece 1**, `StartMemPiece`. -/
theorem startMemPiece : StartMemPiece := startMemPiece_of startAlign startMapped

end VerifiedCC.Main.StartBuild
