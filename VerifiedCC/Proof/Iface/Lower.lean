/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SliceFacts
import VerifiedCC.Proof.Progress.Unit
import VerifiedCC.Compile.Pipeline
import VerifiedCC.Proof.Destruct.Prepare
import VerifiedCC.Proof.Select.Syms
import VerifiedCCSpec.Target.X64.Open

/-!
# What the passes keep of the units' interface

The facts `IfaceMx` (`Proof/Iface/Mx.lean`) needs of the lowering, the
linearisation and the selection:

* **the lowering** (`Lower.unit`): every global of a lowered unit is the
  lowering of an object the unit defines or declares and uses
  (`unit_globals`, `global_ok`: its name, size and alignment, and an
  initialiser exactly for a definition); every function the lowering of
  a definition (`funcsOf_mem_left`, `funcsOf_mem_right`), with its name,
  its parameters' types and `sigOf?` of its type (`func_inv`); every
  declaration a used declaration, with `sigOf?` of its type
  (`unit_decls`);
* **linearisation, selection and register allocation** keep the
  globals, the declarations and the functions' names, signatures and
  parameters' widths (`select_linearise`, `unit_select_linearise`:
  definitional);
* **the types of the slice**: `styOf?` and `C.abiWidth` agree
  (`abiWidth_of_styOf`), so the signature `abiSig` the interface gives a
  function is `abiOfSig` of the one the lowering gives it (`abiSig_of_sigOf`).

Owner: lane A.
-/

namespace VerifiedCC.Proof.Iface

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower VerifiedCC.Backend.X64
open VerifiedCC.Proof.Lower (Pw forall₂_of_mapM pw_getElem? FuncsOf lower_ok unit_decls unit_funcs srcL Profiles bind_ok
  liftOpt_ok func_inv)

/-! ### Lists -/

theorem pw_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {r : List β}, Pw R l r → ∀ a ∈ l, ∃ b ∈ r, R a b
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons hab hs, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := pw_mem_left hs a h
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem pw_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {r : List β}, Pw R l r → ∀ b ∈ r, ∃ a ∈ l, R a b
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons hab hs, b, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := pw_mem_right hs b h
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- `l.mapM f = some r` from `f` pointwise. -/
theorem mapM_some_of_get {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.length = r.length →
      (∀ (i : Nat) a b, l[i]? = some a → r[i]? = some b → f a = some b) → l.mapM f = some r
  | [], [], _, _ => rfl
  | a :: l, b :: r, hl, h => by
    have h0 := h 0 a b rfl rfl
    have ih := mapM_some_of_get (l := l) (r := r) (by simpa using hl) fun i a b ha hb => h (i + 1) a b ha hb
    simp [List.mapM_cons, h0, ih]
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-- The units, pointwise. -/
theorem lower_get {ps : List Ast.Program} {lcs : List Lc.Unit} (h : ps.mapM lower = .ok lcs) {u : Nat} :
    (ps[u]? = none ∧ lcs[u]? = none) ∨ ∃ P U, ps[u]? = some P ∧ lcs[u]? = some U ∧ lower P = .ok U :=
  pw_getElem? (forall₂_of_mapM h) u

theorem lower_get_left {ps : List Ast.Program} {lcs : List Lc.Unit} (h : ps.mapM lower = .ok lcs) {u : Nat}
    {P : Ast.Program} (hP : ps[u]? = some P) : ∃ U, lcs[u]? = some U ∧ lower P = .ok U := by
  rcases lower_get h (u := u) with ⟨h1, -⟩ | ⟨P', U, h1, h2, h3⟩
  · rw [h1] at hP; cases hP
  · rw [h1] at hP; cases hP; exact ⟨U, h2, h3⟩

theorem lower_get_right {ps : List Ast.Program} {lcs : List Lc.Unit} (h : ps.mapM lower = .ok lcs) {u : Nat}
    {U : Lc.Unit} (hU : lcs[u]? = some U) : ∃ P, ps[u]? = some P ∧ lower P = .ok U := by
  rcases lower_get h (u := u) with ⟨-, h2⟩ | ⟨P, U', h1, h2, h3⟩
  · rw [h2] at hU; cases hU
  · rw [h2] at hU; cases hU; exact ⟨P, h1, h3⟩

/-! ### The lowering's globals -/

/-- The objects a unit lowers (`Lower.unit`): those it defines, or
declares and uses. -/
def kept (P : Ast.Program) (g : GlobalVar) : Bool := g.status != .declaration || (C.usedSyms P).contains g.symbol

theorem unit_globals {T : Target} {P : Ast.Program} {U : Lc.Unit} (h : Lower.unit T P = .ok U) :
    Pw (fun g y => Lower.global T P.composites g = .ok y) (P.globals.toList.filter (kept P)) U.globals := by
  unfold Lower.unit at h
  obtain ⟨gs, hgs, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  exact forall₂_of_mapM hgs

theorem global_ok {T : Target} {cs : Array Composite} {g : GlobalVar} {y : Lc.Global}
    (h : Lower.global T cs g = .ok y) :
    y.name = refOf g.symbol g.linkage ∧ C.objSize T cs g.type.ty = some y.size ∧ y.align = g.align ∧
      (y.init.isSome = true ↔ g.status ≠ .declaration) := by
  unfold Lower.global at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨sz, hsz, h⟩ := bind_ok h
  cases h
  refine ⟨rfl, liftOpt_ok hsz, rfl, ?_⟩
  cases g.status <;> simp <;> decide

/-- A lowered object has no volatile part (milestone 4: `Lower.global`
refuses one until volatile part (c)). -/
theorem global_noVol {T : Target} {cs : Array Composite} {g : GlobalVar} {y : Lc.Global}
    (h : Lower.global T cs g = .ok y) : C.hasVolatile g.type = false := by
  unfold Lower.global at h
  obtain ⟨_, hv, -⟩ := bind_ok h
  have := liftOpt_ok hv
  cases hc : C.hasVolatile g.type
  · rfl
  · rw [hc] at this; cases this

/-- A global of a lowered unit is the lowering of a kept object. -/
theorem global_of_mem {T : Target} {P : Ast.Program} {U : Lc.Unit} (h : Lower.unit T P = .ok U) {y : Lc.Global}
    (hy : y ∈ U.globals) : ∃ g ∈ P.globals.toList, kept P g = true ∧ Lower.global T P.composites g = .ok y := by
  obtain ⟨g, hg, hgy⟩ := pw_mem_right (unit_globals h) y hy
  obtain ⟨hg, hk⟩ := List.mem_filter.1 hg
  exact ⟨g, hg, hk, hgy⟩

/-- A kept object of a unit is lowered to one of its globals. -/
theorem mem_of_global {T : Target} {P : Ast.Program} {U : Lc.Unit} (h : Lower.unit T P = .ok U) {g : GlobalVar}
    (hg : g ∈ P.globals.toList) (hk : kept P g = true) : ∃ y ∈ U.globals, Lower.global T P.composites g = .ok y :=
  pw_mem_left (unit_globals h) g (List.mem_filter.2 ⟨hg, hk⟩)

/-! ### The lowering's functions -/

theorem funcsOf_mem_left {T : Target} {P : Ast.Program} :
    ∀ {l : List FunctionDecl} {fs : List Lc.Func}, FuncsOf T P l fs → ∀ f ∈ l, ∀ b, f.body = some b →
      ∃ fn ∈ fs, Lower.func T P f b = .ok fn
  | _, _, .nil, _, h, _, _ => nomatch h
  | _, _, .body hb hf hr, f, h, b, hfb => by
    rcases List.mem_cons.1 h with rfl | h
    · rw [hb] at hfb; cases hfb; exact ⟨_, List.mem_cons_self, hf⟩
    · obtain ⟨fn, hfn, h⟩ := funcsOf_mem_left hr f h b hfb
      exact ⟨fn, List.mem_cons_of_mem _ hfn, h⟩
  | _, _, .decl hb hr, f, h, b, hfb => by
    rcases List.mem_cons.1 h with rfl | h
    · rw [hb] at hfb; cases hfb
    · exact funcsOf_mem_left hr f h b hfb

theorem funcsOf_mem_right {T : Target} {P : Ast.Program} :
    ∀ {l : List FunctionDecl} {fs : List Lc.Func}, FuncsOf T P l fs → ∀ fn ∈ fs,
      ∃ f ∈ l, ∃ b, f.body = some b ∧ Lower.func T P f b = .ok fn
  | _, _, .nil, _, h => nomatch h
  | _, _, .body hb hf hr, fn, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, _, hb, hf⟩
    · obtain ⟨f, hf', b, hb', h⟩ := funcsOf_mem_right hr fn h
      exact ⟨f, List.mem_cons_of_mem _ hf', b, hb', h⟩
  | _, _, .decl _ hr, fn, h => by
    obtain ⟨f, hf', b, hb', h⟩ := funcsOf_mem_right hr fn h
    exact ⟨f, List.mem_cons_of_mem _ hf', b, hb', h⟩

/-- A declaration of a lowered unit is a used declaration of the source,
with `sigOf?` of its type. -/
theorem decl_of_mem {T : Target} {P : Ast.Program} {U : Lc.Unit} (h : Lower.unit T P = .ok U) {d : Lc.FuncDecl}
    (hd : d ∈ U.decls) : ∃ f ∈ P.functions.toList, f.body = none ∧ (C.usedSyms P).contains f.symbol = true ∧
      sigOf? T f.type = some d.sig ∧ d.name = refOf f.symbol f.linkage := by
  rw [unit_decls h] at hd
  simp only [List.mem_filterMap] at hd
  obtain ⟨f, hf, hfd⟩ := hd
  by_cases hc : (f.body.isNone && (C.usedSyms P).contains f.symbol) = true
  · simp only [hc, ite_true] at hfd
    obtain ⟨sig, hsig, rfl⟩ := Option.map_eq_some_iff.1 hfd
    simp only [Bool.and_eq_true] at hc
    exact ⟨f, hf, Option.isNone_iff_eq_none.1 hc.1, hc.2, hsig, rfl⟩
  · simp only [hc, Bool.false_eq_true, ite_false] at hfd
    cases hfd

/-! ### Linearisation and selection -/

/-- The selected linearisation of a unit, for any optional rules `opt`:
its globals and declarations, and the selection of the linearisation of
each of its functions. -/
theorem select_linearise {opt : List Rules.Rule} (U : Lc.Unit) :
    (selectWith opt (middle U)).globals = U.globals ∧ (selectWith opt (middle U)).decls = U.decls ∧
      (selectWith opt (middle U)).funcs = U.funcs.map fun f => Select.selFunc opt (middleFunc f) := by
  refine ⟨rfl, rfl, ?_⟩
  simp [selectWith, middle_eq, List.map_map, Function.comp_def]

theorem selFunc_lin {opt : List Rules.Rule} (f : Lc.Func) :
    (Select.selFunc opt (middleFunc f)).name = f.name ∧ (Select.selFunc opt (middleFunc f)).sig = f.sig ∧
      (Select.selFunc opt (middleFunc f)).params = f.params.zipIdx.map fun p => (Mx.width p.1.2, Select.paramReg p.2) :=
  ⟨rfl, rfl, rfl⟩

/-- The allocated selection of a unit's linearisation, for any optional
rules `opt`: its globals and declarations, and the allocation of the
selection of the linearisation of each of its functions (`prepare`:
allocation renames registers and destruction turns block parameters into
moves, neither touches names or signatures). -/
theorem unit_select_linearise {opt : List Rules.Rule} (U : Lc.Unit) :
    (prepare (selectWith opt (middle U))).globals = U.globals ∧
      (prepare (selectWith opt (middle U))).decls = U.decls ∧
      (prepare (selectWith opt (middle U))).funcs =
        U.funcs.map fun f => prepareFunc (Select.selFunc opt (middleFunc f)) := by
  refine ⟨rfl, rfl, ?_⟩
  simp [prepare, selectWith, middle_eq, List.map_map, Function.comp_def]

theorem funcA_lin {opt : List Rules.Rule} (f : Lc.Func) :
    (prepareFunc (Select.selFunc opt (middleFunc f))).name = f.name ∧
      (prepareFunc (Select.selFunc opt (middleFunc f))).sig = f.sig ∧
      (prepareFunc (Select.selFunc opt (middleFunc f))).params.map (·.1) =
        f.params.zipIdx.map fun p => Mx.width p.1.2 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [Destruct.prepareFunc_params_fst, (selFunc_lin (opt := opt) f).2.2, List.map_map]; rfl

/-- Unit `u` of the allocated selected linearisations, unit `u` selected
with optional rules `O u`. -/
theorem ms_get {O : Nat → List Rules.Rule} {lcs : List Lc.Unit} {u : Nat} {un : Mx.Unit}
    (h : ((Select.selUnits O (lcs.map middle)).map prepare)[u]? = some un) :
    ∃ U, lcs[u]? = some U ∧ un = prepare (selectWith (O u) (middle U)) := by
  simp only [Select.selUnits, List.getElem?_map, List.getElem?_mapIdx, Option.map_eq_some_iff] at h
  obtain ⟨m, ⟨g, ⟨U, hU, rfl⟩, rfl⟩, rfl⟩ := h
  exact ⟨U, hU, rfl⟩

theorem ms_get_of {O : Nat → List Rules.Rule} {lcs : List Lc.Unit} {u : Nat} {U : Lc.Unit} (h : lcs[u]? = some U) :
    ((Select.selUnits O (lcs.map middle)).map prepare)[u]? = some (prepare (selectWith (O u) (middle U))) := by
  simp [Select.selUnits, List.getElem?_map, h]

/-! ### Types of the slice -/

theorem abiWidth_of_styOf {t : CType} {s : Sty} (h : styOf? Target.x86_64_linux t = some s) :
    C.abiWidth Target.x86_64_linux t = some (Mx.width s).n := by
  cases t with
  | int k =>
    have key : styOf? Target.x86_64_linux (.int k) = none ∨
        (styOf? Target.x86_64_linux (.int k)).map (fun s => (Mx.width s).n) = C.abiWidth Target.x86_64_linux (.int k) := by
      cases k <;> first | decide | exact .inl rfl
    rcases key with h' | h'
    · rw [h'] at h; cases h
    · rw [h] at h'; exact h'.symm
  | pointer q => simp only [styOf?, Option.some.injEq] at h; subst h; rfl
  | _ => simp [styOf?] at h

/-- A type of the lowering has an INTEGER slot of its width. -/
theorem abiSlot_of_styOf {t : CType} {s : Sty} (h : styOf? Target.x86_64_linux t = some s) :
    VerifiedCC.Target.Open.abiSlot Target.x86_64_linux t = some (.int (Mx.width s).n) := by
  have hw := abiWidth_of_styOf h
  cases t with
  | float k => simp [styOf?] at h
  | _ => simp [VerifiedCC.Target.Open.abiSlot, hw]

/-- The slots of a list of types of the lowering. -/
theorem mapM_abiSlot {l : List CType} {ss : List Sty} :
    l.mapM (styOf? Target.x86_64_linux) = some ss →
      l.mapM (VerifiedCC.Target.Open.abiSlot Target.x86_64_linux) = some (ss.map fun t => .int (Mx.width t).n) := by
  induction l generalizing ss with
  | nil => intro h; simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | cons t l ih =>
    intro h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨s, hs, ss', hss, rfl⟩ := h
    simp [List.mapM_cons, abiSlot_of_styOf hs, ih hss]

/-- The widths of a list of types of the lowering. -/
theorem mapM_abiWidth {l : List CType} {ss : List Sty} :
    l.mapM (styOf? Target.x86_64_linux) = some ss →
      l.mapM (C.abiWidth Target.x86_64_linux) = some (ss.map fun t => (Mx.width t).n) := by
  induction l generalizing ss with
  | nil => intro h; simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | cons t l ih =>
    intro h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨s, hs, ss', hss, rfl⟩ := h
    simp [List.mapM_cons, abiWidth_of_styOf hs, ih hss]

/-- `sigOf?`, unfolded. -/
theorem sigOf?_inv {f : FunType} {s : Sig} (h : sigOf? Target.x86_64_linux f = some s) :
    (f.params.map (·.ty)).mapM (styOf? Target.x86_64_linux) = some s.params ∧
      ((f.ret.ty = .void ∧ s.ret = none) ∨ (f.ret.ty ≠ .void ∧ ∃ t, styOf? Target.x86_64_linux f.ret.ty = some t ∧
        s.ret = some t)) := by
  unfold sigOf? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ps, hps, h⟩ := h
  have hps' : (f.params.map (·.ty)).mapM (styOf? Target.x86_64_linux) = some ps := by
    rw [List.mapM_map]; exact hps
  split at h
  · rename_i hv
    simp only [pure, Option.some.injEq] at h; subst h
    exact ⟨hps', .inl ⟨hv, rfl⟩⟩
  · rename_i hv
    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact ⟨hps', .inr ⟨hv, t, ht, rfl⟩⟩

/-- `abiSig` from the argument slots and the result of `sigOf?`. -/
theorem abiSig_of {ps : List CType} {r : CType} {A : List VerifiedCC.Target.Open.AbiSlot} {s : Sig}
    (hA : ps.mapM (VerifiedCC.Target.Open.abiSlot Target.x86_64_linux) = some A)
    (hr : (r = .void ∧ s.ret = none) ∨ (r ≠ .void ∧ ∃ t, styOf? Target.x86_64_linux r = some t ∧ s.ret = some t)) :
    VerifiedCC.Target.Open.abiSig Target.x86_64_linux ps r = some ⟨A, s.ret.map fun t => .int (Mx.width t).n⟩ := by
  unfold VerifiedCC.Target.Open.abiSig
  rw [hA]
  rcases hr with ⟨rfl, hs⟩ | ⟨hv, t, ht, hs⟩
  · simp [hs]
  · have e : (match r with
        | .void => (pure none : Option (Option VerifiedCC.Target.Open.AbiSlot))
        | t => (VerifiedCC.Target.Open.abiSlot Target.x86_64_linux t).map some) =
        (VerifiedCC.Target.Open.abiSlot Target.x86_64_linux r).map some := by
      cases r <;> first | exact absurd rfl hv | rfl
    simp [e, abiSlot_of_styOf ht, hs]

/-- **The interface's signature of a declaration is its lowering's.** -/
theorem abiSig_of_sigOf {f : FunType} {s : Sig} (h : sigOf? Target.x86_64_linux f = some s) :
    VerifiedCC.Target.Open.abiSig Target.x86_64_linux (f.params.map (·.ty)) f.ret.ty =
      some ⟨s.params.map fun t => .int (Mx.width t).n, s.ret.map fun t => .int (Mx.width t).n⟩ :=
  abiSig_of (mapM_abiSlot (sigOf?_inv h).1) (sigOf?_inv h).2

/-- The lowering's type of a slice type. -/
def stySl : Frontend.Slice.Ty → Sty
  | .int k => Proof.Lower.sty (.int k)
  | .ptr _ => .ptr
  | .comp _ => .ptr
  | .void => .ptr

theorem styOf?_slice {q : QualType} {τ : Frontend.Slice.Ty} (h : Frontend.Slice.QualType.slice? q = some τ) :
    styOf? Target.x86_64_linux q.ty = some (stySl τ) := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Proof.Progress.slice_ty h
  rcases Proof.Progress.ctype_slice ht with ⟨_, hk, rfl, rfl⟩ | ⟨q', τ', rfl, rfl⟩
  · exact Proof.Lower.styOf?_int hk
  · rfl

end VerifiedCC.Proof.Iface
