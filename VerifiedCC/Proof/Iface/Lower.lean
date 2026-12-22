/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SliceFacts
import VerifiedCC.Proof.Progress.Unit
import VerifiedCC.Compile.Pipeline
import VerifiedCC.Proof.Opt.Post
import VerifiedCC.Proof.Destruct.Prepare
import VerifiedCC.Proof.Select.Syms
import VerifiedCCSpec.Target.X64.Open

/-!
# What the passes keep of the units' interface

The facts `IfaceMx` (`Proof/Iface/Mx.lean`) needs of the lowering, the
middle end with the passes (`middleAt`, through the headers it keeps:
`unit_select_middleAt`, `selFunc_post`, `funcA_post`) and the selection:

* **the lowering** (`Lower.unit`, with no retained declarations, as the
  compiler calls it): every global of a lowered unit is the lowering of
  an object the unit defines or declares and uses, or of a string literal
  (`unit_globals`, `global_ok`: its name, size and alignment, and an
  initialiser exactly for a definition); every function the lowering of
  a definition (`funcsOf_mem_left`, `funcsOf_mem_right`), with its name,
  its parameters' types and `sigOf?` of its type (`func_inv`); every
  declaration a used declaration, with `sigOf?` of its type
  (`unit_decls`);
* **the middle end, the passes, selection and register allocation** keep
  the globals, the declarations and the functions' names, signatures and
  parameters' widths (`select_middleAt`, `unit_select_middleAt`,
  `selFunc_post`, `funcA_post`: through the headers the passes keep);
* **the types of the slice**: `styOf?` and `C.abiWidth` agree
  (`abiWidth_of_styOf`, `mapM_abiWidth`).

Owner: lane A.
-/

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Proof.Iface

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower VerifiedCC.Backend.X64
open VerifiedCC.Proof.Lower (Pw forall₂_of_mapM pw_getElem? FuncsOf FuncsOfAt lower_ok unit_decls unit_funcs srcL Profiles bind_ok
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

/-- The objects a unit lowers (`Lower.unit`, with no retained
declarations): those it defines, or declares and uses. -/
def kept (P : Ast.Program) (g : GlobalVar) : Bool := g.status != .declaration || (C.usedSyms P).contains g.symbol

theorem unit_globals {T : Target} {P : Ast.Program} {fl : Bool} {U : Lc.Unit} (h : Lower.unit T P fl = .ok U) :
    ∃ gs, Pw (fun g y => Lower.global T P.composites g = .ok y) (P.globals.toList.filter (kept P)) gs ∧
      U.globals = gs ++ P.strings.toList.map (Lower.strGlobal T) := by
  unfold Lower.unit at h
  simp only [List.contains_nil, Bool.or_false] at h
  obtain ⟨gs, hgs, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  exact ⟨gs, forall₂_of_mapM hgs, rfl⟩

theorem global_ok {T : Target} {cs : Array Composite} {g : GlobalVar} {y : Lc.Global}
    (h : Lower.global T cs g = .ok y) :
    y.name = refOf g.symbol g.linkage ∧ C.objSize T cs g.type.ty = some y.size ∧ y.align = g.align ∧
      (y.init.isSome = true ↔ g.status ≠ .declaration) := by
  unfold Lower.global at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨sz, hsz, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  refine ⟨rfl, liftOpt_ok hsz, rfl, ?_⟩
  cases g.status <;> simp <;> decide

/-- A lowered global is a common one (`Lc.Global.common`) exactly when its
source is a common definition (`GlobalVar.isCommonDef`). -/
theorem global_common {T : Target} {cs : Array Composite} {g : GlobalVar} {y : Lc.Global}
    (h : Lower.global T cs g = .ok y) : y.common = g.isCommonDef := by
  unfold Lower.global at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨sz, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  rfl

/-- A lowered object passed `Lower.constCommonCheck`. -/
theorem global_constCommon {T : Target} {cs : Array Composite} {g : GlobalVar} {y : Lc.Global}
    (h : Lower.global T cs g = .ok y) : Lower.constCommonCheck T cs g = .ok () := by
  unfold Lower.global at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨sz, -, h⟩ := bind_ok h
  obtain ⟨_, hc, -⟩ := bind_ok h
  exact hc

/-- **A lowered common definition of a `const` type is `const` at every
bit** (`Compile.constCovered`): `Lower.constCommonCheck` refuses the
others. -/
theorem global_constCovered {T : Target} {cs : Array Composite} {g : GlobalVar} {y : Lc.Global}
    (h : Lower.global T cs g = .ok y) (hc : g.isCommonDef = true) (hk : C.constObj g.type = true) :
    constCovered T cs g.type = true := by
  have := global_constCommon h
  unfold Lower.constCommonCheck at this
  rw [hc, hk] at this
  cases e : constCovered T cs g.type
  · rw [e] at this; cases this
  · rfl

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

/-- **A lowered object's volatile part is of the admitted shape**
(`Compile.volScopeB` at `constCoverFuel`: non-enumerated integer
(`.int`) and pointer scalars, and arrays of fixed length of them): the one fact of the lowering's gate
on volatile globals that `Main.volsCovered` reads. Today it holds
vacuously, as `Lower.global` refuses every object with a volatile part
(`global_noVol`); the gate that admits volatile globals (c-2c) asks
`volScopeB constCoverFuel` of the type of each one it admits, and this
lemma is re-proved from that check. -/
theorem global_volScope {T : Target} {cs : Array Composite} {g : GlobalVar} {y : Lc.Global}
    (h : Lower.global T cs g = .ok y) (hv : C.hasVolatile g.type = true) :
    Compile.volScopeB Compile.constCoverFuel g.type = true :=
  absurd hv (by rw [global_noVol h]; decide)

/-- A global of a lowered unit is the lowering of a kept object, or a
string literal's read-only global (`Lower.strGlobal`). -/
theorem global_of_mem {T : Target} {P : Ast.Program} {fl : Bool} {U : Lc.Unit} (h : Lower.unit T P fl = .ok U) {y : Lc.Global}
    (hy : y ∈ U.globals) : (∃ g ∈ P.globals.toList, kept P g = true ∧ Lower.global T P.composites g = .ok y) ∨
      ∃ d ∈ P.strings.toList, y = Lower.strGlobal T d := by
  obtain ⟨gs, hpw, he⟩ := unit_globals h
  rw [he] at hy
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨g, hg, hgy⟩ := pw_mem_right hpw y hy
    obtain ⟨hg, hk⟩ := List.mem_filter.1 hg
    exact .inl ⟨g, hg, hk, hgy⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
    exact .inr ⟨d, hd, rfl⟩

/-- A kept object of a unit is lowered to one of its globals. -/
theorem mem_of_global {T : Target} {P : Ast.Program} {fl : Bool} {U : Lc.Unit} (h : Lower.unit T P fl = .ok U) {g : GlobalVar}
    (hg : g ∈ P.globals.toList) (hk : kept P g = true) : ∃ y ∈ U.globals, Lower.global T P.composites g = .ok y := by
  obtain ⟨gs, hpw, he⟩ := unit_globals h
  obtain ⟨y, hy, hgy⟩ := pw_mem_left hpw g (List.mem_filter.2 ⟨hg, hk⟩)
  exact ⟨y, he ▸ List.mem_append_left _ hy, hgy⟩

/-! ### The lowering's functions -/

theorem funcsOf_mem_left {T : Target} {P : Ast.Program} {fl : Bool} :
    ∀ {l : List FunctionDecl} {fs : List Lc.Func}, FuncsOfAt T P fl l fs → ∀ f ∈ l, ∀ b, f.body = some b →
      ∃ fn ∈ fs, Lower.func T P.view f b fl = .ok fn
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

theorem funcsOf_mem_right {T : Target} {P : Ast.Program} {fl : Bool} :
    ∀ {l : List FunctionDecl} {fs : List Lc.Func}, FuncsOfAt T P fl l fs → ∀ fn ∈ fs,
      ∃ f ∈ l, ∃ b, f.body = some b ∧ Lower.func T P.view f b fl = .ok fn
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
theorem decl_of_mem {T : Target} {P : Ast.Program} {fl : Bool} {U : Lc.Unit} (h : Lower.unit T P fl = .ok U) {d : Lc.FuncDecl}
    (hd : d ∈ U.decls) : ∃ f ∈ P.functions.toList, f.body = none ∧ (C.usedSyms P).contains f.symbol = true ∧
      sigOf? T f.type fl = some d.sig ∧ d.name = refOf f.symbol f.linkage := by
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

/-! ### The middle end, the passes and selection -/

/-- The selected middle-end output of a unit after the passes at options
`o`, for any optional rules `opt`: its globals and declarations, and the
selection of each of its functions after the passes (`postFunc`). -/
theorem select_middleAt {opt : List Rules.Rule} (o : Opts) (U : Lc.Unit) :
    (selectWith opt (middleAt o U)).globals = U.globals ∧ (selectWith opt (middleAt o U)).decls = U.decls ∧
      (selectWith opt (middleAt o U)).funcs = U.funcs.map fun f => Select.selFunc opt (postFunc o U f) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [selectWith, middleAt_unit, List.map_map, Function.comp_def]

theorem selFunc_post {opt : List Rules.Rule} (o : Opts) (U : Lc.Unit) (f : Lc.Func) :
    (Select.selFunc opt (postFunc o U f)).name = f.name ∧ (Select.selFunc opt (postFunc o U f)).sig = f.sig ∧
      (Select.selFunc opt (postFunc o U f)).params = f.params.zipIdx.map fun p => (Mx.width p.1.2, Select.paramReg p.2) := by
  simp [Select.selFunc]

/-- The allocated selection of a unit's middle-end output after the
passes at options `o`, for any optional rules `opt`: its globals and
declarations, and the allocation of the selection of each of its
functions after the passes (`prepare`: allocation renames registers and
destruction turns block parameters into moves, neither touches names or
signatures). -/
theorem unit_select_middleAt {opt : List Rules.Rule} (o : Opts) (U : Lc.Unit) :
    (prepare (selectWith opt (middleAt o U))).globals = U.globals ∧
      (prepare (selectWith opt (middleAt o U))).decls = U.decls ∧
      (prepare (selectWith opt (middleAt o U))).funcs =
        U.funcs.map fun f => prepareFunc (Select.selFunc opt (postFunc o U f)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [prepare, selectWith, middleAt_unit, List.map_map, Function.comp_def]

theorem funcA_post {opt : List Rules.Rule} (o : Opts) (U : Lc.Unit) (f : Lc.Func) :
    (prepareFunc (Select.selFunc opt (postFunc o U f))).name = f.name ∧
      (prepareFunc (Select.selFunc opt (postFunc o U f))).sig = f.sig ∧
      (prepareFunc (Select.selFunc opt (postFunc o U f))).params.map (·.1) =
        f.params.zipIdx.map fun p => Mx.width p.1.2 := by
  refine ⟨(selFunc_post (opt := opt) o U f).1, (selFunc_post (opt := opt) o U f).2.1, ?_⟩
  rw [Destruct.prepareFunc_params_fst, (selFunc_post (opt := opt) o U f).2.2, List.map_map]; rfl

theorem mem_decls_ms {opt : List Rules.Rule} {o : Opts} {U : Lc.Unit} {d : Lc.FuncDecl}
    (h : d ∈ (prepare (selectWith opt (middleAt o U))).decls) : d ∈ U.decls := by
  rwa [(unit_select_middleAt o U).2.1] at h

theorem mem_globals_ms {opt : List Rules.Rule} {o : Opts} {U : Lc.Unit} {y : Lc.Global}
    (h : y ∈ (prepare (selectWith opt (middleAt o U))).globals) : y ∈ U.globals := by
  rwa [(unit_select_middleAt o U).1] at h

theorem globals_ms_mem {opt : List Rules.Rule} {o : Opts} {U : Lc.Unit} {y : Lc.Global}
    (h : y ∈ U.globals) : y ∈ (prepare (selectWith opt (middleAt o U))).globals := by
  rwa [(unit_select_middleAt o U).1]

/-- Unit `u` of the allocated selected units after the passes, unit `u`
selected with optional rules `O u`. -/
theorem ms_get {O : Nat → List Rules.Rule} {os : List Opts} {lcs : List Lc.Unit} {u : Nat} {un : Mx.Unit}
    (h : ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un) :
    ∃ U, lcs[u]? = some U ∧ un = prepare (selectWith (O u) (middleAt (optsAt os u) U)) := by
  simp only [Select.selUnits, List.getElem?_map, List.getElem?_mapIdx, Option.map_eq_some_iff] at h
  obtain ⟨m, ⟨g, hg, rfl⟩, rfl⟩ := h
  obtain ⟨U, hU, rfl⟩ := middles_get_inv hg
  exact ⟨U, hU, rfl⟩

theorem ms_get_of {O : Nat → List Rules.Rule} {os : List Opts} {lcs : List Lc.Unit} {u : Nat} {U : Lc.Unit}
    (h : lcs[u]? = some U) :
    ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some (prepare (selectWith (O u) (middleAt (optsAt os u) U))) := by
  simp [Select.selUnits, List.getElem?_map, middles_get h]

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

/-- The lowering's type of a slice type. -/
def stySl : Frontend.Slice.Ty → Sty
  | .int k => Proof.Lower.sty (.int k)
  | .ptr _ => .ptr
  | .comp _ => .ptr
  | .void => .ptr
  | .fn _ _ => .ptr
  | .arr _ _ => .ptr
  -- Only a pointer's target or an array's element (#869), never a value's.
  | .flt _ => .ptr
  -- Likewise a run-time length (`Slice.Ty.vla`, with `Typed`'s `vla` flag).
  | .vla _ => .ptr

theorem styOf?_slice {q : QualType} {τ : Frontend.Slice.Ty} (h : Frontend.Slice.QualType.slice? q = some τ) :
    styOf? Target.x86_64_linux q.ty = some (stySl τ) := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Proof.Progress.slice_ty h
  rcases Proof.Progress.ctype_slice ht with ⟨_, hk, rfl, rfl⟩ | ⟨q', τ', rfl, rfl⟩
  · exact Proof.Lower.styOf?_int hk
  · rfl

end VerifiedCC.Proof.Iface
