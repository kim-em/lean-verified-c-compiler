/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Sim

/-!
# The backward simulation of selection: entering a function, and calls

`entry_R`: a new activation of a function of the units (an internal call,
or a call in by the environment) relates, at the start of the selected
entry block, to the flat activation at the start of the `Cfg` entry
block, after `bindParams` (which succeeds: the stack is mapped).

`item_call`: the `ItemOK` of a call instruction (direct or indirect),
for every outcome of the `Mx` call: into the units, a fault at the
guard, an external call; argument widths that differ from the callee's
parameters cannot occur (`Instr.sigOk`, `FuncOk.sig`).

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx
open VerifiedCC.Bridge.Flat (frameBase)

/-! ### Facts of the layout and the flat semantics -/

theorem frame_wf {gs : List Cfg.Unit} {FL : FlatLayout} (hwf : FL.WF gs) {u : Nat} {fn : Cfg.Func}
    {fl : FrameLayout} (hm : (u, fn) ∈ funcsOf gs) (hf : FL.frame (Cfg.symOfRef u fn.name) = some fl) : fl.WF fn := by
  obtain ⟨fl', h1, h2⟩ := hwf.frame u fn hm
  rw [hf] at h1; cases h1; exact h2

theorem bindParams_dom {sa : SlotId → Option Nat} :
    ∀ {m : FMem} {ps : List (SlotId × Sty)} {vs : List FVal} {m' : FMem}, Cfg.bindParams sa m ps vs = some m' →
      SameDom m m'
  | m, [], [], m', h => by simp only [Cfg.bindParams, Option.some.injEq] at h; subst h; exact .refl _
  | m, (s, t) :: ps, v :: vs, m', h => by
      simp only [Cfg.bindParams] at h
      split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨a, -, m₁, hw, hb⟩ := h
        exact (writeBytes_dom hw).trans (bindParams_dom hb)
      · cases h
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by simp [Cfg.bindParams] at h

theorem evalList_types {sym : SymRef → Option Nat} {slot : SlotId → Option Nat} {env : FTemps} :
    ∀ {es : List AExpr} {vs : List FVal}, Expr.fevalList sym slot env es = some vs → vs.map (·.1) = es.map (·.1)
  | [], vs, h => by simp only [Expr.fevalList, Option.some.injEq] at h; subst h; rfl
  | ⟨t, e⟩ :: es, vs, h => by
      simp only [Expr.fevalList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨v, -, vs', hvs, rfl⟩ := h
      simp [evalList_types hvs]

theorem lookup_pair {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (a', b') :: l, a, b, h => by
      simp only [List.lookup] at h
      split at h
      · rename_i he; cases h; simp only [beq_iff_eq] at he; subst he; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (lookup_pair h)

theorem entry_eq {opt : List Rules.Rule} {cb : Bool} {fn : Cfg.Func} {b : Mx.Block} (h : (selFunc opt cb fn).block (selFunc opt cb fn).entry = some b) :
    b = entryBlock fn := by
  rw [selFunc_block] at h; simp only [selFunc, ↓reduceIte, Option.some.injEq] at h; exact h.symm

section

variable {gs : List Cfg.Unit} {O : Nat → List Rules.Rule × Bool} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout}

theorem fn_facts' (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g) {u : Nat} {fn : Cfg.Func} (h : (u, fn) ∈ funcsOf gs) :
    Cfg.FuncOk fn ∧ FuncExtra fn := fn_facts hgs h

theorem findDef_mem {s : C.Sym} {u : Nat} {fn : Cfg.Func} (h : Cfg.findDef gs s = some (u, fn)) :
    (u, fn) ∈ funcsOf gs := List.mem_of_find?_eq_some h

theorem findDef_name {s : C.Sym} {u : Nat} {fn : Cfg.Func} (h : Cfg.findDef gs s = some (u, fn)) :
    Cfg.symOfRef u fn.name = s := by
  have := List.find?_some h; simpa using this

theorem findByAddr_mem {f : Nat} {u : Nat} {fn : Cfg.Func} (h : Cfg.findByAddr gs FL f = some (u, fn)) :
    (u, fn) ∈ funcsOf gs := List.mem_of_find?_eq_some h

/-- A new activation of a function of the units, at the start of the
selected entry block, relates to the flat activation at the start of the
entry block, after the parameters are bound. -/
theorem entry_R (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g) (hwf : FL.WF gs) {u : Nat} {fn : Cfg.Func}
    {fr : FrameLayout} {B outSP csp : Nat} {ρ : Regs} {hp hp' : Flat.Heap} {stk : List Mx.Frame} {fstk : List Cfg.FFrame} {m : FMem}
    {vs : List FVal} (hmem : (u, fn) ∈ funcsOf gs) (hfr : FL.frame (Cfg.symOfRef u fn.name) = some fr)
    (hlo : FL.stackLo + fr.size ≤ B) (htop : B ≤ FL.top) (hsrel : StkRel gs FL stk fstk) (hsinv : StkInv FL stk)
    (hainv : ActInv FL (enter u (selFunc opt cb fn) fr B outSP ρ hp) stk) (hmap : Mapped FL m)
    (htypes : vs.map (·.1) = fn.paramTys) (hin : ArgsIn (selFunc opt cb fn).params (vs.map Cfg.FVal.abi) ρ)
    (hout : Cfg.NotInternal fstk → outSP = csp) (hh : hp = hp') :
    ∃ m' blk, Cfg.bindParams (Cfg.slotAddrAt fr B) m fn.params (fn.slotArgs vs) = some m' ∧ fn.blocks.lookup fn.entry = some blk ∧
      ∀ fa : Cfg.FAct, fa = ⟨u, fn, fr, B, csp, FTemps.start fn.resParam vs, hp', B - fr.size, [], 0⟩ →
      RS gs O FL ((entryBlock fn).body.length + 1 +
          (selBlock opt cb fn.va blk (blockK opt cb fn.va fn.blocks 0 fn.entry)).1.body.length)
        (.run (enter u (selFunc opt cb fn) fr B outSP ρ hp) (entryBlock fn).body (.jmp ⟨fn.entry, []⟩) stk m)
        (.run fa blk.body blk.term fstk m') := by
  obtain ⟨hok, hx⟩ := fn_facts hgs hmem
  have hfl := frame_wf hwf hmem hfr
  obtain ⟨m', hb⟩ := bindParams_some hfl hlo htop fn.params hx.params (slotArgs_tys htypes) hmap
  obtain ⟨blk, hblk, hpar⟩ := hok.entry
  have hstk : ∀ x, stkReserved stk x = true → B ≤ x := hainv.1.reserved
  have hro : ∀ x, B - fr.size ≤ x → x < B → writable (selUnits O gs) FL (enter u (selFunc opt cb fn) fr B outSP ρ hp).heap x = true := by
    intro x h1 h2
    simp only [writable, Bool.or_eq_true, decide_eq_true_eq]
    exact .inl (.inl ⟨by omega, by omega⟩)
  have hB : B < 2 ^ 64 := by have := hwf.top.2.2; unfold C.Mem.addrBound at this; omega
  obtain ⟨ρ', he, hon⟩ := entry_ok (P := selUnits O gs) (FL := FL) (a := enter u (selFunc opt cb fn) fr B outSP ρ hp)
    (R := rsv FL (enter u (selFunc opt cb fn) fr B outSP ρ hp) stk) rfl rfl hfl hB (show fr.size ≤ B by omega)
    (fun x h h1 h2 => by
      simp only [enter] at h1 h2
      simp only [rsv, ordReserved, accReserved, Bool.and_eq_true, Bool.or_eq_true] at h
      rcases h with ⟨h | h, -⟩ | h
      · exact h
      · have := hstk x h; omega
      · rw [hwf.volB_stack (by omega) (by omega)] at h; cases h) hro hx.params htypes hin hb
  refine ⟨m', blk, hb, hblk, fun fa hfa => ?_⟩
  subst hfa
  have hon' : RegsOn (funcTemps fn) (ofFTemps (mergeT (entryTemps fn) (FTemps.start fn.resParam vs) ρ')) ρ' :=
    (mergeT_hold hon).regsOn_of_agree (fun _ _ _ => rfl)
  refine ⟨_, entry_seq hblk _ ρ' fstk m', ?_⟩
  refine R.entry (fa := ⟨u, fn, fr, B, csp, mergeT (entryTemps fn) (FTemps.start fn.resParam vs) ρ', hp', B - fr.size, [], 0⟩) he rfl hblk hpar
    (selFunc_block_of_lookup (by rw [lookup_eq_block]; exact hblk)) ?_ (entry_noAtom fn)
  exact {
    code := rfl
    term := rfl
    act := ⟨⟨rfl, rfl, rfl, hon', Cfg.FAct.slotAddr_static hx.dyns⟩, rfl, hmem, hfr, htop, hlo, hh, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩⟩
    body := ⟨fn.entry, blk, [], lookup_pair hblk, rfl, rfl⟩
    srel := hsrel
    sinv := hsinv
    ainv := hainv
    out := hout
    mem := hmap.dom (bindParams_dom hb) }

theorem symOfRef_name (u : Nat) (f : SymRef) : (Cfg.symOfRef u f).name = f.name := by
  unfold Cfg.symOfRef; split <;> rfl

theorem symOfRef_unit (u : Nat) (f : SymRef) : (Cfg.symOfRef u f).unit = none ↔ f.internal = false := by
  unfold Cfg.symOfRef; split <;> simp_all

theorem notInternal_pending {fa : Cfg.FAct} {dst : Option ATemp} {ret : Option Sty} {f : String}
    {b : List Cfg.Inst} {t : Cfg.Term} {fstk : List Cfg.FFrame} :
    Cfg.NotInternal (.pending fa dst ret f b t :: fstk) := by
  intro _ _ _ _ _ h; cases h

/-- What a flat call step tells of the callee and the arguments. -/
theorem callStep_facts {fa : Cfg.FAct} {dst : Option ATemp} {f : Callee} {sig : Sig} {args : List AExpr}
    {b : List Cfg.Inst} {t : Cfg.Term} {fstk : List Cfg.FFrame} {m : FMem} {l : Option C.Event} {s' : Cfg.FState}
    (h : Cfg.FCallStep gs FL fa dst f sig args b t fstk m l s') :
    ∃ s vs, Cfg.resolveCallee gs FL fa f = some s ∧ fa.evalList FL args = some vs ∧
      (∀ u fn, Cfg.findDef gs s = some (u, fn) → SigFits fn.va fn.sig sig) ∧
      (Cfg.findDef gs s = none → s.unit = none ∧ Lc.ExtSigOK (gs.map (·.decls)) s.name sig) := by
  cases h with
  | internal hr hf hs hv =>
      exact ⟨_, _, hr, hv, fun u fn h => by rw [hf] at h; cases h; exact hs, fun h => by rw [hf] at h; cases h⟩
  | fault hr hf hs hv =>
      exact ⟨_, _, hr, hv, fun u fn h => by rw [hf] at h; cases h; exact hs, fun h => by rw [hf] at h; cases h⟩
  | external hr hf hu hx hv =>
      refine ⟨_, _, hr, hv, ?_, fun _ => ⟨hu, hx⟩⟩
      intro u fn h; rw [hf] at h; cases h

theorem mxWidth_n (t : Sty) : (width t).n = t.width := by
  cases t with
  | flt f => cases f <;> rfl
  | _ => rfl

/-- **The selected external call fits the declarations** (`Mx.declFits`)
when the flat call's signature agrees with every declaration
(`Lc.ExtSigOK`: it is the declaration's, or, for a variadic one, starts
with its parameters and has its result): the arguments have the
signature's parameter types, and a destination its result type. -/
theorem declFits_select {name : String} {sig : Sig} {rs : List Mx.Arg} {vs : List FVal} {ρs : Regs}
    {dst : Option ATemp} (hx : Lc.ExtSigOK (gs.map (·.decls)) name sig)
    (hh : ArgsHold ρs rs vs) (htypes : vs.map (·.1) = sig.params) :
    declFits (selUnits O gs) name rs (selDst sig.ret dst) = true := by
  have hw : rs.map (fun a => (a.w.n, a.flt)) = sig.params.map (fun t => ((width t).n, t.isFlt)) := by
    rw [← htypes, List.map_map]; exact ArgsHold.classes hh
  simp only [declFits, List.all_eq_true]
  intro x hxm d hd
  obtain ⟨u, g, hg, rfl⟩ := mem_selUnits hxm
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq]
  by_cases hn : d.name = { name := name, internal := false }
  · right
    have hsig := hx _ (List.mem_map_of_mem hg) d (by simpa [selectWith] using hd) hn
    have hmx : sig.params.map Sty.width = sig.params.map (fun t => (Mx.width t).n) :=
      List.map_congr_left fun t _ => (mxWidth_n t).symm
    unfold Lc.DeclSigOK at hsig
    have hret : d.sig.ret = sig.ret := by
      split at hsig
      · exact hsig.2.1
      · rw [hsig]
    refine ⟨?_, ?_⟩
    · split at hsig
      · rename_i hv
        simp only [hv, ite_true, hw]
        exact List.isPrefixOf_iff_prefix.2 (hsig.1.map _)
      · rename_i hv
        simp only [hv, Bool.false_eq_true, ite_false, beq_iff_eq, hw, hsig]
    · simp [selDst, Option.map_map, Function.comp_def, hret]
  · exact .inl hn

/-- The named arguments of a call have the callee's parameter types
(all of them, for a callee that is not variadic: `SigFits`). -/
theorem call_types (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g) {u : Nat} {fn : Cfg.Func} {sig : Sig}
    {args : List AExpr} {vs : List FVal} (hmem : (u, fn) ∈ funcsOf gs) (hsig : SigFits fn.va fn.sig sig)
    (hok : (args.map (·.1) == sig.params) = true) (hvs : vs.map (·.1) = args.map (·.1)) :
    (namedArgs fn.va fn.paramTys.length vs).map (·.1) = fn.paramTys := by
  have hps := (fn_facts hgs hmem).1.sig
  have hvs' : vs.map (·.1) = sig.params := by rw [hvs]; simpa using hok
  unfold namedArgs
  split
  · have hl : fn.paramTys.length = fn.sig.params.length := by rw [← hps]
    rw [List.map_take, hvs', hl, hps]
    exact (List.prefix_iff_eq_take.1 hsig.params).symm
  · rename_i hv
    have hn : fn.va = none := by simpa using hv
    rw [hn, sigFits_none] at hsig
    rw [hvs', hps, hsig]

theorem selFunc_va (f : Cfg.Func) : (selFunc opt cb f).va = f.va := rfl

theorem selFunc_plen (f : Cfg.Func) : (selFunc opt cb f).params.length = f.paramTys.length := by
  simp [selFunc_params, pparams]

/-- A function has a temp entry parameter only if it is not variadic
(`FuncOk.resVa`): the registers' named arguments, less the temp entry
parameter's, are the slot parameters' named arguments, and the entry
temporaries are the same. -/
theorem named_slot {fn : Cfg.Func} (h : fn.resParam = none ∨ fn.va = none) (vs : List FVal) :
    fn.slotArgs (namedArgs fn.va fn.paramTys.length vs) = namedArgs fn.va fn.params.length (fn.slotArgs vs) ∧
      FTemps.start fn.resParam (namedArgs fn.va fn.paramTys.length vs) = FTemps.start fn.resParam vs := by
  rcases h with h | h
  · simp [Cfg.Func.slotArgs, Cfg.Func.paramTys, h]
  · simp [h]

/-- The machine's named and trailing arguments are the flat ones'. -/
theorem abi_named {fn : Cfg.Func} {ρs : Regs} {rs : List Mx.Arg} {vs : List FVal}
    (hab : abiArgs ρs rs = vs.map Cfg.FVal.abi) :
    namedArgs (selFunc opt cb fn).va (selFunc opt cb fn).params.length (abiArgs ρs rs) =
      (namedArgs fn.va fn.paramTys.length vs).map Cfg.FVal.abi := by
  rw [hab, selFunc_va, selFunc_plen, namedArgs_map]

theorem abi_trail {fn : Cfg.Func} {ρs : Regs} {rs : List Mx.Arg} {vs : List FVal}
    (hab : abiArgs ρs rs = vs.map Cfg.FVal.abi) :
    (abiArgs ρs rs).drop (selFunc opt cb fn).params.length = ((fn.slotArgs vs).drop fn.params.length).map Cfg.FVal.abi := by
  rw [hab, selFunc_plen, Cfg.Func.slotArgs, slotArgs, ← List.map_drop, List.drop_drop, Cfg.Func.paramTys]
  simp [resTys, Nat.add_comm]

theorem abi_vaSize {fn : Cfg.Func} {ρs : Regs} {rs : List Mx.Arg} {vs : List FVal}
    (hab : abiArgs ρs rs = vs.map Cfg.FVal.abi) :
    Cfg.avaSize (selFunc opt cb fn).va ((abiArgs ρs rs).drop (selFunc opt cb fn).params.length) =
      Cfg.fvaSize fn.va ((fn.slotArgs vs).drop fn.params.length) := by
  rw [abi_trail hab, selFunc_va, Cfg.avaSize_abi]

theorem abi_vaEntry {fn : Cfg.Func} {ρs : Regs} {rs : List Mx.Arg} {vs : List FVal} {fr : FrameLayout} {B : Nat}
    {m m' : FMem} (hab : abiArgs ρs rs = vs.map Cfg.FVal.abi) :
    Cfg.AVaEntry fr B (selFunc opt cb fn).va ((abiArgs ρs rs).drop (selFunc opt cb fn).params.length) m m' ↔
      Cfg.FVaEntry fr B fn.va ((fn.slotArgs vs).drop fn.params.length) m m' := by
  rw [abi_trail hab, selFunc_va, Cfg.aVaEntry_abi]

theorem vaEntry_dom {fr : FrameLayout} {B : Nat} {va : Option (Nat × Nat × Nat)} {vs : List FVal} {m m' : FMem}
    (h : Cfg.FVaEntry fr B va vs m m') : SameDom m m' := by
  cases h with
  | plain => exact .refl _
  | va _ _ _ _ h5 h6 => exact (writeBytes_dom h5).trans (writeBytes_dom h6)

/-- What the flat call into a function of the units does: it enters it
(its frame and overflow area fit, and the variadic entry writes its
areas), or it faults. -/
theorem flat_int_or_fault {fa : Cfg.FAct} {dst : Option ATemp} {f : Callee} {sig : Sig} {args : List AExpr}
    {b : List Cfg.Inst} {t : Cfg.Term} {fstk : List Cfg.FFrame} {m : FMem} {l : Option C.Event} {s' : Cfg.FState}
    (hc : Cfg.FCallStep gs FL fa dst f sig args b t fstk m l s') {s : C.Sym} {vs : List FVal} {u : Nat}
    {fn : Cfg.Func} {fr : FrameLayout} (hres : Cfg.resolveCallee gs FL fa f = some s)
    (hvs : fa.evalList FL args = some vs) (hfd : Cfg.findDef gs s = some (u, fn))
    (hfr : FL.frame (Cfg.symOfRef u fn.name) = some fr) :
    (FL.stackLo + fr.size ≤ frameBase fa.sp ∧ Cfg.fvaSize fn.va ((fn.slotArgs vs).drop fn.params.length) ≤ Flat.argWindow ∧
      ∃ m', Cfg.FVaEntry fr (frameBase fa.sp) fn.va ((fn.slotArgs vs).drop fn.params.length) m m') ∨
    (frameBase fa.sp < FL.stackLo + fr.size ∨ Flat.argWindow < Cfg.fvaSize fn.va ((fn.slotArgs vs).drop fn.params.length)) := by
  cases hc with
  | internal hr hf _ hv hfr' hlo hwin hent =>
    obtain rfl := Option.some.inj (hres.symm.trans hr)
    rw [hfd, Option.some.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
    obtain rfl := Option.some.inj (hvs.symm.trans hv)
    rw [hfr, Option.some.injEq] at hfr'; subst hfr'
    exact .inl ⟨hlo, hwin, _, hent⟩
  | fault hr hf _ hv hfr' hlt =>
    obtain rfl := Option.some.inj (hres.symm.trans hr)
    rw [hfd, Option.some.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
    obtain rfl := Option.some.inj (hvs.symm.trans hv)
    rw [hfr, Option.some.injEq] at hfr'; subst hfr'
    exact .inr hlt
  | external hr hf =>
    obtain rfl := Option.some.inj (hres.symm.trans hr)
    rw [hfd] at hf; cases hf

/-- A call into the units. -/
theorem call_int (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g) (hwf : FL.WF gs) {k : Nat} {a : Act} {code : List Mx.Instr}
    {term : Mx.Term} {stk : List Mx.Frame} {m : FMem} {fa : Cfg.FAct} {dst : Option ATemp} {f : Callee} {sig : Sig}
    {args : List AExpr} {b : List Cfg.Inst} {fterm : Cfg.Term} {fstk : List Cfg.FFrame}
    (hB : Bnd gs opt cb FL k a code term stk m fa (.op (.call dst f sig args) :: b) fterm fstk) {ρs : Regs}
    (hA : ARel gs opt cb FL fa { a with regs := ρs }) {s : C.Sym} {vs : List FVal} {u : Nat} {fn : Cfg.Func}
    {fr : FrameLayout} {ρ : Regs} (hres : Cfg.resolveCallee gs FL fa f = some s)
    (hvs : fa.evalList FL args = some vs) (hfd : Cfg.findDef gs s = some (u, fn)) (hsig : SigFits fn.va fn.sig sig)
    (hok : (args.map (·.1) == sig.params) = true)
    (hfr : FL.frame (Cfg.symOfRef u fn.name) = some fr) (hlo : FL.stackLo + fr.size ≤ frameBase fa.sp)
    (hwin : Cfg.fvaSize fn.va ((fn.slotArgs vs).drop fn.params.length) ≤ Flat.argWindow) {m' : FMem}
    (hent : Cfg.FVaEntry fr (frameBase fa.sp) fn.va ((fn.slotArgs vs).drop fn.params.length) m m')
    (hin : ArgsIn (selFunc (O u).1 (O u).2 fn).params ((namedArgs fn.va fn.paramTys.length vs).map Cfg.FVal.abi) ρ)
    (hfdst : ∀ d, dst = some d → sig.ret = some d.1) :
    ∃ i s', Plus (Cfg.flatLTS gs FL) (.run fa (.op (.call dst f sig args) :: b) fterm fstk m) [] s' ∧
      RS gs O FL i (.run (enter u (selFunc (O u).1 (O u).2 fn) fr (frameBase fa.sp) 0 ρ a.heap) (entryBlock fn).body (entryBlock fn).term
        (.internal { a with regs := ρs, vaOut := Cfg.fvaSize fn.va ((fn.slotArgs vs).drop fn.params.length) } (selDst sig.ret dst)
          (selRest opt cb fa.fn.va (selInstr opt fa.fn.va (.call dst f sig args) k).2 b fterm) term :: stk) m') s' := by
  have hmem := findDef_mem hfd
  have htypes := call_types hgs hmem hsig hok (evalList_types hvs)
  have htop : frameBase fa.sp ≤ FL.top :=
    Nat.le_trans (frameBase_le _) (Nat.le_trans hA.sp_le hA.top)
  have hsp : ({ a with regs := ρs } : Act).sp = fa.sp := hA.sp
  have hainv : ActInv FL (enter u (selFunc (O u).1 (O u).2 fn) fr (frameBase fa.sp) 0 ρ a.heap)
      (.internal { a with regs := ρs, vaOut := Cfg.fvaSize fn.va ((fn.slotArgs vs).drop fn.params.length) } (selDst sig.ret dst)
        (selRest opt cb fa.fn.va (selInstr opt fa.fn.va (.call dst f sig args) k).2 b fterm) term :: stk) :=
    ⟨⟨hsp ▸ frameBase_le _, by show ({ a with regs := ρs, vaOut := _ } : Act).sp ≤ a.base; rw [show ({ a with regs := ρs, vaOut := _ } : Act).sp = a.sp from rfl, hA.sp, hA.on.base]; exact hA.sp_le, hB.ainv.1⟩,
      fun h => absurd rfl (h _ _ _ _ _)⟩
  have hsrel : StkRel gs FL (.internal { a with regs := ρs, vaOut := Cfg.fvaSize fn.va ((fn.slotArgs vs).drop fn.params.length) }
        (selDst sig.ret dst) (selRest opt cb fa.fn.va (selInstr opt fa.fn.va (.call dst f sig args) k).2 b fterm) term :: stk)
      (.internal { fa with vaOut := Cfg.fvaSize fn.va ((fn.slotArgs vs).drop fn.params.length) } dst b fterm :: fstk) := by
    rw [hB.term]; exact .cons (.internal (hA.withVa _) hB.body.tail hfdst) hB.srel hB.out
  obtain ⟨m'', blk, hb, hblk, hR⟩ := entry_R (csp := fa.sp) hgs hwf hmem hfr hlo htop hsrel
    ⟨hB.ainv, hB.sinv⟩ hainv (hB.mem.dom (vaEntry_dom hent)) htypes hin (fun h => absurd rfl (h _ _ _ _ _)) hA.heap
  have hns := named_slot (fn_facts hgs hmem).1.resVa vs
  rw [hns.1] at hb; rw [hns.2] at hR
  exact ⟨_, _, Plus.single' (l := none)
    (Cfg.FStep.call (Cfg.FCallStep.internal hres hfd hsig hvs hfr hlo hwin hent hb hblk)), hR _ rfl⟩

/-- An external call. -/
theorem call_ext {k : Nat} {a : Act} {code : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : FMem}
    {fa : Cfg.FAct} {dst : Option ATemp} {f : Callee} {sig : Sig} {args : List AExpr} {b : List Cfg.Inst}
    {fterm : Cfg.Term} {fstk : List Cfg.FFrame}
    (hB : Bnd gs opt cb FL k a code term stk m fa (.op (.call dst f sig args) :: b) fterm fstk) {ρs : Regs}
    (hA : ARel gs opt cb FL fa { a with regs := ρs }) {s : C.Sym} {vs : List FVal}
    (hres : Cfg.resolveCallee gs FL fa f = some s) (hvs : fa.evalList FL args = some vs)
    (hnone : Cfg.findDef gs s = none) (hunit : s.unit = none) (hx : Lc.ExtSigOK (gs.map (·.decls)) s.name sig)
    (hfd : ∀ d, dst = some d → sig.ret = some d.1) :
    Plus (Cfg.flatLTS gs FL) (.run fa (.op (.call dst f sig args) :: b) fterm fstk m)
        [.extCall s.name (vs.map Cfg.FVal.abi) (min (fa.sp + Flat.argWindow) FL.top)]
        (.wait (.pending fa dst sig.ret s.name b fterm :: fstk) m fa.sp fa.heap) ∧
      R gs O FL 0 (.wait (.pending { a with regs := ρs } (selDst sig.ret dst) (selRest opt cb fa.fn.va (selInstr opt fa.fn.va (.call dst f sig args) k).2 b fterm) term :: stk) m
        fa.sp a.heap)
        (.wait (.pending fa dst sig.ret s.name b fterm :: fstk) m fa.sp fa.heap) := by
  have hsp : ({ a with regs := ρs } : Act).sp = fa.sp := hA.sp
  have hh : a.heap = fa.heap := hA.heap
  refine ⟨Plus.single' (l := some _) (Cfg.FStep.call (Cfg.FCallStep.external hres hnone hunit hx hvs)), ?_⟩
  refine R.wait ?_ ⟨hB.ainv, hB.sinv⟩ notInternal_pending ?_ ?_ hB.mem hh
  · rw [hB.term]; exact .cons (.pending hA hB.body.tail hfd) hB.srel hB.out
  · simp only [Mx.envTop]; rw [← hsp]
    exact ⟨Nat.le_refl _, by show a.sp ≤ a.base; rw [show a.sp = ({ a with regs := ρs } : Act).sp from rfl, hsp, hA.on.base]; exact hA.sp_le, hB.ainv.1⟩
  · exact Nat.le_trans hA.sp_le hA.top

theorem findDirect_select (u : Nat) (g : SymRef) :
    findDirect (selUnits O gs) u g = (Cfg.findDef gs (Cfg.symOfRef u g)).map (fun p => (p.1, selFunc (O p.1).1 (O p.1).2 p.2)) :=
  findDef_selUnits (gs := gs) _

theorem findDef_selFunc {s : C.Sym} {u : Nat} {fn' : Mx.Func}
    (h : Mx.findDef (selUnits O gs) s = some (u, fn')) : ∃ fn, Cfg.findDef gs s = some (u, fn) ∧ fn' = selFunc (O u).1 (O u).2 fn := by
  rw [findDef_selUnits, Option.map_eq_some_iff] at h
  obtain ⟨⟨u', fn⟩, h1, h2⟩ := h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨fn, h1, rfl⟩

theorem findDef_selNone {s : C.Sym} (h : Mx.findDef (selUnits O gs) s = none) : Cfg.findDef gs s = none := by
  rw [findDef_selUnits, Option.map_eq_none_iff] at h; exact h

theorem selEntry (fn : Cfg.Func) : (selFunc opt cb fn).block (selFunc opt cb fn).entry = some (entryBlock fn) := by
  rw [selFunc_block]; simp [selFunc]

/-- The common part of the matching of a call's last instruction: the
flat call goes into the units, faults at the guard, or is external. -/
theorem call_cases (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g) (hwf : FL.WF gs) {k : Nat} {a : Act} {code : List Mx.Instr}
    {term : Mx.Term} {stk : List Mx.Frame} {m : FMem} {fa : Cfg.FAct} {dst : Option ATemp} {f : Callee}
    {sig : Sig} {args : List AExpr} {b : List Cfg.Inst} {fterm : Cfg.Term} {fstk : List Cfg.FFrame}
    (hB : Bnd gs opt cb FL k a code term stk m fa (.op (.call dst f sig args) :: b) fterm fstk) {ρs : Regs}
    (hA : ARel gs opt cb FL fa { a with regs := ρs }) {s : C.Sym} {vs : List FVal}
    (hres : Cfg.resolveCallee gs FL fa f = some s) (hvs : fa.evalList FL args = some vs)
    (hsigs : ∀ u fn, Cfg.findDef gs s = some (u, fn) → SigFits fn.va fn.sig sig)
    (hok : (args.map (·.1) == sig.params) = true) (hfdst : ∀ d, dst = some d → sig.ret = some d.1)
    {rs : List Mx.Arg}
    (hab : abiArgs ρs rs = vs.map Cfg.FVal.abi) :
    (∀ u fn' fr ρ m', Mx.findDef (selUnits O gs) s = some (u, fn') →
      FL.frame (Cfg.symOfRef u fn'.name) = some fr → FL.stackLo + fr.size ≤ frameBase ({ a with regs := ρs } : Act).sp →
      Cfg.avaSize fn'.va ((abiArgs ρs rs).drop fn'.params.length) ≤ Flat.argWindow →
      Cfg.AVaEntry fr (frameBase ({ a with regs := ρs } : Act).sp) fn'.va ((abiArgs ρs rs).drop fn'.params.length) m m' →
      ∀ b', fn'.block fn'.entry = some b' → ArgsIn fn'.params (namedArgs fn'.va fn'.params.length (abiArgs ρs rs)) ρ →
      ∃ i s', Plus (Cfg.flatLTS gs FL) (.run fa (.op (.call dst f sig args) :: b) fterm fstk m) [] s' ∧
        RS gs O FL i (.run (enter u fn' fr (frameBase ({ a with regs := ρs } : Act).sp) 0 ρ a.heap) b'.body b'.term
          (.internal { ({ a with regs := ρs } : Act) with vaOut := Cfg.avaSize fn'.va ((abiArgs ρs rs).drop fn'.params.length) }
            (selDst sig.ret dst) (selRest opt cb fa.fn.va (selInstr opt fa.fn.va (.call dst f sig args) k).2 b fterm) term :: stk) m') s') ∧
    (∀ u fn' fr, Mx.findDef (selUnits O gs) s = some (u, fn') →
      FL.frame (Cfg.symOfRef u fn'.name) = some fr →
      frameBase ({ a with regs := ρs } : Act).sp < FL.stackLo + fr.size ∨
        Flat.argWindow < Cfg.avaSize fn'.va ((abiArgs ρs rs).drop fn'.params.length) →
      ∃ i s', Plus (Cfg.flatLTS gs FL) (.run fa (.op (.call dst f sig args) :: b) fterm fstk m) [] s' ∧
        RS gs O FL i .fault s') ∧
    (∀ u fn', Mx.findDef (selUnits O gs) s = some (u, fn') →
      argsFit fn'.params fn'.pflt (namedArgs fn'.va fn'.params.length (abiArgs ρs rs)) = false → False) ∧
    (Mx.findDef (selUnits O gs) s = none → s.unit = none → Lc.ExtSigOK (gs.map (·.decls)) s.name sig →
      ∃ i s', Plus (Cfg.flatLTS gs FL) (.run fa (.op (.call dst f sig args) :: b) fterm fstk m)
          [.extCall s.name (abiArgs ρs rs) (min (({ a with regs := ρs } : Act).sp + Flat.argWindow) FL.top)] s' ∧
        RS gs O FL i (.wait (.pending { a with regs := ρs } (selDst sig.ret dst) (selRest opt cb fa.fn.va (selInstr opt fa.fn.va (.call dst f sig args) k).2 b fterm) term :: stk) m
          ({ a with regs := ρs } : Act).sp a.heap) s') := by
  have hsp : ({ a with regs := ρs } : Act).sp = fa.sp := hA.sp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u fn' fr ρ m' hmx hfr hlo hwin hent b' hb' hin
    obtain ⟨fn, hfd, rfl⟩ := findDef_selFunc hmx
    have := entry_eq hb'; subst this
    rw [abi_named hab] at hin; rw [abi_vaSize hab] at hwin ⊢; rw [abi_vaEntry hab] at hent
    rw [hsp] at hlo hent; rw [show frameBase a.sp = frameBase fa.sp from congrArg _ hsp]
    exact call_int hgs hwf hB hA hres hvs hfd (hsigs _ _ hfd) hok hfr hlo hwin hent hin hfdst
  · intro u fn' fr hmx hfr hlt
    obtain ⟨fn, hfd, rfl⟩ := findDef_selFunc hmx
    rw [hsp, abi_vaSize hab] at hlt
    exact ⟨0, _, Plus.single' (l := none) (Cfg.FStep.call (Cfg.FCallStep.fault hres hfd (hsigs _ _ hfd) hvs hfr hlt)),
      R.fault.rs⟩
  · intro u fn' hmx hfit
    obtain ⟨fn, hfd, rfl⟩ := findDef_selFunc hmx
    rw [abi_named hab, selFunc_params, selFunc_pflt fn (fn_facts hgs (findDef_mem hfd)).1.sig,
      argsFit_of_types fn.paramTys 0
      (call_types hgs (findDef_mem hfd) (hsigs _ _ hfd) hok (evalList_types hvs))] at hfit
    cases hfit
  · intro hnone hunit hx
    rw [hab]
    have h := call_ext (O := O) hB hA hres hvs (findDef_selNone hnone) hunit hx hfdst
    rw [← hsp] at h
    exact ⟨_, _, h.1, h.2.rs⟩

theorem exec_call_stuck {P : List Mx.Unit} {R : Nat → Bool} {a : Act} {m : FMem} {f : SymRef} {rs : List Mx.Arg}
    {ret : Option (Bits × Bool × Option VReg)} : exec P FL R a m (.call f rs ret) = .stuck := rfl

theorem exec_callInd_stuck {P : List Mx.Unit} {R : Nat → Bool} {a : Act} {m : FMem} {g : VReg} {rs : List Mx.Arg}
    {ret : Option (Bits × Bool × Option VReg)} : exec P FL R a m (.callInd g rs ret) = .stuck := rfl

/-- A call instruction. -/
theorem item_call (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g) (hwf : FL.WF gs) {k : Nat} {a : Act} {code : List Mx.Instr}
    {term : Mx.Term} {stk : List Mx.Frame} {m : FMem} {fa : Cfg.FAct} {dst : Option ATemp} {f : Callee}
    {sig : Sig} {args : List AExpr} {b : List Cfg.Inst} {fterm : Cfg.Term} {fstk : List Cfg.FFrame}
    (hB : Bnd gs opt cb FL k a code term stk m fa (.op (.call dst f sig args) :: b) fterm fstk) :
    ItemOK gs O opt cb FL k a code term stk m fa (.op (.call dst f sig args) :: b) fterm fstk := by
  by_cases hex : ¬ ∃ l s', Cfg.FCallStep gs FL fa dst f sig args b fterm fstk m l s'
  · exact .inl (silentBad_wrong (Cfg.FStep.callWrong hex))
  obtain ⟨_, _, hc⟩ := Classical.not_not.mp hex
  obtain ⟨s, vs, hres, hvs, hsigs, hext⟩ := callStep_facts hc
  obtain ⟨l, blk, hlb, hib⟩ := hB.body.head
  have hT : ∀ p ∈ (IR.Instr.call dst f sig args).temps, p ∈ funcTemps fa.fn := fun p hp =>
    mem_funcTemps hlb (by
      simp only [blockTemps, List.mem_append, List.mem_flatMap]
      exact .inl (.inr ⟨_, hib, by simpa [instTemps] using hp⟩))
  have hx := (fn_facts hgs hB.act.mem).2.insts _ hlb _ hib
  simp only [instExtra, IR.Instr.sigOk, Bool.and_eq_true] at hx
  obtain ⟨-, hok, hdst⟩ := hx
  have hfdst : ∀ d, dst = some d → sig.ret = some d.1 := by
    rintro d rfl; simpa using hdst
  have hargsT : ∀ p ∈ args.flatMap (·.2.temps), p ∈ funcTemps fa.fn := fun p hp =>
    hT p (by simp only [IR.Instr.temps, List.mem_append]; exact .inr hp)
  have hB' := hB.term
  cases f with
  | direct g =>
    obtain ⟨⟨ia, rs, k₂⟩, hsa⟩ : ∃ x, selArgs (ET opt) args k = x := ⟨_, rfl⟩
    obtain ⟨ρs, he, hf, -, hh, -⟩ :=
      selArgs_ok (P := selUnits O gs) (R := rsv FL a stk) (m := m) args k hB.act.on hargsT hvs
    rw [hsa] at he hf hh
    have hA : ARel gs opt cb FL fa { a with regs := ρs } := hB.act.withRegs (hB.act.on.regs.frame hf)
    have hab := abiArgs_eq hh
    simp only [Cfg.resolveCallee, Option.some.injEq] at hres; subst hres
    obtain ⟨hInt, hFault, hBad, hExt⟩ := call_cases hgs hwf hB hA rfl hvs hsigs hok hfdst hab
    have hfdir : findDirect (selUnits O gs) ({ a with regs := ρs } : Act).unit g =
        Mx.findDef (selUnits O gs) (Cfg.symOfRef fa.unit g) := by
      simp only [findDirect, hB.act.on.unit]
    have hsel : selInstr opt fa.fn.va (.call dst (.direct g) sig args) k = (ia ++ [.call g rs (selDst sig.ret dst)], k₂) := by
      rw [selInstr_direct, hsa]
    refine .inr ⟨ρs, m, .call g rs (selDst sig.ret dst) :: selRest opt cb fa.fn.va (selInstr opt fa.fn.va (.call dst (.direct g) sig args) k).2 b fterm, ?_, ?_, ?_, ?_⟩
    · rw [hB.code]; simp [stut_op, selRest, selBody_cons, selInst_op, hsel]
    · simpa [stut_op, hsel] using he
    · cases hfd : Mx.findDef (selUnits O gs) (Cfg.symOfRef fa.unit g) with
      | none =>
        have hu := (hext (findDef_selNone hfd)).1
        rw [symOfRef_unit] at hu
        exact ⟨_, _, Step.callExt hu (hfdir.trans hfd)⟩
      | some p =>
        obtain ⟨u, fn'⟩ := p
        obtain ⟨fn, hfd', rfl⟩ := findDef_selFunc hfd
        obtain ⟨fr, hfr, -⟩ := hwf.frame u fn (findDef_mem hfd')
        have hfit : argsFit (selFunc (O u).1 (O u).2 fn).params (selFunc (O u).1 (O u).2 fn).pflt
            (namedArgs (selFunc (O u).1 (O u).2 fn).va (selFunc (O u).1 (O u).2 fn).params.length (abiArgs ρs rs)) = true := by
          rw [abi_named hab, selFunc_params, selFunc_pflt fn (fn_facts hgs (findDef_mem hfd')).1.sig]
          exact argsFit_of_types fn.paramTys 0
            (call_types hgs (findDef_mem hfd') (hsigs _ _ hfd') hok (evalList_types hvs))
        have hsp : ({ a with regs := ρs } : Act).sp = fa.sp := hA.sp
        rcases flat_int_or_fault hc rfl hvs hfd' hfr with ⟨hlo, hwin, m', hent⟩ | hlt
        · obtain ⟨ρ, hin⟩ := argsIn_exists fn.paramTys 0
            (call_types hgs (findDef_mem hfd') (hsigs _ _ hfd') hok (evalList_types hvs))
          rw [← abi_named hab, ← selFunc_params] at hin
          rw [← abi_vaSize (opt := (O u).1) (cb := (O u).2) hab] at hwin
          rw [← abi_vaEntry (opt := (O u).1) (cb := (O u).2) hab, ← hsp] at hent
          rw [← hsp] at hlo
          exact ⟨_, _, Step.callInt (hfdir.trans hfd) hfr hfit hlo hwin hent (selEntry fn) hin⟩
        · rw [← abi_vaSize (opt := (O u).1) (cb := (O u).2) hab, ← hsp] at hlt
          exact ⟨_, _, Step.callFault (hfdir.trans hfd) hfr hfit hlt⟩
    · intro l' t' hs
      cases hs with
      | exec h => rw [exec_call_stuck] at h; cases h
      | execWrong _ h => rw [exec_call_stuck] at h; cases h
      | atomVol hh _ | atomVolWrong hh _ => simp [atomHit] at hh
      | vol h => simp [vexec] at h
      | volWrong h => simp [vexec] at h
      | dynFault h0 _ _ | dynWrong h0 _ => simp [Instr.dynSizeReg] at h0
      | callInt hfd hfr hfit hlo hwin hent hblk hin =>
        exact hInt _ _ _ _ _ (hfdir.symm.trans hfd) hfr hlo hwin hent _ hblk hin
      | callFault hfd hfr hfit hlt => exact hFault _ _ _ (hfdir.symm.trans hfd) hfr hlt
      | callBad hfd hfit => exact (hBad _ _ (hfdir.symm.trans hfd) hfit).elim
      | callVaBad hfd hv hcv =>
        -- selection sets `callsVa` from this call through a variadic prototype
        obtain ⟨fn, hfd', rfl⟩ := findDef_selFunc (hfdir.symm.trans hfd)
        have h := Cfg.Func.callsVa_of_call hlb hib ((hsigs _ _ hfd').va hv)
        rw [show ({ a with regs := ρs } : Act).fn = a.fn from rfl, hB.act.fn] at hcv
        rw [show (selFunc opt cb fa.fn).callsVa = fa.fn.callsVa from rfl, h] at hcv; cases hcv
      | @callExt _ _ _ _ _ _ _ _ hint hnone =>
        have := hExt (hfdir.symm.trans hnone) ((symOfRef_unit _ _).mpr hint)
          (hext (findDef_selNone (hfdir.symm.trans hnone))).2
        rwa [symOfRef_name] at this
  | indirect p =>
    simp only [Cfg.resolveCallee, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hres
    obtain ⟨v, hv, ⟨s', _⟩, hfind, rfl⟩ := hres
    have hpT : ∀ q ∈ p.temps, q ∈ funcTemps fa.fn := fun q hq =>
      hT q (by simp only [IR.Instr.temps, List.mem_append, Callee.temps]; exact .inl (.inr hq))
    have ht0 := toReg_ok (exprTile_on (opt := opt) (P := selUnits O gs) (R := rsv FL a stk) (m := m) hB.act.on hpT hv k)
    obtain ⟨⟨ip, rp, k₁⟩, ht⟩ : ∃ x, toReg (ET opt _ p k) = x := ⟨_, rfl⟩
    simp only [toRegT, ht] at ht0
    obtain ⟨ρ₁, he₁, hval, hf₁, hr₁, -⟩ := ht0
    obtain ⟨⟨ia, rs, k₂⟩, hsa⟩ : ∃ x, selArgs (ET opt) args k₁ = x := ⟨_, rfl⟩
    obtain ⟨ρs, he₂, hf₂, -, hh, -⟩ := selArgs_ok (P := selUnits O gs) (R := rsv FL a stk) (m := m) args
      (a := { a with regs := ρ₁ }) k₁ (hB.act.on.withRegs (hB.act.on.regs.frame hf₁)) hargsT hvs
    rw [hsa] at he₂ hf₂ hh
    have hA : ARel gs opt cb FL fa { a with regs := ρs } :=
      hB.act.withRegs ((hB.act.on.regs.frame hf₁).frame hf₂)
    have hab := abiArgs_eq hh
    have hres : Cfg.resolveCallee gs FL fa (.indirect p) = some s' := by
      simp only [Cfg.resolveCallee, hv, Option.bind_some, hfind, Option.map_some]
    obtain ⟨hInt, hFault, hBad, hExt⟩ := call_cases hgs hwf hB hA hres hvs hsigs hok hfdst hab
    have hrp : ρs rp = v := by
      have h1 := hr₁.stable hf₂
      simp only [opVal] at h1 hval
      rw [h1]
      have h2 : (ρ₁ rp).setWidth 64 = v := hval
      simpa using h2
    have hsym : symAt (selUnits O gs) FL (ρs rp).toNat = some s' := by
      rw [symAt_selUnits, hrp, hfind]; rfl
    have hsel : selInstr opt fa.fn.va (.call dst (.indirect p) sig args) k = (ip ++ ia ++ [.callInd rp rs (selDst sig.ret dst)], k₂) := by
      rw [selInstr_indirect, ht]; dsimp only; rw [hsa]
    refine .inr ⟨ρs, m, .callInd rp rs (selDst sig.ret dst) :: selRest opt cb fa.fn.va (selInstr opt fa.fn.va (.call dst (.indirect p) sig args) k).2 b fterm, ?_, ?_, ?_, ?_⟩
    · rw [hB.code]; simp [stut_op, selRest, selBody_cons, selInst_op, hsel]
    · rw [stut_op _ _ _ _ _ _ (fun _ h => by cases h) (fun _ h => by cases h), hsel, List.dropLast_concat]
      rw [execs_append he₁]; exact he₂
    · cases hfd : Mx.findDef (selUnits O gs) s' with
      | none =>
        obtain ⟨hu, hx⟩ := hext (findDef_selNone hfd)
        exact ⟨_, _, Step.callIndExt hsym hfd hu
          (declFits_select hx hh (by rw [evalList_types hvs]; simpa using hok))⟩
      | some q =>
        obtain ⟨u, fn'⟩ := q
        obtain ⟨fn, hfd', rfl⟩ := findDef_selFunc hfd
        obtain ⟨fr, hfr, -⟩ := hwf.frame u fn (findDef_mem hfd')
        have hfit : argsFit (selFunc (O u).1 (O u).2 fn).params (selFunc (O u).1 (O u).2 fn).pflt
            (namedArgs (selFunc (O u).1 (O u).2 fn).va (selFunc (O u).1 (O u).2 fn).params.length (abiArgs ρs rs)) = true := by
          rw [abi_named hab, selFunc_params, selFunc_pflt fn (fn_facts hgs (findDef_mem hfd')).1.sig]
          exact argsFit_of_types fn.paramTys 0
            (call_types hgs (findDef_mem hfd') (hsigs _ _ hfd') hok (evalList_types hvs))
        have hsp : ({ a with regs := ρs } : Act).sp = fa.sp := hA.sp
        rcases flat_int_or_fault hc hres hvs hfd' hfr with ⟨hlo, hwin, m', hent⟩ | hlt
        · obtain ⟨ρ, hin⟩ := argsIn_exists fn.paramTys 0
            (call_types hgs (findDef_mem hfd') (hsigs _ _ hfd') hok (evalList_types hvs))
          rw [← abi_named hab, ← selFunc_params] at hin
          rw [← abi_vaSize (opt := (O u).1) (cb := (O u).2) hab] at hwin
          rw [← abi_vaEntry (opt := (O u).1) (cb := (O u).2) hab, ← hsp] at hent
          rw [← hsp] at hlo
          exact ⟨_, _, Step.callIndInt hsym hfd hfr hfit hlo hwin hent (selEntry fn) hin⟩
        · rw [← abi_vaSize (opt := (O u).1) (cb := (O u).2) hab, ← hsp] at hlt
          exact ⟨_, _, Step.callIndFault hsym hfd hfr hfit hlt⟩
    · intro l' t' hs
      cases hs with
      | exec h => rw [exec_callInd_stuck] at h; cases h
      | execWrong _ h => rw [exec_callInd_stuck] at h; cases h
      | atomVol hh _ | atomVolWrong hh _ => simp [atomHit] at hh
      | vol h => simp [vexec] at h
      | volWrong h => simp [vexec] at h
      | dynFault h0 _ _ | dynWrong h0 _ => simp [Instr.dynSizeReg] at h0
      | callIndInt hsa' hfd hfr hfit hlo hwin hent hblk hin =>
        rw [hsym] at hsa'; cases hsa'
        exact hInt _ _ _ _ _ hfd hfr hlo hwin hent _ hblk hin
      | callIndFault hsa' hfd hfr hfit hlt =>
        rw [hsym] at hsa'; cases hsa'
        exact hFault _ _ _ hfd hfr hlt
      | callIndBad hsa' hfd hfit =>
        rw [hsym] at hsa'; cases hsa'
        exact (hBad _ _ hfd hfit).elim
      | callIndExt hsa' hnone hu _ =>
        rw [hsym] at hsa'; cases hsa'
        exact hExt hnone hu (hext (findDef_selNone hnone)).2
      | callIndWrong hw =>
        rcases hw with hw | ⟨sym, hsa', hnone, hu⟩ | ⟨sym, hsa', hnone, -, hfit⟩
        · rw [hsym] at hw; cases hw
        · rw [hsym] at hsa'; cases hsa'
          exact (hu (hext (findDef_selNone hnone)).1).elim
        · rw [hsym] at hsa'; cases hsa'
          obtain ⟨-, hx⟩ := hext (findDef_selNone hnone)
          rw [declFits_select hx hh (by rw [evalList_types hvs]; simpa using hok)] at hfit
          cases hfit

end

end VerifiedCC.Backend.X64.Select
