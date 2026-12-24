/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.EmitLayout
import VerifiedCC.Proof.Emit.SymFields
import VerifiedCC.Proof.Emit.SecAlign

/-!
# `LayoutGaps.globalAlign`: every object of the units is aligned

An object a unit stores (`stored`) lies at a multiple of its alignment: its label
is at a multiple of `2 ^ Nat.log2 g.align` from its section's base
(`global_run`), that is `g.align` (`unitChecks`' `globalAlignOk`), which
divides the section's alignment (`secAlign_dvd`), a divisor of the
section's base (the statements' `BasesAligned`). A common (`isComm`)
is at the preempting definition, a stored object (whose alignment a
declaration's divides, `IfaceMx.alignDiv`: the model's rule over
effective alignments, against the resolved definition; C17 6.7.5p8
separately asks declarations that specify an alignment to specify
equivalent ones), or a foreign
object of `F` (each declaration of the name has its own row,
`CommEnv.env`, which the loader checks, `Open.declsFit`); or, with
neither, at its storage's base, a multiple of the common's alignment
(`LinkOut.commonRes`), which every declaration's divides
(`CommEnv.storageAlign`). A declaration of an object some unit stores
has an alignment dividing the definition's (`IfaceMx.alignDiv`); a
foreign object's address is a multiple of its declarations' alignment
(`Open.declsFit`).
-/

namespace VerifiedCC.Proof.Emit

variable {prof : VerifiedCC.Target.Link.Profile}

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

variable {al : Mx.Func → Assignment}

/-- **A stored object's (`stored`) label is aligned** in the linked program. -/
theorem ourObj_aligned {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hal : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b →
      ∀ (k : Nat) (s : ObjSection) (base : Nat), o.sections[k]? = some s → b[k]? = some base → base % s.align = 0)
    (hL : LinkOut (compsOf objs bases foreign) L) (hwf : L.wfErrors = [])
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {g : Lc.Global} (hg : g ∈ un.globals)
    {items : Array LeanCFrontend.Ast.DataItem} (hi : stored g = some items) {a : Nat}
    (ha : symNat L (symLabel (optsOf os u) g.name) = some a) : 0 < g.align ∧ a % g.align = 0 := by
  obtain ⟨o, b, j, base, A, G, C, ho, hbu, hbj, -, hmem, -, -, hA, hsa⟩ := global_run he hl hb hbs hL hu hg hi
  obtain ⟨o', ho', heo⟩ := objs_get os ms objs he hl u un hu
  rw [ho] at ho'; cases ho'
  have hpow := unitChecks_globals (emit_unitChecks heo) g hg items (stored_some hi).1
  obtain ⟨s, hs, hsa'⟩ := Option.map_eq_some_iff.mp hsa
  have hbm := hal u o b ho hbu j s base hs hbj
  have hdv := secAlign_dvd hg hi
  rw [← hsa'] at hdv
  rw [labelRun_at hwf hmem rfl] at ha
  cases ha
  refine ⟨hpow.1, ?_⟩
  rw [← hpow.2]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans hdv (Nat.dvd_of_mod_eq_zero hbm)) (Nat.dvd_of_mod_eq_zero hA))

/-- The address of a stored object's (`stored`) symbol is its label's. -/
theorem ourObj_symAddr {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {L : Link.Linked}
    {st : Link.Linked.Stack} {F : Open.Iface}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {g : Lc.Global} (hg : g ∈ un.globals)
    {items : Array LeanCFrontend.Ast.DataItem} (hi : stored g = some items) :
    (Emit.layout L objs st F).symAddr (Cfg.symOfRef u g.name) = symNat L (symLabel (optsOf os u) g.name) := by
  rw [layout_symAddr, symName_of he hl hu g.name (fun _ o ho => by
    obtain ⟨o', ho', heo⟩ := objs_get os ms objs he hl u un hu
    rw [ho] at ho'; cases ho'; exact global_label_mem heo hg hi), Option.bind_some]

/-- **`LayoutGaps.globalAlign`**: every object of the units, at its
address, is aligned. -/
theorem globalAlign_of {os : List Opts} {gs : List Cfg.Unit} {O : Nat → List Rules.Rule × Bool} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked} {st : Link.Linked.Stack}
    {F : Open.Iface} {s₀ : MachineState}
    (he : (os.zip ((Select.selUnits O gs).map prepare)).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ((Select.selUnits O gs).map prepare).length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hal : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b →
      ∀ (k : Nat) (s : ObjSection) (base : Nat), o.sections[k]? = some s → b[k]? = some base → base % s.align = 0)
    (hL : LinkOut (compsOf objs bases foreign) L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ((Select.selUnits O gs).map prepare) F) (hce : CommEnv ((Select.selUnits O gs).map prepare) foreign F) :
    ∀ u g x, gs[u]? = some g → x ∈ g.globals → ∀ a,
      (Emit.layout L objs st F).symAddr (Cfg.symOfRef u x.name) = some a → 0 < x.align ∧ a % x.align = 0 := by
  intro u g x hg hx a ha
  have hwf := hld.link.wf
  have hu : ((Select.selUnits O gs).map prepare)[u]? = some (prepare (selectWith (O u).1 (O u).2 g)) := by
    simp [Select.selUnits, hg]
  have hx' : x ∈ (prepare (selectWith (O u).1 (O u).2 g)).globals := by simpa [selectWith] using hx
  -- A stored definition `y` (unit `u'`) of `x`'s symbol.
  have viaStored : ∀ u' un' (y : Lc.Global) items, ((Select.selUnits O gs).map prepare)[u']? = some un' →
      y ∈ un'.globals → stored y = some items → Cfg.symOfRef u x.name = Cfg.symOfRef u' y.name →
      0 < x.align ∧ a % x.align = 0 := by
    intro u' un' y items hu' hy hs hsym
    have hnc : isComm y = false := by
      cases hc : isComm y with
      | false => rfl
      | true => simp [stored, hc] at hs
    have hi : y.init.isSome := by rw [← stored_of_not_comm hnc, hs]; rfl
    rw [hsym, ourObj_symAddr he hl hu' hy hs] at ha
    have h1 := ourObj_aligned he hl hb hbs hal hL hwf hu' hy hs ha
    have h2 := hI.alignDiv u u' _ un' x y hu hu' hx' hy hsym hi hnc
    exact ⟨h2.1, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h2.2 (Nat.dvd_of_mod_eq_zero h1.2))⟩
  -- A definition `y` (unit `u'`) of `x`'s symbol: stored, or a common.
  have viaDef : ∀ u' un' (y : Lc.Global) items, ((Select.selUnits O gs).map prepare)[u']? = some un' → y ∈ un'.globals →
      y.init = some items → Cfg.symOfRef u x.name = Cfg.symOfRef u' y.name → 0 < x.align ∧ a % x.align = 0 := by
    intro u' un' y items hu' hy hi hsym
    cases hc : isComm y with
    | false => exact viaStored u' un' y items hu' hy ((stored_of_not_comm hc).trans hi) hsym
    | true =>
      have hyi := isComm_external hc
      have hxi : x.name.internal = false := by
        cases h' : x.name.internal
        · rfl
        · simp [Cfg.symOfRef, h', hyi] at hsym
      have hnm : x.name.name = y.name.name := by
        have := congrArg C.Sym.name hsym
        simpa [Cfg.symOfRef, hxi, hyi] using this
      obtain ⟨a', ha', -, hk⟩ := comm_class (st := st) he hl hb hbs hL hld hI hce hu' hy hc
      rw [hsym, ha'] at ha; cases ha
      rcases hk with ⟨u'', un'', y', items', hu'', hy', hs', hsym'⟩ | ⟨hfr, -⟩ | ⟨hal', -, hnf, hno⟩
      · exact viaStored u'' un'' y' items' hu'' hy' hs' (hsym.trans hsym')
      · -- the environment's object: `x`'s own row, which the loader checks
        have hm := hce.env u _ x hu hx' hxi ⟨u', un', y, hu', hy, hc, hnm.symm⟩ (by rw [hnm]; exact hfr)
        have hsu : (Cfg.symOfRef u x.name).unit = none := by simp [Cfg.symOfRef, hxi]
        have hsn : (Cfg.symOfRef u x.name).name = x.name.name := by simp [Cfg.symOfRef, hxi]
        obtain ⟨h0, a'', ha'', hal''⟩ := declObj_placed hld.declsFit hm
        rw [← hsym, symAddr_ext hsu, hsn, ha''] at ha'
        cases ha'
        exact ⟨h0, hal''.1⟩
      · -- common storage: its alignment, a multiple of every declaration's
        have h2 := hce.storageAlign u u' _ un' x y hu hu' hx' hy hc hsym hnf hno
        exact ⟨h2.1, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h2.2 (Nat.dvd_of_mod_eq_zero hal'))⟩
  cases hi : x.init with
  | some items => exact viaDef u _ x items hu hx' hi rfl
  | none =>
    cases hint : x.name.internal with
    | true =>
      obtain ⟨y', hy', hn', hi'⟩ := hI.objLocalDef u _ x hu hx' hint
      obtain ⟨items', hi'⟩ := Option.isSome_iff_exists.mp hi'
      exact viaDef u _ y' items' hu hy' hi' (by rw [hn'])
    | false =>
      by_cases hex : ∃ (u' : Nat) (un' : Mx.Unit) (y' : Lc.Global), ((Select.selUnits O gs).map prepare)[u']? = some un' ∧
          y' ∈ un'.globals ∧ y'.name = x.name ∧ y'.init.isSome
      · obtain ⟨u', un', y', hu', hy', hn', hi'⟩ := hex
        obtain ⟨items', hi'⟩ := Option.isSome_iff_exists.mp hi'
        exact viaDef u' un' y' items' hu' hy' hi' (by simp [Cfg.symOfRef, hn', hint])
      · have hm := hI.objDecl u _ x hu hx' hi hint (fun u' un' y' hu' hy' hn' => by
          cases h' : y'.init with
          | none => rfl
          | some _ => exact absurd ⟨u', un', y', hu', hy', hn', by simp [h']⟩ hex)
        have hsu : (Cfg.symOfRef u x.name).unit = none := by simp [Cfg.symOfRef, hint]
        have hsn : (Cfg.symOfRef u x.name).name = x.name.name := by simp [Cfg.symOfRef, hint]
        obtain ⟨h0, a', ha', hal'⟩ := declObj_placed hld.declsFit hm
        rw [symAddr_ext hsu, hsn, ha'] at ha
        cases ha
        exact ⟨h0, hal'.1⟩

end VerifiedCC.Proof.Emit
