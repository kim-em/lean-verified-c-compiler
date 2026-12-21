/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.EmitLayout
import VerifiedCC.Proof.Emit.SymFields
import VerifiedCC.Proof.Emit.SecAlign

/-!
# `LayoutGaps.globalAlign`: every object of the units is aligned

An object a unit defines lies at a multiple of its alignment: its label
is at a multiple of `2 ^ Nat.log2 g.align` from its section's base
(`global_run`), that is `g.align` (`unitChecks`' `globalAlignOk`), which
divides the section's alignment (`secAlign_dvd`), a divisor of the
section's base (the statements' `BasesAligned`). A declaration of an
object some unit defines has an alignment dividing the definition's
(`IfaceMx.alignDiv`, C17 6.2.7p2); a foreign object's address is a
multiple of its declarations' alignment (`Open.declsFit`).
-/

namespace VerifiedCC.Proof.Emit

variable {prof : VerifiedCC.Target.Link.Profile}

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

variable {al : Mx.Func → Assignment}

/-- **A defined object's label is aligned** in the linked program. -/
theorem ourObj_aligned {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hal : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b →
      ∀ (k : Nat) (s : ObjSection) (base : Nat), o.sections[k]? = some s → b[k]? = some base → base % s.align = 0)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hwf : L.wfErrors = [])
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {g : Lc.Global} (hg : g ∈ un.globals)
    {items : Array LeanCFrontend.Ast.DataItem} (hi : g.init = some items)
    (hwin : g.common = true → g.name.internal = false →
      Link.preempted (compsOf objs bases foreign) u (symLabel (optsOf os u) g.name) = false) {a : Nat}
    (ha : symNat L (symLabel (optsOf os u) g.name) = some a) : 0 < g.align ∧ a % g.align = 0 := by
  obtain ⟨o, b, j, base, A, G, C, ho, hbu, hbj, -, hmem, -, -, hA, hsa⟩ := global_run he hl hb hbs hL hu hg hi hwin
  obtain ⟨o', ho', heo⟩ := objs_get os ms objs he hl u un hu
  rw [ho] at ho'; cases ho'
  have hpow := unitChecks_globals (emit_unitChecks heo) g hg items hi
  obtain ⟨s, hs, hsa'⟩ := Option.map_eq_some_iff.mp hsa
  have hbm := hal u o b ho hbu j s base hs hbj
  have hdv := secAlign_dvd hg hi
  rw [← hsa'] at hdv
  rw [labelRun_at hwf hmem rfl] at ha
  cases ha
  refine ⟨hpow.1, ?_⟩
  rw [← hpow.2]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans hdv (Nat.dvd_of_mod_eq_zero hbm)) (Nat.dvd_of_mod_eq_zero hA))

/-- The address of a defined object's symbol is its label's. -/
theorem ourObj_symAddr {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {L : Link.Linked}
    {st : Link.Linked.Stack} {F : Open.Iface}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {g : Lc.Global} (hg : g ∈ un.globals)
    {items : Array LeanCFrontend.Ast.DataItem} (hi : g.init = some items) :
    (Emit.layout L objs st F).symAddr (Cfg.symOfRef u g.name) = symNat L (symLabel (optsOf os u) g.name) := by
  rw [layout_symAddr, symName_of he hl hu g.name (fun _ o ho => by
    obtain ⟨o', ho', heo⟩ := objs_get os ms objs he hl u un hu
    rw [ho] at ho'; cases ho'; exact global_label_mem heo hg hi), Option.bind_some]

/-- **`LayoutGaps.globalAlign`**: every object of the units, at its
address, is aligned. -/
theorem globalAlign_of {os : List Opts} {gs : List Cfg.Unit} {O : Nat → List Rules.Rule} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked} {st : Link.Linked.Stack}
    {F : Open.Iface} {s₀ : MachineState}
    (he : (os.zip ((Select.selUnits O gs).map prepare)).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ((Select.selUnits O gs).map prepare).length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hal : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b →
      ∀ (k : Nat) (s : ObjSection) (base : Nat), o.sections[k]? = some s → b[k]? = some base → base % s.align = 0)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ((Select.selUnits O gs).map prepare) F) :
    ∀ u g x, gs[u]? = some g → x ∈ g.globals → ∀ a,
      (Emit.layout L objs st F).symAddr (Cfg.symOfRef u x.name) = some a → 0 < x.align ∧ a % x.align = 0 := by
  intro u g x hg hx a ha
  have hwf := hld.link.wf
  have hu : ((Select.selUnits O gs).map prepare)[u]? = some (prepare (selectWith (O u) g)) := by
    simp [Select.selUnits, hg]
  have hx' : x ∈ (prepare (selectWith (O u) g)).globals := by simpa [selectWith] using hx
  -- A kept definition `y` (unit `u'`) of `x`'s symbol.
  have viaKept : ∀ u' un' (y : Lc.Global) items, ((Select.selUnits O gs).map prepare)[u']? = some un' → y ∈ un'.globals →
      y.init = some items → (y.common = true → y.name.internal = false →
        Link.preempted (compsOf objs bases foreign) u' (symLabel (optsOf os u') y.name) = false) →
      Cfg.symOfRef u x.name = Cfg.symOfRef u' y.name → 0 < x.align ∧ a % x.align = 0 := by
    intro u' un' y items hu' hy hi hw hsym
    rw [hsym, ourObj_symAddr he hl hu' hy hi] at ha
    have h1 := ourObj_aligned he hl hb hbs hal hL hwf hu' hy hi hw ha
    have h2 := hI.alignDiv u u' _ un' x y hu hu' hx' hy hsym (by simp [hi])
    exact ⟨h2.1, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h2.2 (Nat.dvd_of_mod_eq_zero h1.2))⟩
  -- A definition `y` of it: kept, or a common object that loses to a kept one (`common_winner`).
  have viaDef : ∀ u' un' (y : Lc.Global) items, ((Select.selUnits O gs).map prepare)[u']? = some un' → y ∈ un'.globals →
      y.init = some items → Cfg.symOfRef u x.name = Cfg.symOfRef u' y.name → 0 < x.align ∧ a % x.align = 0 := by
    intro u' un' y items hu' hy hi hsym
    by_cases hw : y.common = true → y.name.internal = false →
        Link.preempted (compsOf objs bases foreign) u' (symLabel (optsOf os u') y.name) = false
    · exact viaKept u' un' y items hu' hy hi hw hsym
    · have hc : y.common = true := Classical.byContradiction fun h => hw fun h' => absurd h' h
      have hint : y.name.internal = false := Classical.byContradiction fun h => hw fun _ h' => absurd h' h
      obtain ⟨u'', un'', y', items', hu'', hy', hi', hn, -, hwin, -⟩ := common_winner he hl hb hf hL hI hu' hy hi hc hint
      exact viaKept u'' un'' y' items' hu'' hy' hi' (fun _ _ => hwin) (hsym.trans (by simp [Cfg.symOfRef, hn, hint]))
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
