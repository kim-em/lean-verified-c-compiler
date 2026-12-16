/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimEnv

/-!
# Entries and continuations

* **The prologue** (`seq_grow`, `seq_params`, `entry_reach`): from the
  function's label after a call in or a call (`EntryAt`), the stack grows
  by the frame (`grow`, its probes reading mapped stack bytes, as the frame
  fits), the parameters are stored into their homes, and `jumpTo` reaches
  the entry block's first body position (`BodyAt`).
* **The result's store** (`cont_reach`): just after a call's `call`
  instruction (`ContAt`), `callRet` stores the result into its home and
  reaches the next body position.
* **`EntryCont`** (`entryCont_of_body`): both runs keep the source state,
  so the body position's simulation (`BodySim`) gives the start's
  (`evI_of_oreach`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-! ## Growing the stack -/

section Grow

variable {I : Image} {F : Fault → Prop}

theorem readBytes_one_of {m : DataMem} {x : Nat} (h : (byte m x).isSome) :
    ∃ bs, readBytes (byte m) x 1 = some bs := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  exact ⟨[b], by simp [readBytes, hb]⟩

section W
variable [Kraken.Labels] [SymbolResolver] {I : Image} {F : Fault → Prop} {Q : MachineState → Prop} {s : MachineData}
  {p : Std.Rco Int64} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- `sub rsp, n` (any resolver). -/
theorem wp_subRsp' {n : Nat} (hp : I.canExec p)
    (hn : ∀ d, RegRes s (s.regs.set64 .rsp (s.regs.get64 .rsp - BitVec.ofNat 64 n)) d → WpF I s.dmem F Q (next d)) :
    WpF I s.dmem F Q (Directive.interp (i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat n))))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, Reg.interp, ConstExpr.interp!]
  refine ⟨hp, hn _ ?_⟩
  simp [RegRes, MachineData.setReg, Reg64s.set, Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]

/-- The stack probe (any resolver). -/
theorem wp_probe' (hp : I.canExec p) {bs : List (BitVec 8)}
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp).toNat 1 = some bs)
    (hn : ∀ st, WpF I s.dmem F Q (next { s with status := st })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W8) (.cmp (.mem (Ad .rsp 0)) (.imm (.int64 0)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.set, MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _, addr_ofNat]
  refine (wp_read _ _ ?_ _).mpr ?_
  · exact (readBytes_ofNat hr (by decide)).symm ▸ rfl
  simp only [Width.bytes, Nat.add_zero, loadInt_some hr]
  exact hn _

end W

/-- `growStep k`: `rsp` decreases by `k`, the probe reads a mapped byte. -/
theorem seq_growStep {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {k : Nat}
    (hS : Spans I pc (sized (growStep k)))
    (hm : (byte s.dmem (s.regs.get64 .rsp - BitVec.ofNat 64 k).toNat).isSome)
    (hQ : ∀ d, RegEffect s d [.rsp] → d.regs.get64 .rsp = s.regs.get64 .rsp - BitVec.ofNat 64 k → Q d) :
    SeqWp I F Q pc (sized (growStep k)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  have hr : (r64 .rsp : Reg .W64) = Reg.rsp := rfl
  rw [growStep, hr] at hS ⊢
  refine SeqWp.head ?_
  refine wp_subRsp' (n := k) hS.head fun d hd => ?_
  refine ⟨rfl, ?_⟩
  obtain ⟨hdr, hdm, hdf⟩ := hd
  have hrsp : d.regs.get64 .rsp = s.regs.get64 .rsp - BitVec.ofNat 64 k := by rw [hdr, get64_set64_same]
  obtain ⟨bs, hbs⟩ := readBytes_one_of (m := d.dmem) (x := (d.regs.get64 .rsp).toNat) (by rw [hdm, hrsp]; exact hm)
  have hS2 := hS.tail
  rw [show atReg .rsp 0 = Ad .rsp 0 from atReg_eq .rsp 0] at hS2 ⊢
  refine SeqWp.one (wp_probe' hS2.head hbs fun st => ⟨rfl, hQ _ ?_ ?_⟩)
  · exact ⟨fun r hr => by
      show ({ d with status := st }).regs.get64 r = _
      simp only; rw [hdr, get64_set64_other _ (by simpa using hr)], hdm, hdf⟩
  · exact hrsp

theorem bv_sub_toNat {R : BitVec 64} {k : Nat} (h : k ≤ R.toNat) : (R - BitVec.ofNat 64 k).toNat = R.toNat - k := by
  have hk : k < 2 ^ 64 := Nat.lt_of_le_of_lt h R.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; omega

/-- **`grow n`**: `rsp` decreases by `n`, every probe reading a mapped
byte of `[rsp - n, rsp)`. -/
theorem seq_grow : ∀ (n : Nat) {Q : MachineData → Prop} {pc : Int64} {s : MachineData},
    Spans I pc (sized (grow n)) → n ≤ (s.regs.get64 .rsp).toNat →
    (∀ x, (s.regs.get64 .rsp).toNat - n ≤ x → x < (s.regs.get64 .rsp).toNat → (byte s.dmem x).isSome) →
    (∀ d, RegEffect s d [.rsp] → d.regs.get64 .rsp = s.regs.get64 .rsp - BitVec.ofNat 64 n → Q d) →
    SeqWp I F Q pc (sized (grow n)) s
  | n, Q, pc, s, hS, hn, hm, hQ => by
    rw [grow] at hS ⊢
    split
    · rename_i hle
      simp only [hle, dite_true] at hS
      split
      · rename_i h0
        subst h0
        exact SeqWp.nil (hQ s RegEffect.rfl' (by simp))
      · rename_i h0
        simp only [h0, ite_false] at hS
        refine seq_growStep hS (hm _ (by rw [bv_sub_toNat hn]; exact Nat.le_refl _) (by rw [bv_sub_toNat hn]; omega)) hQ
    · rename_i hle
      simp only [hle, dite_false] at hS
      have hg : guardSize ≤ (s.regs.get64 .rsp).toNat := by omega
      refine SeqWp.append' (seq_growStep (Spans.split hS).1
        (hm _ (by rw [bv_sub_toNat hg]; omega) (by rw [bv_sub_toNat hg]; unfold guardSize; omega)) fun d hd hdr => ?_)
      refine seq_grow (n - guardSize) (Spans.split hS).2 (by rw [hdr, bv_sub_toNat hg]; omega)
        (fun x h1 h2 => by rw [hd.dmem]; rw [hdr, bv_sub_toNat hg] at h1 h2; exact hm x (by omega) (by omega))
        fun e he her => hQ e ?_ ?_
      · exact RegEffect.comp hd he (by simp) (by simp)
      · rw [her, hdr, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_sub_cancel' (Nat.le_of_lt (Nat.lt_of_not_le hle))]
termination_by n => n
decreasing_by unfold guardSize at *; omega


/-! ## The parameters into their homes -/

/-- One parameter's move: `rax := r`, zero-extended, into `v`'s home. -/
def paramMove (c : FCtx) (q : (Bits × Mx.VReg) × Reg64) : Code :=
  movReg .rax q.2 :: zext q.1.1 .rax ++ c.stV q.1.2 .rax

theorem prologue_eq (c : FCtx) (params : List (Bits × Mx.VReg)) :
    prologue c params = grow (c.fr.size - 8) ++ c.fr.saves.flatMap (fun (r, o) => stRsp (c.fr.rspOff o) r) ++
      (params.zip argRegs).flatMap (paramMove c) := by
  unfold prologue paramMove; rfl

/-- **One parameter's move** (a spill home `k`): the home's slot gets the
zero-extended register; only `rax` and `r11` change. -/
theorem seq_paramMove {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx}
    {q : (Bits × Mx.VReg) × Reg64} {k : Nat} (hk : c.a.loc q.1.2 = .spill k)
    (hS : Spans I pc (sized (paramMove c q))) (hr : q.2 ≠ .rsp)
    (hfr : FrameOk I s c.fr) (hoff : c.fr.spillOff k + 8 ≤ c.fr.size)
    (hQ : ∀ e, e.df = s.df → RegsKeep s e [.rax, .r11] →
      e.dmem = Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + c.fr.spillOff k)) 8
        (Val.zext q.1.1 (s.regs.get64 q.2)).toInt → Q e) :
    SeqWp I F Q pc (sized (paramMove c q)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  unfold paramMove at hS ⊢
  refine SeqWp.head (wp_mov64 hS.head ⟨rfl, ?_⟩)
  have hS' := hS.tail
  generalize hs1 : { s with regs := s.regs.set64 .rax (s.regs.get64 q.2) } = s1
  have h1rsp : s1.regs.get64 .rsp = s.regs.get64 .rsp := by rw [← hs1]; simp
  have h1rax : s1.regs.get64 .rax = s.regs.get64 q.2 := by rw [← hs1]; simp
  have h1k : RegsKeep s s1 [.rax] := by
    rw [← hs1]; intro r hr'; exact get64_set64_other _ (by simpa using hr') _
  have h1m : s1.dmem = s.dmem := by rw [← hs1]
  have h1df : s1.df = s.df := by rw [← hs1]
  refine seq_then (P := fun d => RegEffect s1 d [.rax] ∧ d.regs.get64 .rax = Val.zext q.1.1 (s.regs.get64 q.2)) hS'
    (fun hS1 hK => seq_zext hS1 fun d hd hdv => hK d ⟨hd, by rw [hdv, h1rax]⟩) fun d ⟨hd, hdv⟩ hS2 => ?_
  have hdrsp : d.regs.get64 .rsp = s.regs.get64 .rsp := by rw [hd.regs .rsp (by simp), h1rsp]
  have hfr' : FrameOk I d c.fr := hfr.keep hdrsp (fun a ha => by rw [hd.dmem, h1m]; exact ha)
  refine seq_stV hS2 (by decide) (fun k' hk' => ?_) fun e he => ?_
  · rw [hk] at hk'; cases hk'; exact hfr'.slot hoff
  · obtain ⟨hedf, he'⟩ := he
    rw [hk] at he'
    obtain ⟨hek, hem⟩ := he'
    refine hQ e (by rw [hedf, hd.df, h1df]) (fun r hr' => ?_) ?_
    · have h1 : r ≠ .rax := fun h => hr' (by simp [h])
      have h2 : r ≠ .r11 := fun h => hr' (by simp [h])
      rw [hek r (by simpa using h2), hd.regs r (by simpa using h1), h1k r (by simpa using h1)]
    · rw [hem, hdrsp, hdv, hd.dmem, h1m]

theorem byte_storeInt8_isSome' (m : DataMem) {A : Nat} (x : BitVec 64) (hA : A + 8 ≤ 2 ^ 64) {a : Nat}
    (h : (byte m a).isSome) : (byte (Mem.storeInt m (BitVec.ofNat 64 A) 8 x.toInt) a).isSome :=
  byte_storeInt8_isSome m x hA h

/-- **The parameter moves**: each parameter's slot gets its zero-extended
argument register, every other byte is kept, only `rax` and `r11` change. -/
theorem seq_params {c : FCtx} (hc : ∀ v, c.a.loc v = .spill v.id) :
    ∀ (ps : List ((Bits × Mx.VReg) × Reg64)) {Q : MachineData → Prop} {pc : Int64} {s : MachineData},
    Spans I pc (sized (ps.flatMap (paramMove c))) →
    (∀ q ∈ ps, q.2 ≠ .rax ∧ q.2 ≠ .r11 ∧ q.2 ≠ .rsp) →
    FrameOk I s c.fr → (∀ q ∈ ps, c.fr.spillOff q.1.2.id + 8 ≤ c.fr.size) →
    ps.Pairwise (fun q q' => c.fr.spillOff q.1.2.id + 8 ≤ c.fr.spillOff q'.1.2.id ∨
      c.fr.spillOff q'.1.2.id + 8 ≤ c.fr.spillOff q.1.2.id) →
    (∀ d, d.df = s.df → RegsKeep s d [.rax, .r11] →
      (∀ x, (∀ q ∈ ps, ¬ ((s.regs.get64 .rsp).toNat + c.fr.spillOff q.1.2.id ≤ x ∧
        x < (s.regs.get64 .rsp).toNat + c.fr.spillOff q.1.2.id + 8)) → byte d.dmem x = byte s.dmem x) →
      (∀ q ∈ ps, load64 d.dmem ((s.regs.get64 .rsp).toNat + c.fr.spillOff q.1.2.id) =
        some (Val.zext q.1.1 (s.regs.get64 q.2))) → Q d) →
    SeqWp I F Q pc (sized (ps.flatMap (paramMove c))) s
  | [], Q, pc, s, _, _, _, _, _, hQ => SeqWp.nil (hQ s rfl (RegsKeep.refl _ _) (fun _ _ => rfl) (by simp))
  | q :: ps, Q, pc, s, hS, hr, hfr, hoff, hpw, hQ => by
    rw [List.flatMap_cons] at hS ⊢
    have hA : (s.regs.get64 .rsp).toNat + c.fr.spillOff q.1.2.id + 8 ≤ 2 ^ 64 := by
      have := hfr.1; have := hoff q (by simp); omega
    refine seq_then (P := fun e => e.df = s.df ∧ RegsKeep s e [.rax, .r11] ∧
      e.dmem = Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + c.fr.spillOff q.1.2.id)) 8
        (Val.zext q.1.1 (s.regs.get64 q.2)).toInt) hS
      (fun hS1 hK => seq_paramMove (hc _) hS1 (hr q (by simp)).2.2 hfr (hoff q (by simp))
        fun e h1 h2 h3 => hK e ⟨h1, h2, h3⟩) fun e ⟨hedf, hek, hem⟩ hS2 => ?_
    have hersp : e.regs.get64 .rsp = s.regs.get64 .rsp := hek .rsp (by simp)
    have hfr' : FrameOk I e c.fr := hfr.keep hersp fun a ha => by rw [hem]; exact byte_storeInt8_isSome' _ _ hA ha
    have hpw' := List.pairwise_cons.mp hpw
    refine seq_params hc ps hS2 (fun q' hq' => hr q' (by simp [hq'])) hfr' (fun q' hq' => hoff q' (by simp [hq']))
      hpw'.2 fun d hddf hdk hdb hdl => hQ d (by rw [hddf, hedf]) (hek.trans hdk) (fun x hx => ?_) ?_
    · rw [hersp] at hdb
      rw [hdb x (fun q' hq' => hx q' (by simp [hq'])), hem]
      exact byte_storeInt8_out _ _ hA (by have := hx q (by simp); omega)
    · intro q' hq'
      rw [hersp] at hdl hdb
      rcases List.mem_cons.mp hq' with rfl | hq'
      · rw [load64_congr (m' := e.dmem) (fun i hi => hdb _ (fun q'' hq'' => by
          have := hpw'.1 q'' hq''; omega)), hem]
        exact load64_storeInt_same _ _ hA
      · have := hr q' (by simp [hq'])
        rw [hdl q' hq', hek q'.2 (by simp [this.1, this.2.1])]


/-! ## The code at a function's label -/

/-- A function's whole code is runnable at its entry index, under any
boundary whose innermost call in returns to foreign code. -/
theorem placed_func_run {E : ECtx} (hP : Placed E) {u fi : Nat} {un : Mx.Unit} {f : Mx.Func}
    {ctl : List Open.Ctl} (hu : E.P[u]? = some un) (hf : un.funcs[fi]? = some f) (henv : EnvForeign E.I ctl) :
    ORunnable E.I ctl (E.pl.entry u fi) (sized (emitFunc (E.opts u) fi f (spillAll f))) := by
  intro m c hm hc
  by_cases hz : c.size = 0
  · exact .inr hz
  · refine .inl ?_
    rcases hP.kinds u un fi f hu hf m c hc with ⟨i, hdc⟩ | hz'
    · obtain ⟨hat, hext, hfor⟩ := hP.plain u un fi f hu hf m c hc i hdc
      refine ⟨i, hdc, hat, ?_, hP.noVol⟩
      rintro (⟨g, sig, hg, ha⟩ | ⟨sv, ra, w, ctl', rfl, hra⟩)
      · exact hext g sig hg ha
      · exact instr_ne_foreignRet hat hfor (henv sv ra w ctl' rfl) hra
    · exact absurd hz' hz

theorem allI_growStep (k : Nat) : AllI (growStep k) := AllI.two _ _

theorem allI_grow : ∀ n, AllI (grow n)
  | n => by
    rw [grow]
    split
    · split
      · exact AllI.nil
      · exact allI_growStep _
    · exact (allI_growStep _).append (allI_grow _)
termination_by n => n
decreasing_by unfold guardSize at *; omega

theorem allI_paramMove (c : FCtx) (q : (Bits × Mx.VReg) × Reg64) : AllI (paramMove c q) := by
  unfold paramMove
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact ⟨_, rfl⟩
  · exact ((allI_zext _ _).append (allI_stV _ _ _)) d hd

theorem allI_jumpTo (l : Kraken.Label) : AllI (jumpTo l) := by
  rw [jumpTo_eq]; exact AllI.two _ _

end Grow

/-! ## The prologue's run -/

/-- The functions' parameters are distinct registers (`Mx.Func.Ok`'s
`params`), at most six (the argument registers; `Bounds`). A hypothesis
until `Mx.Ok` of the units is a premise. -/
def ParamsFit (E : ECtx) : Prop :=
  ∀ (u : Nat) (un : Mx.Unit) (f : Mx.Func), E.P[u]? = some un → f ∈ un.funcs →
    (f.params.map (·.2)).Nodup ∧ f.params.length ≤ Backend.X64.argRegs.length

theorem pairwise_zip_fst {α β : Type} {R : α → α → Prop} :
    ∀ (l : List α) (l' : List β), l.Pairwise R → (l.zip l').Pairwise (fun p q => R p.1 q.1)
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: l, y :: l', h => by
    rw [List.pairwise_cons] at h
    rw [List.zip_cons_cons, List.pairwise_cons]
    exact ⟨fun q hq => h.1 q.1 (List.of_mem_zip hq).1, pairwise_zip_fst l l' h.2⟩

theorem argRegs_ne {r : Reg64} (h : r ∈ Backend.X64.argRegs) : r ≠ .rax ∧ r ≠ .r11 ∧ r ≠ .rsp := by
  simp only [Backend.X64.argRegs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem argRegs_allocatable {r : Reg64} (h : r ∈ allocatable) : r ≠ .rax ∧ r ≠ .r11 ∧ r ≠ .rsp := by
  simp only [allocatable, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem mem_zip_of_idx {α β : Type} {l : List α} {l' : List β} {j : Nat} {x : α} {y : β}
    (h1 : l[j]? = some x) (h2 : l'[j]? = some y) : (x, y) ∈ l.zip l' := by
  have : (l.zip l')[j]? = some (x, y) := by rw [List.getElem?_zip_eq_some]; exact ⟨h1, h2⟩
  exact List.mem_of_getElem? this

theorem idx_of_mem_le {α β : Type} {l : List α} {l' : List β} (hl : l.length ≤ l'.length) {x : α}
    (h : x ∈ l) : ∃ (j : Nat) (y : β), l[j]? = some x ∧ l'[j]? = some y := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  have hjl : j < l.length := by
    rcases Nat.lt_or_ge j l.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hj; cases hj
  exact ⟨j, l'[j], hj, List.getElem?_eq_getElem (by omega)⟩

theorem addrOf_placed {I : Image} :
    ∀ {j : Nat} {code : List (Kraken.Sized Directive)}, PlacedAt I j code →
      I.exe.addrOf j + .ofNat (codeSize code) = I.exe.addrOf (j + code.length)
  | j, [], _ => by simp [codeSize]
  | j, c :: cs, hP => by
    obtain ⟨hc, hP'⟩ := hP.cons
    have ih := addrOf_placed hP'
    rw [← addrOf_succ_eq hc] at ih
    rw [show j + (c :: cs).length = j + 1 + cs.length by simp; omega, ← ih]
    simp only [codeSize, List.map_cons, List.sum_cons, int64_ofNat_add, Int64.add_assoc]

/-- What the prologue's straight-line part leaves, from `s` (`rsp` at
`a.sp`, the parameters' slots holding their arguments). -/
def ProPost (a : Mx.Act) (s d : MachineData) : Prop :=
  d.df = s.df ∧ RegsKeep s d [.rsp, .rax, .r11] ∧ (d.regs.get64 .rsp).toNat = a.sp ∧
    (∀ x, (∀ q ∈ a.fn.params.zip Backend.X64.argRegs, ¬ (a.sp + (fctx a).fr.spillOff q.1.2.id ≤ x ∧
      x < a.sp + (fctx a).fr.spillOff q.1.2.id + 8)) → byte d.dmem x = byte s.dmem x) ∧
    (∀ q ∈ a.fn.params.zip Backend.X64.argRegs, load64 d.dmem (a.sp + (fctx a).fr.spillOff q.1.2.id) =
      some (Val.zext q.1.1 (s.regs.get64 q.2)))

/-- The spill slot of a virtual register of the activation's function
lies in the frame below the return address. -/
theorem slot_facts {a : Mx.Act} {v : Mx.VReg} (hv : v ∈ a.fn.vregs) :
    (fctx a).fr.spillOff v.id + 8 ≤ (fctx a).fr.size ∧
      8 ≤ (fctx a).fr.size - ((fctx a).fr.spillOff v.id + 8) := by
  have hlt : v.id < (Frame.ofFunc a.fn (spillAll a.fn)).spills := spill_lt (a := spillAll a.fn) hv rfl
  have h1 := spillOff_add8 (a := spillAll a.fn) hlt
  have h2 := spill_below_ret (f := a.fn) (a := spillAll a.fn) v.id
  have h3 := spill_in (a := spillAll a.fn) hlt
  refine ⟨h1, ?_⟩
  show 8 ≤ (Frame.ofFunc a.fn (spillAll a.fn)).size - ((Frame.ofFunc a.fn (spillAll a.fn)).spillOff v.id + 8)
  rw [spillOff_eq]; omega

theorem slot_disj {a : Mx.Act} {v v' : Mx.VReg} (hv : v ∈ a.fn.vregs) (hv' : v' ∈ a.fn.vregs) (hne : v ≠ v') :
    (fctx a).fr.spillOff v.id + 8 ≤ (fctx a).fr.spillOff v'.id ∨
      (fctx a).fr.spillOff v'.id + 8 ≤ (fctx a).fr.spillOff v.id := by
  have hid : v.id ≠ v'.id := fun h => hne (by cases v; cases v'; simp_all)
  have h1 := slot_facts hv; have h2 := slot_facts hv'
  show (Frame.ofFunc a.fn (spillAll a.fn)).spillOff v.id + 8 ≤ (Frame.ofFunc a.fn (spillAll a.fn)).spillOff v'.id ∨
      (Frame.ofFunc a.fn (spillAll a.fn)).spillOff v'.id + 8 ≤ (Frame.ofFunc a.fn (spillAll a.fn)).spillOff v.id
  have := spill_disjoint_spill (f := a.fn) (a := spillAll a.fn) hid
  have hl1 := spill_lt (a := spillAll a.fn) hv rfl
  have hl2 := spill_lt (a := spillAll a.fn) hv' rfl
  have := spill_in (a := spillAll a.fn) hl1
  have := spill_in (a := spillAll a.fn) hl2
  rw [spillOff_eq, spillOff_eq]; omega

theorem param_vreg {f : Mx.Func} {p : Bits × Mx.VReg} (hp : p ∈ f.params) : p.2 ∈ f.vregs := by
  simp only [Mx.Func.vregs, List.mem_append, List.mem_map]; exact .inl ⟨p, hp, rfl⟩

/-- **The prologue runs to the entry block** (`EntryAt` to `BodyAt`):
memory changes only on the parameters' spill slots, which are reserved. -/
theorem entry_reach {E : ECtx} (hP : Placed E) (hI : TermInv E) (hPF : ParamsFit E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap} {a : Mx.Act} {stk : List Mx.Frame}
    {m : Mx.FMem} {R : Nat → Bool} {l : IR.Label} {k : Nat} {b : Mx.Block}
    (hRa : ∀ x, R x = false → a.reserved x = false)
    (hMA : MemAgree E h R s.data.dmem m) (hsh : MemShape E.I s.data.dmem)
    (hb : a.fn.block a.fn.entry = some b) (hent : EntryAt E s a l k stk ctl) :
    ∃ n, OReach E.I ctl h (fun t => BodyAt E t a a.fn.entry 0 stk ctl ∧ t.data.df = s.data.df ∧
      MemAgree E h R t.data.dmem m) n s := by
  obtain ⟨rfl, rfl, hpc0, hrsp8, hpar, hhom, hrest⟩ := hent
  have hok := hrest.frameOK
  have hin := hok.frameIn
  obtain ⟨⟨un, hu, hfm⟩, hfr, -⟩ := hok
  have hf := fidx_at hu hfm
  have henv := hrest.envForeign
  obtain ⟨hnd, hlen6⟩ := hPF a.unit un a.fn hu hfm
  have hsz : a.frame.size = (Frame.ofFunc a.fn (spillAll a.fn)).size := by rw [hfr]; rfl
  have h16 := size_ge16 a.fn
  generalize hS0 : (Frame.ofFunc a.fn (spillAll a.fn)).size = S at hsz h16
  have hspS : a.sp + S = a.base := by unfold Mx.Act.sp; have := hin.2.1; omega
  generalize hcdef : sctxOf (E.opts a.unit) (fidx E a) a.fn (spillAll a.fn) = c
  have hcf : c.toFCtx = fctx a := by rw [← hcdef]; rfl
  have hcS : c.fr.size = S := by rw [← hS0, ← hcdef]; rfl
  have hsaves : c.fr.saves = [] := by rw [← hcdef]; exact saves_spillAll a.fn
  -- the code
  generalize hL : blockLabel (E.opts a.unit) (fidx E a) a.fn.entry = L
  have hcode : emitFunc (E.opts a.unit) (fidx E a) a.fn (spillAll a.fn) =
      [.label (symLabel (E.opts a.unit) a.fn.name)] ++ (prologue c.toFCtx a.fn.params ++ jumpTo L) ++
        (blocksCode c 0 a.fn.blocks ++ trampsCode c 0 a.fn.blocks ++ [.label (endLabel (E.opts a.unit) (fidx E a))]) := by
    rw [emitFunc_eq, hcdef, hL]; simp only [List.append_assoc]
  have hpl := hP.func a.unit un (fidx E a) a.fn hu hf
  have hrun := placed_func_run hP hu hf henv
  rw [hcode, sized_append, sized_append] at hpl hrun
  have hlab := hpl.append.1.append.1
  have hpl2 := hpl.append.1.append.2
  have hrun2 := hrun.append.1.append.2
  generalize hj : E.pl.entry a.unit (fidx E a) + (sized [Kraken.Directive.label (symLabel (E.opts a.unit) a.fn.name)]).length = j at hpl2 hrun2
  have hj1 : j = E.pl.entry a.unit (fidx E a) + 1 := by rw [← hj]; rfl
  have hpc : s.pc = E.I.base.exe.addrOf j := by
    have hc : E.I.base.exe.program[E.pl.entry a.unit (fidx E a)]? =
        some ⟨.label (symLabel (E.opts a.unit) a.fn.name), 0⟩ := by
      have := hlab 0 (by simp [sized]); simpa [sized, dirSize] using this
    rw [hj1, ← addrOf_succ_eq hc, hpc0]; simp; rfl
  -- the straight-line part and the jump
  have hcpro : c.toFCtx = fctx a := hcf
  rw [hcpro] at hpl2 hrun2
  generalize hPdef : prologue (fctx a) a.fn.params = P at hpl2 hrun2
  have hsplit : sized (P ++ jumpTo L) = sized (P ++ [leaLabel .r11 L]) ++ [⟨jmpR .r11, dirSize (jmpR .r11)⟩] := by
    rw [jumpTo_eq]; simp [sized]
  have hsaves' : (fctx a).fr.saves = [] := saves_spillAll a.fn
  have hPe : P = grow (S - 8) ++ (a.fn.params.zip Backend.X64.argRegs).flatMap (paramMove (fctx a)) := by
    rw [← hPdef, prologue_eq, hsaves', List.flatMap_nil, List.append_nil]
    show grow ((Frame.ofFunc a.fn (spillAll a.fn)).size - 8) ++ _ = _
    rw [hS0]
  have hAll : AllI (P ++ jumpTo L) := by
    rw [hPe]; exact ((allI_grow _).append (allI_flatMap fun q _ => allI_paramMove _ q)).append (allI_jumpTo L)
  have hS := spans_of_allI hP.good hAll hpl2 hrun2
  obtain ⟨hSP, hSJ⟩ := Spans.split hS
  rw [hsplit] at hpl2 hrun2
  have hlA : @Kraken.label! E.I.base.exe.labels L = E.addr (E.pl.body a.unit (fidx E a) a.fn.entry 0) :=
    Kraken.Labels.label!_of_label? (hL ▸ hI.labels a.unit un (fidx E a) a.fn a.fn.entry b hu hf hb)
  -- the run
  let J : MachineState → Prop := fun t => ∃ d, ProPost a s.data d ∧
    t = ⟨{ d with regs := d.regs.set64 .r11 (@Kraken.label! E.I.base.exe.labels L).toBitVec },
      @Kraken.label! E.I.base.exe.labels L⟩
  have hbase : a.base ≤ 2 ^ 64 := Nat.le_trans hin.2.2.1 hin.2.2.2
  have hrspS : S - 8 ≤ (s.data.regs.get64 .rsp).toNat := by omega
  have hrsp1 : ((s.data.regs.get64 .rsp) - BitVec.ofNat 64 (S - 8)).toNat = a.sp := by
    rw [bv_sub_toNat hrspS]; omega
  have hw : SeqWp E.I.base (fun _ => False)
      (JumpWp E.I.base (fun _ => False) (E.I.base.exe.addrOf (j + (sized (P ++ [leaLabel .r11 L])).length))
        ⟨jmpR .r11, dirSize (jmpR .r11)⟩ J) (E.I.base.exe.addrOf j) (sized (P ++ [leaLabel .r11 L])) s.data := by
    have hend : E.I.base.exe.addrOf (j + (sized (P ++ [leaLabel .r11 L])).length) =
        E.I.base.exe.addrOf j + .ofNat (codeSize (sized P)) + .ofNat (dirSize (leaLabel .r11 L)) := by
      rw [← addrOf_placed hpl2.append.1, sized_append, Int64.add_assoc, ← int64_ofNat_add]
      simp [codeSize, sized]
    rw [hend]
    refine SeqWp.append' ?_
    subst hPe
    refine seq_then (P := fun d => RegEffect s.data d [.rsp] ∧
      d.regs.get64 .rsp = s.data.regs.get64 .rsp - BitVec.ofNat 64 (S - 8)) hSP
      (fun hS1 hK => seq_grow (S - 8) hS1 hrspS (fun x h1 h2 => hsh.2.1 x (by have := hin.1; omega)
        (by have := hin.2.2.1; omega)) fun d h1 h2 => hK d ⟨h1, h2⟩) fun d1 ⟨hd1, hd1r⟩ hS2 => ?_
    have hd1sp : (d1.regs.get64 .rsp).toNat = a.sp := by rw [hd1r, hrsp1]
    have hFO : FrameOk E.I.base d1 (fctx a).fr := by
      have hfS : (fctx a).fr.size = S := hS0
      refine ⟨by rw [hfS, hd1sp]; omega, fun x h1 h2 => ?_⟩
      rw [hd1sp, hfS] at h2
      rw [hd1sp] at h1
      rw [hd1.dmem]
      exact ⟨hsh.2.1 x (by have := hin.1; omega) (by have := hin.2.2.1; omega),
        hP.stackRW x (by have := hin.1; omega) (by have := hin.2.2.1; omega)⟩
    refine seq_params (c := fctx a) (fun v => rfl) _ hS2 (fun q hq => argRegs_ne (List.of_mem_zip hq).2) hFO
      (fun q hq => (slot_facts (param_vreg (List.of_mem_zip hq).1)).1) ?_ fun d2 h2df h2k h2b h2l => ?_
    · have hpw : a.fn.params.Pairwise (fun p q => p.2 ≠ q.2) := List.pairwise_map.mp hnd
      exact pairwise_zip_fst _ _ (hpw.imp_of_mem fun hp hq hne => slot_disj (param_vreg hp) (param_vreg hq) hne)
    · refine seq_jumpTo hSJ ⟨d2, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩
      · rw [h2df, hd1.df]
      · intro r hr
        rw [h2k r (by simp at hr ⊢; exact ⟨hr.2.1, hr.2.2⟩), hd1.regs r (by simp at hr ⊢; exact hr.1)]
      · rw [h2k .rsp (by simp), hd1sp]
      · intro x hx
        rw [hd1sp] at h2b; rw [h2b x hx, hd1.dmem]
      · intro q hq
        rw [← hd1sp, h2l q hq, hd1.regs q.2 (by simp; exact (argRegs_ne (List.of_mem_zip hq).2).2.2)]
  refine ⟨_, (oreach_of_seqJump (J := J) hP.good _ _ rfl j s hpl2 hrun2 hpc hw).mono ?_ (Nat.le_refl _)⟩
  rintro t ⟨d, ⟨hdf, hdk, hdsp, hdb, hdl⟩, rfl⟩
  have hfS : (fctx a).fr.size = S := hS0
  have hok' := hrest.frameOK
  have htrsp : (d.regs.set64 .r11 (@Kraken.label! E.I.base.exe.labels L).toBitVec).get64 .rsp = d.regs.get64 .rsp :=
    get64_set64_other _ (by decide) _
  refine ⟨⟨by rw [hlA], by show (BitVec.toNat _) = _; rw [htrsp, hdsp], fun v hv => ?_, ?_⟩, hdf, hMA.mono fun x hx => ?_⟩
  · show HomeIn (fctx a) _ d.dmem a.sp v (a.regs v)
    rw [homeIn_spill]
    by_cases hvp : ∃ p ∈ a.fn.params, p.2 = v
    · obtain ⟨p, hp, rfl⟩ := hvp
      obtain ⟨j', r, hj1', hj2'⟩ := idx_of_mem_le hlen6 hp
      have hq := mem_zip_of_idx hj1' hj2'
      rw [hdl _ hq, hpar j' p r hj1' hj2']
    · have hh := hhom v hv (fun p hp e => hvp ⟨p, hp, e⟩)
      rw [homeIn_spill] at hh
      rw [load64_congr (m' := s.data.dmem) (fun i hi => hdb _ fun q hq => ?_)]
      · exact hh
      · have hne : q.1.2 ≠ v := fun e => hvp ⟨q.1, (List.of_mem_zip hq).1, e⟩
        have := slot_disj (param_vreg (List.of_mem_zip hq).1) hv hne
        omega
  · rw [callerView_eq]
    refine hrest.congr (fun y hy => hdb y fun q hq => ?_) (fun r hr => ?_)
    · have := slot_facts (param_vreg (List.of_mem_zip hq).1)
      rw [hfS] at this
      have hy' : a.base - 8 ≤ y := hy
      omega
    · have hr' := argRegs_allocatable hr
      show (d.regs.set64 .r11 _).get64 r = _
      rw [get64_set64_other _ hr'.2.1, hdk r (by simp; exact ⟨hr'.2.2, hr'.1, hr'.2.1⟩)]
  · rw [← hMA x hx]
    refine hdb x fun q hq hxin => ?_
    have := spill_reserved hok' hin (param_vreg (List.of_mem_zip hq).1) hxin.1 hxin.2
    rw [hRa x hx] at this; exact Bool.false_ne_true this

/-! ## The result's store after a call -/

theorem callRet_allI (c : FCtx) (ret : Option (Bits × Mx.VReg)) : AllI (callRet c ret) := by
  cases ret with
  | none => exact AllI.nil
  | some p => obtain ⟨w, v⟩ := p; exact (allI_zext _ _).append (allI_stV _ _ _)

theorem ret_vreg {f : Mx.Func} {l : IR.Label} {b : Mx.Block} (hb : f.block l = some b) {k : Nat}
    {i : Mx.Instr} (hi : b.body[k]? = some i) {w : Bits} {r : Mx.VReg}
    (hc : (∃ g args, i = .call g args (some (w, r))) ∨ ∃ g args, i = .callInd g args (some (w, r))) :
    r ∈ f.vregs := by
  refine vregs_of_block hb (List.mem_of_getElem? hi) ?_
  rcases hc with ⟨g, args, rfl⟩ | ⟨g, args, rfl⟩ <;> simp [Mx.Instr.vregs]

/-- **The result's store runs to the next body position** (`ContAt` to
`BodyAt`): memory changes only on the result's spill slot, which is
reserved. -/
theorem cont_reach {E : ECtx} (hP : Placed E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap} {a : Mx.Act} {stk : List Mx.Frame}
    {m : Mx.FMem} {R : Nat → Bool} {l : IR.Label} {k : Nat}
    (hRa : ∀ x, R x = false → a.reserved x = false)
    (hMA : MemAgree E h R s.data.dmem m) (hsh : MemShape E.I s.data.dmem)
    (hcont : ContAt E s a l k stk ctl) :
    ∃ n, OReach E.I ctl h (fun t => BodyAt E t a l k stk ctl ∧ t.data.df = s.data.df ∧
      MemAgree E h R t.data.dmem m) n s := by
  obtain ⟨k', ret, is, t, rfl, ⟨bb, hbb, his, htt, hcall⟩, hpc0, hsp, hretv, hhom, hrest⟩ := hcont
  have hok := hrest.frameOK
  have hin := hok.frameIn
  obtain ⟨⟨un, hu, hfm⟩, hfr, -⟩ := hok
  have hf := fidx_at hu hfm
  have henv := hrest.envForeign
  obtain ⟨i, hi, hci⟩ : ∃ i, bb.body[k']? = some i ∧
      ((∃ g args, i = .call g args ret) ∨ ∃ g args, i = .callInd g args ret) := by
    rcases hcall with ⟨g, args, h'⟩ | ⟨g, args, h'⟩
    · exact ⟨_, h', .inl ⟨g, args, rfl⟩⟩
    · exact ⟨_, h', .inr ⟨g, args, rfl⟩⟩
  have hsz : a.frame.size = (Frame.ofFunc a.fn (spillAll a.fn)).size := by rw [hfr]; rfl
  have hspS : a.sp + (fctx a).fr.size = a.base := by
    show a.sp + (Frame.ofFunc a.fn (spillAll a.fn)).size = a.base
    unfold Mx.Act.sp; have := hin.2.1; omega
  have hbase : a.base ≤ 2 ^ 64 := Nat.le_trans hin.2.2.1 hin.2.2.2
  -- the code after the call
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hbb henv k'
  generalize hcdef : ectxOf E a.unit (fidx E a) a.fn = c at hpl hrun
  have hcf : c.toFCtx = fctx a := by rw [← hcdef]; rfl
  have hdrop : bb.body.drop k' = i :: bb.body.drop (k' + 1) := by
    rw [List.drop_eq_getElem_cons (by
      rcases Nat.lt_or_ge k' bb.body.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hi; cases hi)]
    rw [List.getElem?_eq_some_iff.mp hi |>.2]
  have hinstr : c.instr i = callPre c i ++ callRet c.toFCtx ret := by
    rcases hci with ⟨g, args, rfl⟩ | ⟨g, args, rfl⟩
    · exact instr_call c g args ret
    · exact instr_callInd c g args ret
  rw [hdrop, List.flatMap_cons, hinstr, hcf] at hpl hrun
  rw [show (callPre c i ++ callRet (fctx a) ret ++ (bb.body.drop (k' + 1)).flatMap c.instr) ++
      (c.term (2 * (blocksBefore l a.fn.blocks).length) bb.term).1 ++ post =
      callPre c i ++ (callRet (fctx a) ret ++ ((bb.body.drop (k' + 1)).flatMap c.instr ++
      (c.term (2 * (blocksBefore l a.fn.blocks).length) bb.term).1 ++ post)) by simp only [List.append_assoc],
    sized_append] at hpl hrun
  have hpl2 := hpl.append.2
  have hrun2 := hrun.append.2
  rw [sized_append] at hpl2 hrun2
  have hplX := hpl2.append.1
  have hrunX := hrun2.append.1
  generalize hjc : E.pl.body a.unit (fidx E a) l k' + (sized (callPre c i)).length = jc at hplX hrunX
  have hcont : E.pl.cont a.unit (fidx E a) l k' = jc := by
    rw [hP.cont _ _ _ _ _ _ _ _ hu hf hbb hi, ← hjc, sized_length, hcdef]
  have hpc : s.pc = E.I.base.exe.addrOf jc := by
    apply Int64.toBitVec_inj.mp; rw [hpc0]; unfold contAddr; rw [hcont]; rfl
  have hnext : E.pl.body a.unit (fidx E a) l (k' + 1) = jc + (sized (callRet (fctx a) ret)).length := by
    have hb1 := hP.body _ _ _ _ _ _ (k' + 1) hu hf hbb
    have hb0 := hP.body _ _ _ _ _ _ k' hu hf hbb
    have : (sctxOf (E.opts a.unit) (fidx E a) a.fn (spillAll a.fn)).instr i = c.instr i := by rw [← hcdef]; rfl
    rw [hb1, instrOff_succ _ _ _ _ _ _ hi, ← hjc, hb0, sized_length, sized_length, this, hinstr, hcf,
      List.length_append]; omega
  cases ret with
  | none =>
    refine ⟨0, .done ⟨⟨?_, hsp, fun v hv => hhom v hv (fun p hp => by cases hp), hrest⟩, rfl, hMA⟩⟩
    rw [hpc, hnext]; rfl
  | some p =>
    obtain ⟨w, r⟩ := p
    have hr : r ∈ a.fn.vregs := ret_vreg hbb hi hci
    have hfit : HomesFit (fctx a) (s.data.regs.get64 .rsp) a.fn.vregs := by
      refine homesFit_of_valid (spillAll_valid a.fn) ?_
      rw [hsp]; have : (fctx a).fr.size = (Frame.ofFunc a.fn (spillAll a.fn)).size := rfl; omega
    have hall := callRet_allI (fctx a) (some (w, r))
    have hS := spans_of_allI hP.good hall hplX hrunX
    have hhw : HomeWritable (fctx a) E.I.base s.data r := by
      intro j hj
      have : j = r.id := by simp [fctx, spillAll] at hj; exact hj.symm
      subst this
      have hsf := slot_facts hr
      rw [hsp]
      refine ⟨readBytes_isSome fun i hi => hsh.2.1 _ (by have := hin.1; omega) (by have := hin.2.2.1; omega),
        fun x h1 h2 => hP.stackRW x (by have := hin.1; omega) (by have := hin.2.2.1; omega)⟩
    have hw : SeqWp E.I.base (fun _ => False)
        (fun e => InstrPost (fctx a) s.data e r (Val.zext w (s.data.regs.get64 .rax)))
        (E.I.base.exe.addrOf jc) (sized (callRet (fctx a) (some (w, r)))) s.data :=
      seq_then_stV hS (fun hS1 hK => seq_zext hS1 fun d hd hdv =>
        hK d (hd.widen (by simp [scratchRegs])) hdv) hhw fun e he => he
    refine ⟨_, (oreach_of_seqWp (ctl := ctl) (h := h) hP.good _ jc s hplX hrunX hpc hw).mono ?_ (Nat.le_refl _)⟩
    rintro t ⟨htpc, hpost⟩
    have hX : a.regs r = Val.zext w (s.data.regs.get64 .rax) := hretv w r rfl
    have hrsp : t.data.regs.get64 .rsp = s.data.regs.get64 .rsp := hpost.rsp hfit.safe hr
    have hout : ∀ x, ¬ (a.sp + (fctx a).fr.spillOff r.id ≤ x ∧ x < a.sp + (fctx a).fr.spillOff r.id + 8) →
        byte t.data.dmem x = byte s.data.dmem x := by
      intro x hx
      refine hpost.byte_out hfit hr x fun k hk => ?_
      have : k = r.id := by simp [fctx, spillAll] at hk; exact hk.symm
      subst this; rw [hsp]; exact hx
    have hsp' : (t.data.regs.get64 .rsp).toNat = a.sp := by rw [hrsp, hsp]
    have hok' := hrest.frameOK
    refine ⟨⟨?_, hsp', fun v hv => ?_, ?_⟩, hpost.df, hMA.mono fun x hx => ?_⟩
    · rw [htpc, hnext]; rfl
    · show HomeIn (fctx a) t.data.regs.get64 t.data.dmem a.sp v (a.regs v)
      by_cases hvd : v = r
      · subst hvd
        have := hpost.homeVal hfit hv
        rw [homeVal_iff, hsp', ← hX] at this
        exact this
      · have hy : HomeVal (fctx a) s.data v (a.regs v) := by
          rw [homeVal_iff, hsp]
          exact hhom v hv fun p hp => by cases hp; exact fun e => hvd e.symm
        have := hpost.homeVal_other hfit hr hv hvd hy
        rw [homeVal_iff, hsp'] at this
        exact this
    · rw [callerView_eq] at hrest ⊢
      refine hrest.congr (fun y hy => hout y ?_) (fun r' hr' => ?_)
      · have hsf := slot_facts hr
        have hy' : a.base - 8 ≤ y := hy
        omega
      · exact hpost.regs_keep r' (not_mem_scratchRegs_of_allocatable hr') (fun S hS => by simp [fctx, spillAll] at hS)
    · rw [← hMA x hx, hout x]
      intro hxs
      have := spill_reserved hok' hin hr hxs.1 hxs.2
      rw [hRa x hx] at this; exact Bool.false_ne_true this

/-! ## `EntryCont` -/

section EvRun

variable {I : Open.Image} {ctl : List Open.Ctl} {h : Open.Heap} {σ : Type} {S : LTS σ C.Event}
  {M : Open.OState → σ → Prop} {s₀ : σ}

/-- **A run to states that are `EvI` of the same source state is `EvI`**,
with an invariant `Inv` of the open process's states kept by its steps. -/
theorem evI_of_oreach {Inv : Open.OState → Prop} (hInv : ∀ t l t', Inv t → Open.Step I t l t' → Inv t')
    {Q : MachineState → Prop} (hQ : ∀ t, Q t → Inv (.run t ctl h) → EvI (Open.lts I) S M s₀ (.run t ctl h)) :
    ∀ {n : Nat} {t : MachineState}, OReach I ctl h Q n t → Inv (.run t ctl h) →
      EvI (Open.lts I) S M s₀ (.run t ctl h)
  | _, _, .done hq, hi => hQ _ hq hi
  | _, t, .step h₁ h₂ h₃, hi => by
    refine EvI.mk (fun hf => by simp [Open.lts] at hf) (fun _ => .inl ?_) fun l t' hs => ?_
    · obtain ⟨t', ht'⟩ := h₃; exact ⟨none, t', ht'⟩
    · obtain ⟨rfl, ht'⟩ := h₁ l t' hs
      rcases ht' with rfl | ⟨s', rfl⟩
      · exact .inr ⟨rfl, .inl trivial⟩
      · exact .inr ⟨rfl, .inr (evI_of_oreach hInv hQ (h₂ s' hs) (hInv _ _ _ hi hs))⟩

end EvRun

/-- A source state whose match is after a call in (`EntryAt`) or a call
(`ContAt`) simulates: the code there (the prologue, the result's store)
runs to the body position. -/
def EntryCont (E : ECtx) : Prop :=
  ∀ s ctl h a code term stk m l b k, a.fn.block l = some b → term = b.term → code = b.body.drop k →
    k ≤ b.body.length → a.heap = h → s.data.df = false →
    MemAgree E h (fun x => a.reserved x || Mx.stkReserved stk x) s.data.dmem m →
    OInv E.I (.run s ctl h) → (EntryAt E s a l k stk ctl ∨ ContAt E s a l k stk ctl) →
    SimAtI E (.run s ctl h) (.run a code term stk m)

theorem EntryCont.term {E : ECtx} (h : EntryCont E) (t : Mx.Term) : EntryContSim E t :=
  fun s ctl hp a stk m l b k hb ht hd hk hhp hdf hMA hi hpos =>
    h s ctl hp a [] t stk m l b k hb ht.symm hd.symm hk hhp hdf hMA hi hpos

/-- The simulation of a matched pair at a body position (`BodyAt`): the
obligations' body-position cases together. -/
def BodySim (E : ECtx) : Prop :=
  ∀ s ctl h a code term stk m l b k, a.fn.block l = some b → code = b.body.drop k → term = b.term →
    k ≤ b.body.length → a.heap = h → s.data.df = false →
    MemAgree E h (fun x => a.reserved x || Mx.stkReserved stk x) s.data.dmem m →
    OInv E.I (.run s ctl h) → BodyAt E s a l k stk ctl → SimAtI E (.run s ctl h) (.run a code term stk m)

/-- **`EntryCont` from the body positions' simulation**: the prologue
(`entry_reach`) and the result's store (`cont_reach`) run to a body
position of the same source state. -/
theorem entryCont_of_body {E : ECtx} (hP : Placed E) (hI : TermInv E) (hPF : ParamsFit E)
    (hSh : ShapeStep E.I) (hB : BodySim E) : EntryCont E := by
  intro s ctl h a code term stk m l b k hb hterm hcode hk hhp hdf hMA hi hpos
  by_cases hsb : SilentBad E.src (.run a code term stk m)
  · exact .inl hsb
  refine .inr ?_
  have hRa : ∀ x, (a.reserved x || Mx.stkReserved stk x) = false → a.reserved x = false := by
    intro x hx; simp only [Bool.or_eq_false_iff] at hx; exact hx.1
  have hsh : MemShape E.I s.data.dmem := hi.1
  have key : ∀ t, (BodyAt E t a l k stk ctl ∧ t.data.df = s.data.df ∧
      MemAgree E h (fun x => a.reserved x || Mx.stkReserved stk x) t.data.dmem m) →
      OInv E.I (.run t ctl h) → EvI E.tgt E.src (Match E) (.run a code term stk m) (.run t ctl h) := by
    rintro t ⟨hbody, htdf, htMA⟩ hti
    rcases hB t ctl h a code term stk m l b k hb hcode hterm hk hhp (htdf.trans hdf) htMA hti hbody with h' | h'
    · exact absurd h' hsb
    · exact h'
  rcases hpos with hent | hcont
  · obtain ⟨hk0, hl, -⟩ := id hent
    subst hk0; subst hl
    obtain ⟨n, hr⟩ := entry_reach hP hI hPF hRa hMA hsh hb hent
    exact evI_of_oreach (fun t l t' => hSh t l t') key hr hi
  · obtain ⟨n, hr⟩ := cont_reach hP hRa hMA hsh hcont
    exact evI_of_oreach (fun t l t' => hSh t l t') key hr hi

end VerifiedCC.Proof.Emit
