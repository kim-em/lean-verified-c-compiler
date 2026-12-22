/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Machine

/-!
# Nothing maps a byte

No step of `X64.Step` maps a byte that was unmapped: a Kraken instruction
stores only to mapped bytes (an unmapped store faults), and the
environment's writes and its use of the free stack keep the same bytes
mapped (`Accesses`, `EnvMem`). So the loader's facts about unmapped
ranges, in particular that the code is not data (`Loaded.code`), hold in
every reachable state (`Step.unmapped`, `Steps.code`).

For Kraken this is a property of every instruction: `Keeps m e` says every
successor state of the effect tree `e` has the same mapped bytes as `m`.
-/

namespace VerifiedCC.Target.X64

open Kraken (Labels require_access NondetSupportingType AddressBound)
open VerifiedCC.Spike (Event Access)

/-- The same bytes are mapped. -/
def SameDom (m m' : DataMem) : Prop := ∀ a, a ∈ m' ↔ a ∈ m

theorem SameDom.rfl' {m : DataMem} : SameDom m m := fun _ => Iff.rfl

theorem SameDom.trans {m m' m'' : DataMem} (h : SameDom m m') (h' : SameDom m' m'') : SameDom m m'' :=
  fun a => (h' a).trans (h a)

/-- Every successor state of the tree has the bytes of `m` mapped, and no
others. -/
def Keeps (m : DataMem) : Effects → Prop
  | .done s => SameDom m s.data.dmem
  | @Kraken.Effects.undefined _ α _ ret => ∀ a : α, Keeps m (ret a)
  | .require_read_access _ ok => Keeps m (ok ())
  | .require_write_access _ ok => Keeps m (ok ())
  | .require_exec_access _ ok => Keeps m (ok ())
  | _ => True

theorem Keeps.out {P : Perms} {m : DataMem} {e : Effects} {o : Outcome MachineData}
    (hk : Keeps m e) (ho : Out P e o) : ∀ s, o = .next s → SameDom m s.data.dmem := by
  induction ho with
  | done s => intro s' h; cases h; exact hk
  | unimplemented | gpUnaligned | divide | invalidOpcode | halt | unalignedSp | breakpoint | pacFail
  | nonmemLoad | nonmemStore
  | readBad | writeBad | execBad => intro _ h; cases h
  | undefined ret a _ ih => exact ih (hk a)
  | readOk _ _ ih | writeOk _ _ ih | execOk _ _ ih => exact ih hk

/-! ### Memory -/

theorem isSome_of_mapM {α : Type} {f : Nat → Option α} :
    ∀ (n : Nat) {l : List α}, ((List.range n).map f).mapM id = some l → ∀ i < n, (f i).isSome
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, l, h, i, hi => by
    rw [List.range_succ, List.map_append, List.mapM_append] at h
    cases h1 : ((List.range n).map f).mapM id with
    | none => rw [h1] at h; cases h
    | some l1 =>
      by_cases hin : i < n
      · exact isSome_of_mapM n h1 i hin
      · have : i = n := by omega
        subst this
        cases h2 : f i with
        | none => simp [h1, h2] at h
        | some => rfl

theorem storeInt_mem {m : DataMem} {a : BitVec 64} {n : Nat} {x : Int} (v : Int)
    (h : Mem.loadInt m a n = some x) : SameDom m (Mem.storeInt m a n v) := by
  intro b
  unfold Mem.storeInt Mem.storeBytes
  constructor
  · intro hb
    have hb' : b ∈ m ∪ (Int.toBytes n v).At a := hb
    rcases Std.ExtHashMap.mem_union_iff.mp hb' with hb | hb
    · exact hb
    · simp only [List.At, Std.ExtHashMap.mem_ofList, List.contains_iff_mem, List.mem_map,
        List.mem_mapIdx] at hb
      obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hb
      rw [Int.toBytes_length] at hi
      unfold Mem.loadInt Mem.loadBytes at h
      cases hl : ((List.range n).map (fun i => m.get? (a + .ofNat 64 i))).mapM id with
      | none => rw [hl] at h; cases h
      | some l =>
        have := isSome_of_mapM n hl i hi
        exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simpa using this)
  · intro hb; exact Std.ExtHashMap.mem_union_of_left hb

/-! ### Kraken's building blocks -/

section
variable {m : DataMem}

theorem keeps_undefined {α : Type} [NondetSupportingType α] {ret : α → Effects}
    (h : ∀ a, Keeps m (ret a)) : Keeps m (.undefined ret) := h

theorem keeps_ite {c : Prop} [Decidable c] {a b : Effects} (h1 : c → Keeps m a) (h2 : ¬ c → Keeps m b) :
    Keeps m (if c then a else b) := by
  split
  · next hc => exact h1 hc
  · next hc => exact h2 hc

theorem keeps_dite {c : Prop} [Decidable c] {a : c → Effects} {b : ¬ c → Effects}
    (h1 : ∀ h, Keeps m (a h)) (h2 : ∀ h, Keeps m (b h)) : Keeps m (if h : c then a h else b h) := by
  split
  · next hc => exact h1 hc
  · next hc => exact h2 hc

theorem keeps_require_read {sp} {ok : Unit → Effects} (h : Keeps m (ok ())) : Keeps m (.require_read_access sp ok) := h
theorem keeps_require_write {sp} {ok : Unit → Effects} (h : Keeps m (ok ())) : Keeps m (.require_write_access sp ok) := h
theorem keeps_require_exec {sp} {ok : Unit → Effects} (h : Keeps m (ok ())) : Keeps m (.require_exec_access sp ok) := h

theorem keeps_require_access {access : Std.Rco AddressBound → (Unit → Effects) → Effects}
    (hacc : ∀ sp ok, Keeps m (ok ()) → Keeps m (access sp ok))
    {addr : BitVec 64} {n : UInt64} {ok : Unit → Effects} (h : Keeps m (ok ())) :
    Keeps m (require_access access addr n ok) := by
  unfold require_access
  exact keeps_dite (fun _ => hacc _ _ h) (fun _ => hacc _ _ (by exact hacc _ _ h))

theorem keeps_read : ∀ sp (ok : Unit → Effects), Keeps m (ok ()) → Keeps m (.require_read_access sp ok) :=
  fun _ _ h => h
theorem keeps_write : ∀ sp (ok : Unit → Effects), Keeps m (ok ()) → Keeps m (.require_write_access sp ok) :=
  fun _ _ h => h

variable {s : MachineData}

theorem keeps_load {addr : BitVec 64} {w : Width} {ret : w.type → MachineData → Effects}
    (hs : SameDom m s.dmem) (h : ∀ v s', SameDom m s'.dmem → Keeps m (ret v s')) :
    Keeps m (s.load addr w ret) := by
  unfold MachineData.load
  refine keeps_require_access keeps_read ?_
  split
  · exact h _ _ hs
  · trivial

theorem keeps_loadAvx {addr : BitVec 64} {w : AvxWidth} {ret : w.type → MachineData → Effects} {c : Bool}
    (hs : SameDom m s.dmem) (h : ∀ v s', SameDom m s'.dmem → Keeps m (ret v s')) :
    Keeps m (s.loadAvx addr w ret c) := by
  unfold MachineData.loadAvx
  refine keeps_ite (fun _ => trivial) fun _ => keeps_require_access keeps_read ?_
  split
  · exact h _ _ hs
  · trivial

theorem keeps_store {addr : BitVec 64} {w : Width} {v : w.type} {ret : MachineData → Effects}
    (hs : SameDom m s.dmem) (h : ∀ s', SameDom m s'.dmem → Keeps m (ret s')) :
    Keeps m (s.store addr v ret) := by
  unfold MachineData.store
  refine keeps_require_access keeps_write ?_
  split
  · next hl => exact h _ (hs.trans (storeInt_mem _ hl))
  · trivial

theorem keeps_storeAvx {addr : BitVec 64} {w : AvxWidth} {v : w.type} {ret : MachineData → Effects} {c : Bool}
    (hs : SameDom m s.dmem) (h : ∀ s', SameDom m s'.dmem → Keeps m (ret s')) :
    Keeps m (s.storeAvx addr v ret c) := by
  unfold MachineData.storeAvx
  refine keeps_ite (fun _ => trivial) fun _ => keeps_require_access keeps_write ?_
  split
  · next hl => exact h _ (hs.trans (storeInt_mem _ hl))
  · trivial

variable [Labels] [SymbolResolver] [address_size : AddressSize]

omit [Labels] [SymbolResolver] address_size in
theorem keeps_reg {w : Width} {r : Reg w} {p : Std.Rco Int64} {ret : w.type → MachineData → Effects}
    (hs : SameDom m s.dmem) (h : ∀ v s', SameDom m s'.dmem → Keeps m (ret v s')) :
    Keeps m (r.interp s p ret) := h _ _ hs

theorem keeps_rm {w : Width} {o : RegOrMem w} {p : Std.Rco Int64} {ret : w.type → MachineData → Effects}
    (hs : SameDom m s.dmem) (h : ∀ v s', SameDom m s'.dmem → Keeps m (ret v s')) :
    Keeps m (o.interp s p ret) := by
  cases o with
  | reg => exact h _ _ hs
  | mem => exact keeps_load hs h

theorem keeps_avxrm {w : AvxWidth} {o : AvxRegOrMem w} {p : Std.Rco Int64} {ret : w.type → MachineData → Effects}
    {c : Bool} (hs : SameDom m s.dmem) (h : ∀ v s', SameDom m s'.dmem → Keeps m (ret v s')) :
    Keeps m (o.interp s p ret c) := by
  cases o with
  | avx => exact h _ _ hs
  | mem => exact keeps_loadAvx hs h

theorem keeps_operand {w : Width} {o : Operand w} {p : Std.Rco Int64} {ret : w.type → MachineData → Effects}
    (hs : SameDom m s.dmem) (h : ∀ v s', SameDom m s'.dmem → Keeps m (ret v s')) :
    Keeps m (o.interp s p ret) := by
  cases o with
  | regOrMem => exact keeps_rm hs h
  | imm => exact h _ _ hs

theorem keeps_rel {o : RelRegOrMem} {p : Std.Rco Int64} {ret : BitVec 64 → MachineData → Effects}
    (hs : SameDom m s.dmem) (h : ∀ v s', SameDom m s'.dmem → Keeps m (ret v s')) :
    Keeps m (o.interp s p ret) := by
  cases o with
  | rel => exact h _ _ hs
  | reg => exact h _ _ hs
  | mem => exact keeps_load hs h

theorem keeps_set {w : Width} {d : Dst w} {v : w.type} {p : Std.Rco Int64} {ret : MachineData → Effects}
    (hs : SameDom m s.dmem) (h : ∀ s', SameDom m s'.dmem → Keeps m (ret s')) :
    Keeps m (s.set d v p ret) := by
  cases d with
  | reg => exact h _ hs
  | mem => exact keeps_store hs h

theorem keeps_setAvx {w : AvxWidth} {d : AvxDst w} {v : w.type} {p : Std.Rco Int64} {ret : MachineData → Effects}
    {c : Bool} (hs : SameDom m s.dmem) (h : ∀ s', SameDom m s'.dmem → Keeps m (ret s')) :
    Keeps m (s.setAvx d v p ret c) := by
  cases d with
  | avx => exact h _ hs
  | mem => exact keeps_storeAvx hs h

theorem keeps_setAvxLegacy {w : AvxWidth} {d : AvxDst w} {v : w.type} {p : Std.Rco Int64}
    {ret : MachineData → Effects} {c : Bool} (hs : SameDom m s.dmem)
    (h : ∀ s', SameDom m s'.dmem → Keeps m (ret s')) :
    Keeps m (s.setAvxLegacy d v p ret c) := by
  cases d with
  | avx => exact h _ hs
  | mem => exact keeps_storeAvx hs h

omit [Labels] [SymbolResolver] in
theorem keeps_repeatString {step : MachineData → (MachineData → Effects) → Effects}
    (hstep : ∀ s next, SameDom m s.dmem → (∀ s', SameDom m s'.dmem → Keeps m (next s')) → Keeps m (step s next)) :
    ∀ (n : Nat) (s : MachineData) {next : MachineData → Effects}, SameDom m s.dmem →
      (∀ s', SameDom m s'.dmem → Keeps m (next s')) → Keeps m (MachineData.repeatString step n s next)
  | 0, _, _, hs, h => h _ hs
  | n + 1, _, _, hs, h => hstep _ _ hs fun _ hs' => keeps_repeatString hstep n _ hs' h

omit [Labels] [SymbolResolver] in
theorem keeps_repString {step : MachineData → (MachineData → Effects) → Effects} {rs : List Reg64}
    {next : MachineData → Effects}
    (hstep : ∀ s next, SameDom m s.dmem → (∀ s', SameDom m s'.dmem → Keeps m (next s')) → Keeps m (step s next))
    (hs : SameDom m s.dmem) (h : ∀ s', SameDom m s'.dmem → Keeps m (next s')) :
    Keeps m (MachineData.repString step rs s next) := by
  unfold MachineData.repString
  refine keeps_ite (fun _ => keeps_undefined fun c => h _ ?_) (fun _ => keeps_repeatString hstep _ _ hs h)
  cases c
  · exact hs
  · simp only [ite_true]
    suffices ∀ (l : List Reg64) (t : MachineData), SameDom m t.dmem →
        SameDom m (l.foldl (fun s r => s.stepString r 0) t).dmem from this _ _ hs
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons r l ih => exact fun t ht => ih _ ht

/-- Close a `Keeps` goal for a Kraken computation, through its building
blocks. -/
macro "keeps" hn:ident hj:ident : tactic => `(tactic| repeat' (first
  | split
  | assumption
  | exact True.intro
  | (intro _)
  | with_reducible (first
    | (apply keeps_reg) | (apply keeps_rm) | (apply keeps_avxrm) | (apply keeps_operand) | (apply keeps_rel)
    | (apply keeps_set) | (apply keeps_setAvx) | (apply keeps_setAvxLegacy)
    | (apply keeps_load) | (apply keeps_store) | (apply keeps_repString)
    | (apply keeps_loadAvx) | (apply keeps_storeAvx)
    | (apply keeps_undefined) | (apply keeps_ite) | (apply keeps_dite)
    | (apply $hn) | (apply $hj))
  | apply_assumption))

theorem keeps_bitTest {w : Width} {d : Dst w} {o : Operand w} {p : Std.Rco Int64}
    {u : Option (Bool → Bool)} {next : MachineData → Effects}
    (hs : SameDom m s.dmem) (hn : ∀ s', SameDom m s'.dmem → Keeps m (next s')) :
    Keeps m (s.bitTest d o p u next) := by
  unfold MachineData.bitTest
  dsimp only
  keeps hn hn

theorem keeps_op {w : Width} (op : Operation w) (p : Std.Rco Int64) {next : MachineData → Effects}
    {jmp : Int64 → MachineData → Effects} (hs : SameDom m s.dmem)
    (hn : ∀ s', SameDom m s'.dmem → Keeps m (next s')) (hj : ∀ pc s', SameDom m s'.dmem → Keeps m (jmp pc s')) :
    Keeps m (op.interp p s next jmp) := by
  cases op <;> simp only [Operation.interp] <;> first | exact keeps_bitTest hs hn | keeps hn hj

theorem keeps_avxOp {w : AvxWidth} (op : AvxOperation w) (p : Std.Rco Int64) {next : MachineData → Effects}
    (hs : SameDom m s.dmem) (hn : ∀ s', SameDom m s'.dmem → Keeps m (next s')) :
    Keeps m (op.interp p s next) := by
  cases op <;>
    simp only [AvxOperation.interp, MachineData.movScalar, MachineData.sseScalar, AvxRegOrMem.interpScalar,
      MachineData.vexFmaScalar] <;> keeps hn hn

end

section
variable {m : DataMem} [Labels] [SymbolResolver] {s : MachineData}

theorem keeps_instr (i : Instr) (p : Std.Rco Int64) {next : MachineData → Effects}
    {jmp : Int64 → MachineData → Effects} (hs : SameDom m s.dmem)
    (hn : ∀ s', SameDom m s'.dmem → Keeps m (next s')) (hj : ∀ pc s', SameDom m s'.dmem → Keeps m (jmp pc s')) :
    Keeps m (i.interp s p next jmp) := by
  unfold Instr.interp
  apply keeps_require_exec
  cases i with
  | regular a => exact keeps_op (address_size := ⟨a⟩) _ _ hs hn hj
  | avx a => exact keeps_avxOp (address_size := ⟨a⟩) _ _ hs hn

theorem keeps_directive (d : Directive) (p : Std.Rco Int64) {next : MachineData → Effects}
    {jmp : Int64 → MachineData → Effects} (hs : SameDom m s.dmem)
    (hn : ∀ s', SameDom m s'.dmem → Keeps m (next s')) (hj : ∀ pc s', SameDom m s'.dmem → Keeps m (jmp pc s')) :
    Keeps m (d.interp s p next jmp) := by
  unfold Directive.interp
  split
  · exact hn _ hs
  · exact keeps_instr _ _ hs hn hj
  · exact keeps_ite (fun _ => hn _ hs) (fun _ => True.intro)
  · exact hn _ hs
  · exact True.intro

theorem keeps_directives (ds : List (Kraken.Sized Directive)) (pc : Int64) {ret : Int64 → MachineData → Effects}
    (hs : SameDom m s.dmem) (hr : ∀ pc s', SameDom m s'.dmem → Keeps m (ret pc s')) :
    Keeps m (Directives.interp ds s pc ret) := by
  induction ds generalizing s pc with
  | nil => exact hr _ _ hs
  | cons d ds ih => exact keeps_directive _ _ hs (fun _ h => ih _ h) hr

end

/-- An instruction step of the unit keeps the mapped bytes. -/
theorem keeps_step (e : Executable) (s : MachineState) :
    Keeps s.data.dmem (Executable.step e s .done) :=
  letI := e.labels
  letI := e.resolver
  keeps_directives (s := s.data) _ _ SameDom.rfl' fun _ _ h => h

/-! ### The environment and the boundary -/

theorem mem_iff_byte {m : DataMem} (k : BitVec 64) : k ∈ m ↔ (byte m k.toNat).isSome := by
  simp only [byte, k.isLt, ite_true, BitVec.ofNat_toNat, BitVec.setWidth_eq, Option.isSome_map]
  exact Std.ExtHashMap.mem_iff_isSome_getElem?

/-- Same mapped bytes, in terms of `byte`. -/
theorem sameDom_of_byte {m m' : DataMem} (h : ∀ a, (byte m' a).isSome = (byte m a).isSome) : SameDom m m' :=
  fun k => by rw [mem_iff_byte, mem_iff_byte, h]

theorem SameDom.byte {m m' : DataMem} (h : SameDom m m') (a : Nat) : (byte m' a).isSome = (byte m a).isSome := by
  by_cases ha : a < 2 ^ 64
  · have := h (BitVec.ofNat 64 a)
    rw [mem_iff_byte, mem_iff_byte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this
    exact Bool.eq_iff_iff.mpr this
  · simp [X64.byte, ha]

theorem accesses_sameDom {m : DataMem} {acc : List Access} {m' : DataMem} (h : Accesses m acc m') :
    SameDom m m' := by
  induction h with
  | nil => exact SameDom.rfl'
  | read _ _ ih => exact ih
  | @write m a v acc m' hm _ ih =>
    refine SameDom.trans (fun k => ?_) ih
    rw [Std.ExtHashMap.mem_insert]
    constructor
    · rintro (hk | hk)
      · have hk : BitVec.ofNat 64 a = k := by simpa using hk
        subst hk
        have ha : a < 2 ^ 64 := by
          unfold X64.byte at hm; split at hm
          · assumption
          · cases hm
        rw [mem_iff_byte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]; exact hm
      · exact hk
    · exact Or.inr

theorem envMem_sameDom {I : Image} {b : Nat} {m : DataMem} {acc : List Access} {m' : DataMem}
    (h : EnvMem I b m acc m') : SameDom m m' := by
  obtain ⟨mh, hm, hw⟩ := h
  refine (sameDom_of_byte fun a => ?_).trans (accesses_sameDom hw)
  by_cases hs : I.stackLo ≤ a ∧ a < b
  · exact (hm a).2 hs
  · rw [(hm a).1 hs]

/-- The data memory of a state in which the unit or the environment runs. -/
def XState.dmem? : XState → Option DataMem
  | .run s _ | .wait s _ => some s.data.dmem
  | .fault | .failHw _ _ | .unsupported _ _ => none

/-- **No step maps a byte**, or unmaps one: the unit's instructions store
only to mapped bytes, and the environment writes only mapped bytes. -/
theorem Step.sameDom {I : Image} {t : XState} {l : Option Event} {t' : XState} (h : Step I t l t')
    {m m' : DataMem} (hm : t.dmem? = some m) (hm' : t'.dmem? = some m') : SameDom m m' := by
  cases h with
  | exec _ _ ho =>
    cases hm; cases hm'
    exact (keeps_step I.exe _).out ho _ rfl
  | guard | hwFault | unimpl => cases hm'
  | extCall => cases hm; cases hm'; exact SameDom.rfl'
  | extRet he hd =>
    cases hm; cases hm'; rw [hd]; exact envMem_sameDom he
  | callIn _ _ _ _ _ he _ _ _ _ _ hd =>
    cases hm; cases hm'; rw [hd]; exact envMem_sameDom he
  | retOut => cases hm; cases hm'; exact SameDom.rfl'

/-- An unmapped byte stays unmapped. -/
theorem Step.unmapped {I : Image} {t : XState} {l : Option Event} {t' : XState} (h : Step I t l t')
    {m m' : DataMem} (hm : t.dmem? = some m) (hm' : t'.dmem? = some m') {a : Nat} (ha : byte m a = none) :
    byte m' a = none := by
  have := (h.sameDom hm hm').byte a
  rw [ha] at this
  exact Option.isNone_iff_eq_none.mp (by simpa using this)

/-- No byte of the code is mapped. -/
def CodeUnmapped (I : Image) (m : DataMem) : Prop :=
  ∀ r ∈ I.code, ∀ a, r.1 ≤ a → a < r.2 → byte m a = none

/-- **Code and data stay disjoint**: a step from a state whose memory has
no byte of the code mapped leads to one with the same property. -/
theorem Step.code {I : Image} {t : XState} {l : Option Event} {t' : XState} (h : Step I t l t')
    {m m' : DataMem} (hm : t.dmem? = some m) (hm' : t'.dmem? = some m') (hc : CodeUnmapped I m) :
    CodeUnmapped I m' :=
  fun r hr a h1 h2 => h.unmapped hm hm' (hc r hr a h1 h2)

/-- A state with no data memory (`fault`, `failHw`, `unsupported`) has no
step, so every execution from it stays there. -/
theorem star_dead {I : Image} {tr : List Event} {t₀ t : XState} (h₀ : t₀.dmem? = none)
    (h : VerifiedCC.Sem.Star (lts I) t₀ tr t) : t = t₀ := by
  cases h with
  | refl => rfl
  | step hs _ => cases t₀ <;> first | (simp [XState.dmem?] at h₀; done) | cases (show Step I _ _ _ from hs)

/-- In every state reachable from a loaded one, the code is not data. -/
theorem Loaded.code_star {I : Image} {s₀ : MachineState} (hl : Loaded I s₀) {tr : List Event} {t : XState}
    (h : VerifiedCC.Sem.Star (lts I) (.wait s₀ []) tr t) {m : DataMem} (hm : t.dmem? = some m) :
    CodeUnmapped I m := by
  suffices ∀ t₀ tr t, VerifiedCC.Sem.Star (lts I) t₀ tr t → ∀ m₀, t₀.dmem? = some m₀ → CodeUnmapped I m₀ →
      ∀ m, t.dmem? = some m → CodeUnmapped I m from this _ _ _ h _ rfl hl.code m hm
  intro t₀ tr t h
  induction h with
  | refl => intro m₀ h₀ hc m hm; rw [h₀] at hm; cases hm; exact hc
  | @step a b c l tr hs hrest ih =>
    intro m₀ h₀ hc m hm
    cases hb : b.dmem? with
    | none => rw [star_dead hb hrest, hb] at hm; cases hm
    | some mb => exact ih mb hb (Step.code hs h₀ hb hc) m hm

/-- **No non-canonical byte is ever mapped** (twenty-fifth review): in
every state reachable from a loaded one, no byte at or above `2 ^ 47` is
mapped (`Loaded.canonical`, and no step maps a byte), so every read or
write touching one is refused (`Image.perms`). -/
theorem Loaded.canonical_star {I : Image} {s₀ : MachineState} (hl : Loaded I s₀) {tr : List Event} {t : XState}
    (h : VerifiedCC.Sem.Star (lts I) (.wait s₀ []) tr t) {m : DataMem} (hm : t.dmem? = some m) :
    ∀ a, 2 ^ 47 ≤ a → byte m a = none := by
  suffices ∀ t₀ tr t, VerifiedCC.Sem.Star (lts I) t₀ tr t → ∀ m₀, t₀.dmem? = some m₀ →
      (∀ a, 2 ^ 47 ≤ a → byte m₀ a = none) →
      ∀ m, t.dmem? = some m → ∀ a, 2 ^ 47 ≤ a → byte m a = none from
    this _ _ _ h _ rfl hl.canonical.2.2 m hm
  intro t₀ tr t h
  induction h with
  | refl => intro m₀ h₀ hc m hm; rw [h₀] at hm; cases hm; exact hc
  | @step a b c l tr hs hrest ih =>
    intro m₀ h₀ hc m hm
    cases hb : b.dmem? with
    | none => rw [star_dead hb hrest, hb] at hm; cases hm
    | some mb => exact ih mb hb (fun x hx => hs.unmapped h₀ hb (hc x hx)) m hm

/-- An intercepted address lies outside the guard and the stack: it is in
the code (`Boundary.inCode`; in `Target/X64/Machine.lean`), which is outside them (`Loaded.codeSep`). -/
theorem Loaded.offStack {I : Image} {s₀ : MachineState} (h : Loaded I s₀) {pc : Int64}
    (hpc : Intercepted I pc) : ¬ (I.guardLo ≤ pc.toBitVec.toNat ∧ pc.toBitVec.toNat < I.top) := by
  obtain ⟨r, hr, h1, h2⟩ := h.boundary.inCode pc hpc
  have := h.codeSep r hr
  omega

end VerifiedCC.Target.X64
