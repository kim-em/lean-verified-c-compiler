/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Code

/-!
# Codegen proof: the relation between flat and machine states

* `ActOK`: static facts about an activation (its context, frame alignment,
  where its frame lies).
* `Chain hi base stk ctl m cs`: the suspended activations below the
  current one, whose frame ends at `hi` and which returns with stack
  pointer `base`: return addresses, slots, the code each resumes at, and
  the callee-saved registers each boundary crossing expects.
* `Wait stk sp ctl m`: the same for a waiting state.
* `Glob`: the mapping invariants (stack mapped, guard unmapped, no
  wrapping access).
* `Dyn`: the dynamic part of the relation at a statement boundary.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

/-- Callee-saved registers. -/
structure CSave where
  rbx : UInt64
  rbp : UInt64
  r12 : UInt64
  r13 : UInt64
  r14 : UInt64
  r15 : UInt64

def CSave.of (r : Reg64s) : CSave := ⟨r.rbx, r.rbp, r.r12, r.r13, r.r14, r.r15⟩
def CSave.ofSaved (sv : Saved) : CSave := ⟨sv.rbx, sv.rbp, sv.r12, sv.r13, sv.r14, sv.r15⟩

/-- The eight bytes at `a` hold the address `v`. -/
def RetAddr (m : DataMem) (a : Nat) (v : Int64) : Prop :=
  Flat.readBytes (byte m) a 8 = some (Mem.bytesOf v.toBitVec)

/-- `Slots`, with an explicit stack pointer and memory. -/
structure SlotsAt (c : Ctx) (env : Flat.FLocals) (sp : Nat) (m : DataMem) : Prop where
  pos : 0 < c.fi.temps
  fit : sp + c.fi.overhead + c.depth ≤ 2 ^ 64
  var : ∀ i x, c.fi.slots.idxOf? x = some i →
    Flat.readBytes (byte m) (sp + c.slotOff i) 8 = some (Mem.bytesOf (env x))
  temp : ∀ j, j < c.fi.temps → (Flat.readBytes (byte m) (sp + c.tempOff j) 8).isSome

theorem slots_iff {c : Ctx} {env : Flat.FLocals} {d : MachineData} :
    Slots c env d ↔ SlotsAt c env (d.regs.get64 .rsp).toNat d.dmem :=
  ⟨fun h => ⟨h.pos, h.fit, h.var, h.temp⟩, fun h => ⟨h.pos, h.fit, h.var, h.temp⟩⟩

/-- The padding before a call: `rsp mod 16`. -/
def padOf (c : Ctx) : Nat := (c.fi.overhead + c.depth) % 16

/-- Undo the padding after a call. -/
def padAdd (c : Ctx) : Code := if padOf c = 0 then [] else shrink (padOf c)

/-- The mapping invariants: the stack is mapped, the guard is not, and
the last byte of the address space is not. -/
structure Glob (I : Image) (m : DataMem) : Prop where
  stack : ∀ a, I.stackLo ≤ a → a < I.top → (byte m a).isSome
  guard : ∀ a, I.guardLo ≤ a → a < I.stackLo → byte m a = none
  top : byte m (2 ^ 64 - 1) = none

theorem Glob.keep {I : Image} {m m' : DataMem} (h : Glob I m) (hm : ∀ a, (byte m' a).isSome = (byte m a).isSome) :
    Glob I m' := by
  refine ⟨fun a h1 h2 => by rw [hm]; exact h.stack a h1 h2, fun a h1 h2 => ?_, ?_⟩
  · have := hm a; rw [h.guard a h1 h2] at this
    cases hb : byte m' a with
    | none => rfl
    | some => rw [hb] at this; cases this
  · have := hm (2 ^ 64 - 1); rw [h.top] at this
    cases hb : byte m' (2 ^ 64 - 1) with
    | none => rfl
    | some => rw [hb] at this; cases this

section
variable (P : Prog) (L : Flat.Layout) (I : Image) (prog : Program) [l : WellFormedLayout prog]
  (exts : List (String × Nat)) (eret : Int64)

/-- The number of parameters of each function of the unit (as `compile` computes it). -/
def arityOf (P : Prog) : String → Option Nat := fun f => (P.funcs.lookup f).map (·.params.length)

/-- Static facts about an activation of context `c` whose continuation is
`k`, at stack pointer `sp`. -/
structure ActOK (c : Ctx) (k : Flat.FCont) (sp : Nat) : Prop where
  ga : c.globalAddr = L.globalAddr
  ar : c.arity = arityOf P
  depth8 : c.depth % 8 = 0
  hi16 : k.frame.2 % 16 = 0
  lo : I.stackLo ≤ sp
  sp16 : 16 ≤ sp
  hi : k.frame.2 ≤ I.top

/-- The caller's code after a call to `x` returns: undo the padding, store
the result, then continue with `k`. -/
def Resume (c : Ctx) (x : Var) (k : Flat.FCont) (sp jr : Nat) : Prop :=
  ∃ cx, assignRax c x = .ok cx ∧ At prog jr (padAdd c ++ cx) ∧
    CodeK prog exts c k sp (jr + (padAdd c ++ cx).length) ∧ ActOK P L I c k sp

/-- An activation suspended in an external call made at stack pointer `sp`. -/
def Pend (c : Ctx) (x : Var) (k : Flat.FCont) (env : Flat.FLocals) (sp : Nat) (sv : Saved) (jr : Nat)
    (m : DataMem) : Prop :=
  sv.rsp.toNat = Flat.frameBase sp - 8 ∧ RetAddr m sv.rsp.toNat (prog.toExecutable.addrOf jr) ∧
    Resume P L I prog exts c x k sp jr ∧ SlotsAt c env sp m

/-- The activations below one whose frame ends at `hi` and which returns
with stack pointer `base`. -/
inductive Chain : Nat → Nat → List Flat.FFrame → List Ctl → DataMem → CSave → Prop
  | internal {hi base x k env stk ctl m cs c jr} :
      RetAddr m (hi - 8) (prog.toExecutable.addrOf jr) → Resume P L I prog exts c x k base jr →
      SlotsAt c env base m → hi = Flat.frameBase base →
      Chain k.frame.2 k.base stk ctl m cs → Chain hi base (.internal x k env :: stk) ctl m cs
  | top {hi base m cs sv} : RetAddr m (hi - 8) eret → sv.rsp.toNat = hi → CSave.ofSaved sv = cs →
      base = I.top → Chain hi base [] [.env sv] m cs
  | pending {hi base x k env stk ctl m cs sv sv' c jr} :
      RetAddr m (hi - 8) eret → sv.rsp.toNat = hi → CSave.ofSaved sv = cs → hi + 16 ≤ base →
      Pend P L I prog exts c x k env base sv' jr m → Chain k.frame.2 k.base stk ctl m (CSave.ofSaved sv') →
      Chain hi base (.pending x k env :: stk) (.env sv :: .ext sv' :: ctl) m cs

/-- A waiting state's call stack. -/
def Wait : List Flat.FFrame → Nat → List Ctl → DataMem → Prop
  | [], sp, ctl, _ => sp = I.top ∧ ctl = []
  | .pending x k env :: stk, sp, ctl, m => ∃ c jr sv ctl', ctl = .ext sv :: ctl' ∧
      Pend P L I prog exts c x k env sp sv jr m ∧ Chain P L I prog exts eret k.frame.2 k.base stk ctl' m (CSave.ofSaved sv)
  | .internal .. :: _, _, _, _ => False

/-- The dynamic part of the relation at a statement boundary. -/
structure Dyn (c : Ctx) (k : Flat.FCont) (env : Flat.FLocals) (stk : List Flat.FFrame) (fmem : Flat.FMem)
    (sp : Nat) (d : MachineData) (ctl : List Ctl) : Prop where
  act : Act c env (Flat.RunReserved k stk) fmem d
  rsp : (d.regs.get64 .rsp).toNat = sp
  df : d.df = false
  glob : Glob I d.dmem
  chain : Chain P L I prog exts eret k.frame.2 k.base stk ctl d.dmem (CSave.of d.regs)

end

end VerifiedCC.Spike.CodegenProof

/-! ### Preservation -/

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

theorem SlotsAt.congr {c : Ctx} {env : Flat.FLocals} {sp : Nat} {m m' : DataMem} (h : SlotsAt c env sp m)
    (heq : ∀ a, sp + c.depth ≤ a → a < sp + c.depth + c.fi.overhead - 8 → byte m' a = byte m a)
    (hm : ∀ a, (byte m' a).isSome = (byte m a).isSome) : SlotsAt c env sp m' := by
  refine ⟨h.pos, h.fit, fun i x hx => ?_, fun j hj => ?_⟩
  · have hil := idxOf_lt hx
    have := slotOff_eq c (i := i) (by omega)
    rw [readBytes_congr fun k hk => heq _ (by omega) (by rw [overhead_eq]; omega)]
    exact h.var i x hx
  · obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (h.temp j hj)
    exact readBytes_isSome fun i hi => by rw [hm]; exact readBytes_byte hbs hi

theorem RetAddr.congr {m m' : DataMem} {a : Nat} {v : Int64} (h : RetAddr m a v)
    (heq : ∀ b, a ≤ b → b < a + 8 → byte m' b = byte m b) : RetAddr m' a v := by
  unfold RetAddr at *
  rw [readBytes_congr fun k hk => heq _ (by omega) (by omega)]; exact h

theorem frameBase_le (sp : Nat) : Flat.frameBase sp ≤ sp := by
  unfold Flat.frameBase; exact Nat.div_mul_le_self sp 16

theorem frameBase_ge (sp : Nat) (h : sp % 8 = 0) : sp ≤ Flat.frameBase sp + 8 := by
  unfold Flat.frameBase; omega

section
variable {P : Prog} {L : Flat.Layout} {I : Image} {prog : Program} [l : WellFormedLayout prog]
  {exts : List (String × Nat)} {eret : Int64}

theorem ActOK.sp8 {c : Ctx} {k : Flat.FCont} {sp j : Nat} (h : ActOK P L I c k sp)
    (hk : CodeK prog exts c k sp j) : sp % 8 = 0 := by
  have := hk.frame; have := h.hi16; have := h.depth8; rw [overhead_eq] at *; omega

theorem Resume.frame {c : Ctx} {x : Var} {k : Flat.FCont} {sp jr : Nat}
    (h : Resume P L I prog exts c x k sp jr) :
    k.frame.1 = sp + c.depth ∧ k.frame.2 = k.frame.1 + c.fi.overhead ∧ sp % 8 = 0 ∧ k.frame.2 % 16 = 0 ∧
      16 ≤ sp := by
  obtain ⟨cx, -, -, hk, ha⟩ := h
  exact ⟨hk.frame.1, hk.frame.2, ha.sp8 hk, ha.hi16, ha.sp16⟩

/-- Every reserved byte below an activation lies at or above its frame's end. -/
theorem Chain.above {hi base : Nat} {stk : List Flat.FFrame} {ctl : List Ctl} {m : DataMem} {cs : CSave}
    (h : Chain P L I prog exts eret hi base stk ctl m cs) : ∀ a, Flat.StackReserved stk base a → hi ≤ a := by
  induction h with
  | internal hra hres hsl hhi hch ih =>
    rename_i hi base x k env stk ctl m cs c jr
    intro a ha
    obtain ⟨h1, h2, -, -, -⟩ := hres.frame
    have := frameBase_le base
    simp only [Flat.StackReserved] at ha
    rcases ha with ha | ha
    · omega
    · have := ih a ha; rw [overhead_eq] at h2; omega
  | top => intro a ha; simp [Flat.StackReserved] at ha
  | pending hra hsv hcs hle hp hch ih =>
    rename_i hi base x k env stk ctl m cs sv sv' c jr
    intro a ha
    obtain ⟨-, -, hres, -⟩ := hp
    obtain ⟨h1, h2, -, -, -⟩ := hres.frame
    simp only [Flat.StackReserved] at ha
    rcases ha with ha | ha | ha
    · omega
    · omega
    · have := ih a ha; rw [overhead_eq] at h2; omega

/-- The chain only depends on the bytes from `X` on that are reserved or
are the current activation's return address. -/
theorem Chain.congr {hi base : Nat} {stk : List Flat.FFrame} {ctl : List Ctl} {m : DataMem} {cs : CSave}
    (h : Chain P L I prog exts eret hi base stk ctl m cs) {m' : DataMem} {X : Nat} (hX : X + 8 ≤ hi)
    (hm : ∀ a, (byte m' a).isSome = (byte m a).isSome)
    (heq : ∀ a, X ≤ a → (hi - 8 ≤ a ∧ a < hi ∨ Flat.StackReserved stk base a) → byte m' a = byte m a) :
    Chain P L I prog exts eret hi base stk ctl m' cs := by
  induction h generalizing X with
  | internal hra hres hsl hhi hch ih =>
    rename_i hi base x k env stk ctl m cs c jr
    obtain ⟨h1, h2, h8, h16, h16'⟩ := hres.frame
    have hfb := frameBase_le base
    have hov := overhead_eq c.fi
    refine .internal (hra.congr fun b h1 h2 => heq b (by omega) (Or.inl ⟨by omega, by omega⟩)) hres
      (hsl.congr (fun a ha1 ha2 => heq a (by omega) (Or.inr (by simp only [Flat.StackReserved]; omega))) hm)
      hhi (ih (X := X) (by omega) hm fun a ha1 ha2 => heq a ha1 (Or.inr ?_))
    simp only [Flat.StackReserved]
    rcases ha2 with ha2 | ha2
    · left; omega
    · right; exact ha2
  | top hra hsv hcs hb =>
    exact .top (hra.congr fun b h1 h2 => heq b (by omega) (Or.inl ⟨by omega, by omega⟩)) hsv hcs hb
  | pending hra hsv hcs hle hp hch ih =>
    rename_i hi base x k env stk ctl m cs sv sv' c jr
    obtain ⟨hsr, hra', hres, hsl⟩ := hp
    obtain ⟨h1, h2, h8, h16, h16'⟩ := hres.frame
    have hfb := frameBase_le base
    have hfb' := frameBase_ge base h8
    have hov := overhead_eq c.fi
    refine .pending (hra.congr fun b h1 h2 => heq b (by omega) (Or.inl ⟨by omega, by omega⟩)) hsv hcs hle
      ⟨hsr, hra'.congr fun b hb1 hb2 => heq b (by omega) (Or.inr (by simp only [Flat.StackReserved]; omega)), hres,
        hsl.congr (fun a ha1 ha2 => heq a (by omega) (Or.inr (by simp only [Flat.StackReserved]; omega))) hm⟩
      (ih (X := X) (by omega) hm fun a ha1 ha2 => heq a ha1 (Or.inr ?_))
    simp only [Flat.StackReserved]
    rcases ha2 with ha2 | ha2
    · right; left; omega
    · right; right; exact ha2

/-- A wait state's call stack only depends on the reserved bytes from `X` on. -/
theorem Wait.congr {stk : List Flat.FFrame} {sp : Nat} {ctl : List Ctl} {m m' : DataMem}
    (h : Wait P L I prog exts eret stk sp ctl m) {X : Nat} (hX : ∀ sv ctl', ctl = .ext sv :: ctl' → X ≤ sv.rsp.toNat)
    (hm : ∀ a, (byte m' a).isSome = (byte m a).isSome)
    (heq : ∀ a, X ≤ a → Flat.StackReserved stk sp a → byte m' a = byte m a) :
    Wait P L I prog exts eret stk sp ctl m' := by
  cases stk with
  | nil => exact h
  | cons fr stk =>
    cases fr with
    | internal => exact h.elim
    | pending x k env =>
    obtain ⟨c, jr, sv, ctl', hctl, ⟨hsr, hra, hres, hsl⟩, hch⟩ := h
    subst hctl
    have hXs := hX sv ctl' rfl
    obtain ⟨h1, h2, h8, h16, h16'⟩ := hres.frame
    have hfb := frameBase_le sp
    have hfb' := frameBase_ge sp h8
    have hov := overhead_eq c.fi
    have hA : ∀ b, sv.rsp.toNat ≤ b → b < sv.rsp.toNat + 8 → byte m' b = byte m b := by
      intro b hb1 hb2
      refine heq b (by omega) ?_
      simp only [Flat.StackReserved]; left; constructor <;> omega
    have hB : ∀ a, sp + c.depth ≤ a → a < sp + c.depth + c.fi.overhead - 8 → byte m' a = byte m a := by
      intro a ha1 ha2
      refine heq a (by omega) ?_
      simp only [Flat.StackReserved]; right; left; constructor <;> omega
    refine ⟨c, jr, sv, ctl', rfl, ⟨hsr, hra.congr hA, hres, hsl.congr hB hm⟩,
      hch.congr (X := X) (by omega) hm fun a ha1 ha2 => heq a ha1 ?_⟩
    simp only [Flat.StackReserved]
    rcases ha2 with ha2 | ha2
    · right; left; omega
    · right; right; exact ha2

end

end VerifiedCC.Spike.CodegenProof
