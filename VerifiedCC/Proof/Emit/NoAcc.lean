/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Access
import VerifiedCC.Backend.X64.Seq

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

def NoAccDir (d : Directive) : Prop :=
  ∀ (L : Kraken.Labels) (R : SymbolResolver) (P : Perms) (s : MachineData) (p : Std.Rco Int64)
    (f : MachineData → MachineState) (g : Int64 → MachineData → MachineState),
    AccA P (fun _ => False) (letI := L; letI := R; d.interp s p (fun x => .done (f x)) (fun pc x => .done (g pc x)))

@[simp] theorem accA_ite {P : Perms} {A : DataAccess → Prop} {c : Prop} [Decidable c] {t e : Effects} :
    AccA P A (if c then t else e) ↔ (c → AccA P A t) ∧ (¬ c → AccA P A e) := by
  split <;> simp_all

theorem accA_done {P : Perms} {A : DataAccess → Prop} {s : MachineState} : AccA P A (.done s) = True := rfl
theorem accA_exec {P : Perms} {A : DataAccess → Prop} {sp : Std.Rco Int64} {ok : Unit → Effects} :
    AccA P A (.require_exec_access sp ok) = (P.exec sp → AccA P A (ok ())) := rfl
theorem accA_undefined {P : Perms} {A : DataAccess → Prop} {α : Type} [Kraken.NondetSupportingType α]
    {g : α → Effects} : AccA P A (Kraken.Effects.undefined g) = ∀ a, AccA P A (g a) := rfl

macro "noacc" : tactic => `(tactic| (
  intro L R P s p f g
  simp only [isse, toX, fromX, ofX, fbinOp, ucomiOp, cvtsiOp, cvttOp, x13, x14, x15, movImm, movReg, leaLabel,
    Directive.interp, Instr.interp, i64, Operation.interp, Operand.interp, AvxOperation.interp,
    AvxRegOrMem.interpScalar, MachineData.sseScalar, MachineData.setAvxLegacyReg,
    RegOrMem.interp, Reg.interp, MachineData.set, MachineData.setReg, r64, set_low64, get_low64]
  repeat' (first
    | (rw [accA_exec]; intro _)
    | (rw [accA_undefined]; intro _)
    | (rw [accA_ite]; exact ⟨fun _ => ?_, fun _ => ?_⟩)
    | (rw [accA_done]; exact trivial)
    | exact trivial
    | split)))

/-- Every directive of the code makes no data access. -/
def NoAccCode : Code → Prop
  | [] => True
  | d :: ds => NoAccDir d ∧ NoAccCode ds

theorem NoAccCode.cons {d : Directive} {ds : Code} (hd : NoAccDir d) (hds : NoAccCode ds) : NoAccCode (d :: ds) :=
  ⟨hd, hds⟩

theorem NoAccCode.append : ∀ {a b : Code}, NoAccCode a → NoAccCode b → NoAccCode (a ++ b)
  | [], _, _, hb => hb
  | _ :: _, _, ⟨hd, ha⟩, hb => ⟨hd, NoAccCode.append ha hb⟩

macro "noacc_code" : tactic => `(tactic| (
  simp only [NoAccCode, List.cons_append, List.nil_append, List.append_nil, and_true]
  and_intros
  all_goals first | trivial | noacc))

/-! ### Lifting register-only code to `SeqWpA` -/

section Lift
variable {I : Image} {F : Fault → Prop} {A : DataAccess → Prop}

/-- A directive that makes no data access meets `AccA` for any condition. -/
theorem NoAccDir.accA [L : Kraken.Labels] [R : SymbolResolver] {d : Directive} (hn : NoAccDir d) (P : Perms)
    (s : MachineData) (p : Std.Rco Int64) (f : MachineData → MachineState) (g : Int64 → MachineData → MachineState) :
    AccA P A (d.interp s p (fun x => .done (f x)) (fun pc x => .done (g pc x))) :=
  AccA.mono (fun _ h => h.elim) (hn L R P s p f g)

/-- `WpF` of a directive that makes no data access is `WpA`. -/
theorem wpA_noAcc [Kraken.Labels] [SymbolResolver] {d : Directive} (hn : NoAccDir d) {m : DataMem}
    {Q : MachineState → Prop} {s : MachineData} {p : Std.Rco Int64} {f : MachineData → MachineState}
    {g : Int64 → MachineData → MachineState}
    (h : WpF I m F Q (d.interp s p (fun x => .done (f x)) (fun pc x => .done (g pc x)))) :
    WpA I m A F Q (d.interp s p (fun x => .done (f x)) (fun pc x => .done (g pc x))) :=
  ⟨h, hn.accA _ s p f g⟩

theorem Step1.toA {pc : Int64} {c : Kraken.Sized Directive} {k : MachineData → Prop} {s : MachineData}
    (hn : NoAccDir c.directive) (h : Step1 I F pc c k s) : Step1A I F A pc c k s :=
  ⟨h, @NoAccDir.accA A I.exe.labels I.exe.resolver _ hn _ s _ _ _⟩

/-- **Register-only code**: `SeqWp` of code none of whose directives
makes a data access is `SeqWpA`, for any condition. -/
theorem SeqWp.toA_noAcc {Q : MachineData → Prop} :
    ∀ {code : Code} {pc : Int64} {s : MachineData}, NoAccCode code →
      SeqWp I F Q pc (sized code) s → SeqWpA I F A Q pc (sized code) s
  | [], _, _, _, h => h
  | _ :: _, _, _, ⟨hd, hds⟩, h => Step1.toA hd (Step1.mono (fun _ hx => SeqWp.toA_noAcc hds hx) h)

end Lift

example (R S : Reg64) : NoAccDir (i64 (.add (.reg (r64 R)) (.reg (r64 S)))) := by noacc
example (op : Mx.Alu) (w : IR.Bits) : NoAccCode (aluCore op w) := by
  cases op <;> cases w <;> simp only [aluCore, aluCore.zextSmall, zext, kw, rw, r32] <;> noacc_code
example (w : IR.Bits) : NoAccCode (cmpCore w) := by
  cases w <;> simp only [cmpCore, kw, rw] <;> noacc_code

end VerifiedCC.Proof.Emit
