/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachVCG

/-!
# A function entry with a typedef'd integer parameter, on `Reach`

`reach_vcg_entry` takes a parameter whose type is a typedef'd `int`
(`written := some "myint"`, as nauty's `boolean`): `IntParam.x86` accepts
any spelling, so `ParamsOK` holds and the body runs on the frame of the
parameter's slot, `I` holding there.
-/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

def myintTy : QualType := .mk (.int .int) {} (some "myint")

def myintParam : Param := { var := { name := "n", type := myintTy, align := 4, loc := default }, incoming := myintTy }

theorem myintParam_ok : IntParam Target.x86_64_linux myintParam 4 true :=
  IntParam.x86 rfl rfl rfl (by simp [x86Ints])

theorem typedefEntryReach {L : Linked} {E : EnvSpec} (hT : L.target = .x86_64_linux)
    {I W Q : State × List Event → Prop} {log : List Event} {u : Nat} {m : Mem} {A₀ : Act} {s : Stmt} {k : Cont}
    {stk : List Frame} (hok : MemOK m) {x : Int} (hx : Fits true 4 x)
    (hv : declVol ⟨L, bindFrom A₀ ["n"] m.next⟩ (.local "n") = false)
    (hI : I (.stmt s k (bindFrom A₀ ["n"] m.next) stk (pushArgs (L.declTy u) m [myintParam] [.int x]), log))
    (h : ∀ M', Fr L m (bindFrom A₀ ["n"] m.next) [⟨m.next, 1, [⟨"n", m.next, .int 4 true 4, .int x⟩]⟩] M' →
      I (.stmt s k (bindFrom A₀ ["n"] m.next) stk M', log) →
      Reach (openLTS L E) I W Q (.stmt s k (bindFrom A₀ ["n"] m.next) stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt s k (bindFrom A₀ ["n"] m.next) stk (pushArgs (L.declTy u) m [myintParam] [.int x]), log) :=
  reach_vcg_entry (xs := ["n"]) hok rfl rfl (by simp)
    (ParamsOK.consInt (hT ▸ myintParam_ok) hx hv ParamsOK.nil') hI (fun M' _ hF => h M' (by simpa [namedSlots, svOf] using hF))

end VerifiedCC.Logic.VCG.Examples
