/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCCSpec.Frontend.Typed
import VerifiedCC.Proof.CStep.ResDestSteps

/-!
# Results returned in memory, excluded for the units

In a covered x86-64 call in, the C semantics returns a structure result
that `retInMem` puts in memory to the environment through the object the call in provides (`retInMem`,
`InArgs.mem`, `Act.resDest`, `Step.retOutMem`; psABI §3.2.3). No
function of the slice returns a structure or union, so for its
definitions the call in has the scalar arguments and no result object:
the one-line exclusions the proofs use.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- A type that is no structure or union is not returned in memory. -/
theorem retInMem_of_notComp {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {t : CType} (h : ∀ c, t ≠ .composite c) :
    retInMem T cs es t = false := by
  cases t <;> simp only [retInMem]
  exact absurd rfl (h _)

/-- A type returned in memory is a `.composite` type. `retInMem`
refuses unions, so in the current memory-result case it is a structure.
-/
theorem comp_of_retInMem {T : Target} {cs : Array Composite} {es : Array EnumInfo} {t : CType} (h : retInMem T cs es t = true) :
    ∃ c, t = .composite c := by
  cases t <;> simp [retInMem] at h
  exact ⟨_, rfl⟩

/-- **A result the model returns in memory is more than 16 bytes**:
`retInMem` asks the structure's size to exceed 16, and its object size
is that size (`objSize`, `compSize`). This is the model's narrower rule:
psABI §3.2.3 puts more in memory, such as a structure with unaligned
members, which `retInMem` does not cover. -/
theorem objSize_gt16_of_retInMem {T : Target} {cs : Array Composite} {es : Array LeanCFrontend.Ast.EnumInfo} {t : CType} {n : Nat}
    (h : retInMem T cs es t = true) (hn : objSize T cs es t = some n) : 16 < n := by
  obtain ⟨c, rfl⟩ := comp_of_retInMem h
  simp only [objSize, compSize] at hn
  simp only [retInMem] at h
  cases hd : cs[c]? with
  | none => rw [hd] at hn; cases hn
  | some d =>
    rw [hd] at hn h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    simp only [h.2.1.2, ite_true, Option.some.injEq] at hn
    omega

/-- The start of a call in without a result object is `Act.start`. -/
@[simp] theorem Act.startIn_none {u : Nat} {d : FunctionDecl} {body : FunctionBody} :
    Act.startIn u d body none = Act.start u d body := rfl

/-- The activation `Act.start` begins has no result object. -/
@[simp] theorem Act.start_resDest {u : Nat} {d : FunctionDecl} {body : FunctionBody} :
    (Act.start u d body).resDest = none := rfl

/-- The arguments of a call in to a definition whose result is not
returned in memory are its parameters', with no result object. -/
theorem InArgs.scalar_of_retInMem {L : Linked} {m : Mem} {u : Nat} {d : FunctionDecl} {body : FunctionBody}
    {args : List AbiVal} {m₂ : Mem} {vs : List Val} {dest : Option Ptr}
    (hr : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false) (h : InArgs L m u d body args m₂ vs dest) :
    OfAbiList L.target (L.comps u) (L.enums u) m (body.params.toList.map (·.incoming.ty.nonAtomic)) args m₂ vs ∧
      dest = none := by
  cases h with
  | scalar _ h => exact ⟨h, rfl⟩
  | mem hm => rw [hr] at hm; cases hm

/-- **The arguments of a call in to a definition whose result is no
structure or union** are its parameters', with no result object. -/
theorem InArgs.scalar_of_notComp {L : Linked} {m : Mem} {u : Nat} {d : FunctionDecl} {body : FunctionBody}
    {args : List AbiVal} {m₂ : Mem} {vs : List Val} {dest : Option Ptr}
    (hc : ∀ c, d.type.ret.ty ≠ .composite c) (h : InArgs L m u d body args m₂ vs dest) :
    OfAbiList L.target (L.comps u) (L.enums u) m (body.params.toList.map (·.incoming.ty.nonAtomic)) args m₂ vs ∧
      dest = none :=
  h.scalar_of_retInMem (retInMem_of_notComp hc)

/-- Whether or not the result is returned in memory, the parameters'
types have an `OfAbiList` derivation ending in `m₂` and `vs`, from some
argument list and memory that this lemma does not relate to `args` and
`m`. -/
theorem InArgs.params {L : Linked} {m : Mem} {u : Nat} {d : FunctionDecl} {body : FunctionBody}
    {args : List AbiVal} {m₂ : Mem} {vs : List Val} {dest : Option Ptr} (h : InArgs L m u d body args m₂ vs dest) :
    ∃ m' args', OfAbiList L.target (L.comps u) (L.enums u) m' (body.params.toList.map (·.incoming.ty.nonAtomic))
      args' m₂ vs := by
  cases h with
  | scalar _ h => exact ⟨_, _, h⟩
  | mem _ _ _ _ _ _ _ _ h => exact ⟨_, _, h⟩

/-- A call in with no arguments has no result object: its address
would be the first. -/
theorem InArgs.nil {L : Linked} {m : Mem} {u : Nat} {d : FunctionDecl} {body : FunctionBody}
    {m₂ : Mem} {vs : List Val} {dest : Option Ptr} (h : InArgs L m u d body [] m₂ vs dest) :
    OfAbiList L.target (L.comps u) (L.enums u) m (body.params.toList.map (·.incoming.ty.nonAtomic)) [] m₂ vs ∧
      dest = none := by
  cases h with
  | scalar _ h => exact ⟨h, rfl⟩

/-- And conversely. -/
theorem InArgs.of_notComp {L : Linked} {m : Mem} {u : Nat} {d : FunctionDecl} {body : FunctionBody}
    {args : List AbiVal} {m₂ : Mem} {vs : List Val}
    (hc : ∀ c, d.type.ret.ty ≠ .composite c)
    (h : OfAbiList L.target (L.comps u) (L.enums u) m (body.params.toList.map (·.incoming.ty.nonAtomic)) args m₂ vs) :
    InArgs L m u d body args m₂ vs none :=
  .scalar (retInMem_of_notComp hc) h

/-- The argument shapes of a call in to a definition whose result is not
returned in memory are its parameters'. -/
theorem inShapes_of_retInMem {L : Linked} {u : Nat} {d : FunctionDecl} {body : FunctionBody}
    (hr : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false) :
    inShapes L u d body =
      body.params.toList.map (fun p => tyShape L.target (L.comps u) (L.enums u) p.incoming.ty.nonAtomic) := by
  simp [inShapes, hr]

/-- The argument shapes of a call in to such a definition are its
parameters'. -/
theorem inShapes_of_notComp {L : Linked} {u : Nat} {d : FunctionDecl} {body : FunctionBody}
    (hc : ∀ c, d.type.ret.ty ≠ .composite c) :
    inShapes L u d body =
      body.params.toList.map (fun p => tyShape L.target (L.comps u) (L.enums u) p.incoming.ty.nonAtomic) := by
  simp [inShapes, retInMem_of_notComp hc]

/-- An activation with no pending result temporary (`Act.outDest`)
reads an external call's result as `OfAbiRet` does: the
memory-result branch of `ExtRetVal` needs a temporary. -/
theorem ExtRetVal.ofAbiRet_of_outDest {L : Linked} {m : Mem} {a : Act} {rt r m₂ v}
    (ho : a.outDest = none) (h : ExtRetVal L m a rt r m₂ v) :
    OfAbiRet L (L.comps a.unit) (L.enums a.unit) m rt.ty.nonAtomic r m₂ v := by
  unfold ExtRetVal at h
  split at h
  · obtain ⟨-, _, _, _, _, _, _, hp, -⟩ := h
    rw [ho] at hp; cases hp
  · exact h

/-- A result returned in registers (`retInMem` false) is read as
`OfAbiRet` reads it. -/
theorem extRetVal_iff_ofAbiRet {L : Linked} {m : Mem} {a : Act} {rt r m₂ v}
    (hr : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false) :
    ExtRetVal L m a rt r m₂ v ↔ OfAbiRet L (L.comps a.unit) (L.enums a.unit) m rt.ty.nonAtomic r m₂ v := by
  unfold ExtRetVal; simp [hr]

/-- Resetting an activation's absent result temporary changes nothing. -/
theorem Act.outDest_none_eq {a : Act} (h : a.outDest = none) : { a with outDest := none } = a := by
  cases a; cases h; rfl

/-- A call whose result is no structure or union passes no result
temporary (`CallStep.externalMem` needs `retInMem`). -/
theorem retInMem_call_false {T : Target} {cs : Array Composite} {es : Array LeanCFrontend.Ast.EnumInfo} {fty : FunType}
    (h : ∀ c, fty.ret.ty ≠ .composite c) : retInMem T cs es fty.ret.ty = false :=
  retInMem_of_notComp h

/-- `Typed.retMem`, the typing of `return x;` for a result returned in
memory, holds for no function whose result is no structure or union. -/
theorem typed_retMem_of_notComp {X : Frontend.Typed.Ctx} {ret : QualType} {e : Expr}
    (h : ∀ c, ret.ty ≠ .composite c) : Frontend.Typed.retMem X ret e = false := by
  unfold Frontend.Typed.retMem
  split
  · simp [retInMem_of_notComp h]
  · rfl

/-- `Typed.retMem` holds of no operand that is no structure or union. -/
theorem typed_retMem_of_eNotComp {X : Frontend.Typed.Ctx} {ret : QualType} {e : Expr}
    (h : ∀ c, e.ty.ty ≠ .composite c) : Frontend.Typed.retMem X ret e = false := by
  unfold Frontend.Typed.retMem
  split
  · rename_i t _ _
    simp only [Expr.ty] at h
    cases hb : (t.ty == ret.ty)
    · simp
    · rw [← beq_iff_eq.mp hb, retInMem_of_notComp h]; simp
  · rfl

/-- An external call's result (`ExtRetVal`): a value of `OfAbiRet`, or,
returned in memory, the bytes of the temporary (`Mem.LoadAgg`). -/
theorem ExtRetVal.elim {L : Linked} {m : Mem} {a : Act} {rt r m₂ v} {P : Mem → Mem → Prop}
    (h : ExtRetVal L m a rt r m₂ v)
    (h₁ : OfAbiRet L (L.comps a.unit) (L.enums a.unit) m rt.ty.nonAtomic r m₂ v → P m m₂)
    (h₂ : ∀ {n al p b off bs}, m.LoadAgg n al p b off m₂ bs → P m m₂) : P m m₂ := by
  unfold ExtRetVal at h
  split at h
  · obtain ⟨-, _, _, _, _, _, _, -, -, -, hl, -⟩ := h
    exact h₂ hl
  · exact h₁ h

/-- A result returned in memory is of more than 16 bytes (`retInMem`). -/
theorem retInMem_size {T : Target} {cs : Array Composite} {es : Array EnumInfo} {t : CType} {n : Nat}
    (h : retInMem T cs es t = true) (hn : objSize T cs es t = some n) : 16 < n := by
  cases t with
  | composite c =>
    simp only [retInMem, Bool.and_eq_true] at h
    simp only [objSize, compSize] at hn
    revert h hn
    cases cs[c]? with
    | none => simp
    | some d =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, and_imp]
      intro hn _ _ hc h₂
      rw [hc] at hn
      cases hn; exact h₂
  | _ => simp [retInMem] at h

end VerifiedCC.C
