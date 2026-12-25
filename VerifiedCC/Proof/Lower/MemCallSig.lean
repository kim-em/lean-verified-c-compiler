/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimCallVa
import VerifiedCC.Proof.Lower.SimCallSig

/-!
# The signature of a call returned in memory

A call whose result is returned in memory is lowered at
`memCallType (callType fty args)`, and the definition it enters, at
`entryType`, which is `memCallType` of the type it is entered at
(`entryType_mem`): both are the type with a pointer to the result first
and as the result. Such a type's signature is its `void`-result type's
(`voidRet`) with a pointer first and as the result (`sigOf?_memCallType`).
So the two signatures agree when the `void`-result types' do, which the
cores of the scalar calls' lemmas give (`sig_proto`, `sig_def`,
`sig_old`, `sig_ptr`, `sig_noArg`), at the definition of type
`voidRet d.type` (`voidDecl`) and the call through `voidRet fty`: C's
checks of the call carry over to them (`compatTy_voidRet`,
`funCompat_voidRet`).

Owner: Quake Q5 PR C2-low-1b-iii-A.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend

/-- A function type with a `void` result, its qualifiers kept. -/
def voidRet : FunType → FunType
  | .mk (.mk _ q w) ps v p => .mk (.mk .void q w) ps v p

/-- The signature of a call returned in memory, from its `void`-result
type's: a pointer first and as the result. -/
def memSig (s : Sig) : Sig := { params := .ptr :: s.params, ret := some .ptr, fnParams := false :: s.fnParams }

/-- A definition, at its type's `void`-result type. -/
def voidDecl (d : FunctionDecl) : FunctionDecl := { d with type := voidRet d.type }

@[simp] theorem voidRet_params (f : FunType) : (voidRet f).params = f.params := by
  obtain ⟨⟨_, _, _⟩, _, _, _⟩ := f; rfl
@[simp] theorem voidRet_prototyped (f : FunType) : (voidRet f).prototyped = f.prototyped := by
  obtain ⟨⟨_, _, _⟩, _, _, _⟩ := f; rfl
@[simp] theorem voidRet_variadic (f : FunType) : (voidRet f).variadic = f.variadic := by
  obtain ⟨⟨_, _, _⟩, _, _, _⟩ := f; rfl

theorem defType_voidDecl (d : FunctionDecl) (b : FunctionBody) :
    Slice.defType (voidDecl d) b = voidRet (Slice.defType d b) := by
  obtain ⟨_, _, ⟨⟨_, _, _⟩, _, _, p⟩⟩ := d
  cases p <;> rfl

theorem callType_voidRet (f : FunType) (args : Array Ast.Expr) :
    Slice.callType (voidRet f) args = voidRet (Slice.callType f args) := by
  obtain ⟨⟨_, _, _⟩, _, v, p⟩ := f
  cases v <;> cases p <;> rfl

theorem unprotoIndirectOk_voidRet (f : FunType) (args : Array Ast.Expr) :
    Slice.unprotoIndirectOk (voidRet f) args = Slice.unprotoIndirectOk f args := by
  simp [Slice.unprotoIndirectOk]

theorem compatTy_voidRet {L : C.Linked} {u₁ u₂ : Nat} {f g : FunType}
    (h : L.CompatTy u₁ u₂ (.function f) (.function g)) :
    L.CompatTy u₁ u₂ (.function (voidRet f)) (.function (voidRet g)) := by
  obtain ⟨R, h₁, h₂, h⟩ := h
  refine ⟨R, h₁, h₂, ?_⟩
  revert h
  obtain ⟨⟨t, q, w⟩, ps, v, p⟩ := f
  obtain ⟨⟨t', q', w'⟩, ps', v', p'⟩ := g
  simp only [voidRet, C.tyCompatIn, C.funCompatIn, C.qtCompatIn, Bool.and_eq_true, Bool.and_true]
  exact fun h => ⟨h.1.1, h.2⟩

theorem funCompat_voidRet {f g : FunType} (h : C.funCompat f g = true) : C.funCompat (voidRet f) (voidRet g) = true := by
  revert h
  obtain ⟨⟨t, q, w⟩, ps, v, p⟩ := f
  obtain ⟨⟨t', q', w'⟩, ps', v', p'⟩ := g
  simp only [voidRet, C.funCompat, C.qtCompat, C.tyCompat, Bool.and_eq_true, Bool.and_true]
  exact fun h => ⟨h.1.1, h.2⟩

/-- **The signature of a type with a pointer to its result first and as
its result** (`memCallType`) is its `void`-result type's, so extended. -/
theorem sigOf?_memCallType {es : Array EnumInfo} {T : Target} {fl : Bool} (f : FunType)
    (hr : ∀ g, f.ret.ty ≠ .function g) :
    sigOf? es T (memCallType f) fl = (sigOf? es T (voidRet f) fl).map memSig := by
  obtain ⟨⟨t, q, w⟩, ps, v, p⟩ := f
  have hf : isFnPtr (.pointer (.mk t q w)) = false := by
    cases t <;> simp_all [isFnPtr, FunType.ret, QualType.ty]
  have hp : ∀ x, sigStyOf? es T (.pointer x) fl = some .ptr := fun x => by cases fl <;> rfl
  unfold sigOf?
  simp only [memCallType, voidRet, FunType.params, FunType.ret, List.mapM_cons, fnMarks, List.map_cons]
  cases ps.mapM (fun q => sigStyOf? es T q.ty fl) <;> simp [memSig, hf, hp, QualType.ty]

/-- `entryType` of a definition returned in memory is `memCallType` of the
type it is entered at. -/
theorem entryType_mem {T : Target} {P : UnitView} {f : FunctionDecl} {b : FunctionBody}
    (hm : C.retInMem T P.composites P.enums f.type.ret.ty = true) :
    entryType T P f b = memCallType (Slice.defType f b) := by
  have hr := Slice.defType_ret f b
  unfold entryType memCallType
  simp only [hm, ↓reduceIte]
  revert hr
  cases Slice.defType f b
  intro hr
  simp only [FunType.ret] at hr ⊢
  rw [hr]

/-- **The signature of a definition returned in memory**: its
`void`-result type's, with a pointer first and as the result. -/
theorem funcMem_sig {P : Program} {d : FunctionDecl} {body : FunctionBody} {fl : Bool} {fn : Lc.Func}
    (hf : Lower.func Target.x86_64_linux P.view d body fl = .ok fn)
    (hm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = true) :
    ∃ s, sigOf? P.enums Target.x86_64_linux (Slice.defType (voidDecl d) body) fl = some s ∧ fn.sig = memSig s := by
  rw [func_eq_mem hm] at hf
  obtain ⟨-, -, sig, -, -, -, hsig, -, -, hfs, -⟩ := funcMem_inv hf
  have hm' : C.retInMem Target.x86_64_linux P.view.composites P.view.enums d.type.ret.ty = true := by
    rw [LeanCFrontend.Ast.Program.view_composites, LeanCFrontend.Ast.Program.view_enums]; exact hm
  obtain ⟨c, hc⟩ := C.comp_of_retInMem hm
  rw [entryType_mem hm', sigOf?_memCallType _ (by rw [Slice.defType_ret, hc]; nofun),
    LeanCFrontend.Ast.Program.view_enums, Option.map_eq_some_iff] at hsig
  obtain ⟨s, hs, rfl⟩ := hsig
  exact ⟨s, by rw [defType_voidDecl]; exact hs, hfs⟩

/-- **The signature of a call returned in memory**: its `void`-result
type's, with a pointer first and as the result. -/
theorem callMem_sig {es : Array EnumInfo} {fl : Bool} {fty : FunType} {cargs : Array Ast.Expr} {sig : Sig}
    (hr : ∀ g, fty.ret.ty ≠ .function g)
    (h : sigOf? es Target.x86_64_linux (memCallType (Slice.callType fty cargs)) fl = some sig) :
    ∃ s, sigOf? es Target.x86_64_linux (Slice.callType (voidRet fty) cargs) fl = some s ∧ sig = memSig s := by
  rw [sigOf?_memCallType _ (by rw [Slice.callType_ret]; exact hr), Option.map_eq_some_iff] at h
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s, by rw [callType_voidRet]; exact hs, rfl⟩

end VerifiedCC.Proof.Lower
