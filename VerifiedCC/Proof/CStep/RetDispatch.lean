/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.RetMem
import VerifiedCC.Proof.CStep.Jump

/-!
# The dispatch of a return into a caller of the units

A return into a caller of the units (a `.ret` state over a
`Frame.internal`) is chosen by the returning function's result type:
`Step.retInternal` when its result is not returned in memory (`retInMem`
false), the `Step.retInternalMem` family (`retInternalMem`,
`retInternalMemMissing`, `retInternalMemRefused`,
`retInternalMemShareUB`) when it is, at the activation's result object
(`Act.resDest`).

* **The two never both apply** (`ret_notMem_steps`, `ret_mem_steps`): with
  `retInMem` false every step of the return is `retInternal`'s or
  undefined; with it true every step is the memory path, at a result
  object, refused there, or undefined.
* **The memory path always has its result object** (`RetDests.star`):
  in every state reachable in the open semantics (`openInit`, `Star`),
  every activation, the current one and every suspended frame's, whose
  function returns its result in memory has a result object
  (`DestOK`). A return into a caller of the units with `retInMem` true
  and no result object, which the memory path cannot take, is so never
  reached: an internal call of such a function is
  `CallStep.internalMem` or `CallStep.internalMemVol`, which provide the
  object, and a call in from the environment provides one
  (`InArgs.mem`).

Untrusted: this file proves facts of the step relation, used by no
statement.
-/

namespace VerifiedCC.Proof.CStep

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Sem

variable {L : Linked}

/-- **An activation whose function returns its result in memory has a
result object.** -/
def DestOK (L : Linked) (a : Act) : Prop :=
  retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = true → a.resDest.isSome

/-- `DestOK` reads only the activation's unit, function and result
object. -/
theorem DestOK.congr {a a' : Act} (hu : a'.unit = a.unit) (hf : a'.fn = a.fn) (hr : a'.resDest = a.resDest)
    (h : DestOK L a) : DestOK L a' := by
  intro hm; rw [hu, hf] at hm; rw [hr]; exact h hm

/-- An activation whose function does not return its result in memory
meets `DestOK`. -/
theorem destOK_of_notMem {a : Act} (h : retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = false) :
    DestOK L a := fun h' => by rw [h] at h'; cases h'

/-- A type that is no structure or union once made non-atomic is not
returned in memory. -/
theorem retInMem_of_nonAtomic {T : Target} {cs : Array Composite} {es : Array EnumInfo} {t : CType}
    (h : ∀ c, t.nonAtomic ≠ .composite c) : retInMem T cs es t = false :=
  retInMem_of_notComp fun c hc => h c (by rw [hc]; rfl)

/-- Allocating a block's objects keeps the activation's unit, function
and result object. -/
theorem allocLocals_ret {a : Act} {m : Mem} {xs : List String} {a' : Act} {m' : Mem} {bs : List BlockId}
    (h : AllocLocals L a m xs a' m' bs) : a'.unit = a.unit ∧ a'.fn = a.fn ∧ a'.resDest = a.resDest := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ _ _ ih => exact ih

/-- So does binding parameters. -/
theorem bindParams_ret {a : Act} {m : Mem} {ps : List Param} {vs : List Val} {a' : Act} {m' : Mem}
    {bs : List BlockId} (h : BindParams L a m ps vs a' m' bs) :
    a'.unit = a.unit ∧ a'.fn = a.fn ∧ a'.resDest = a.resDest := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ _ _ _ ih | consFlt _ _ _ _ _ _ _ _ _ _ _ ih | consAgg _ _ _ _ _ _ _ _ ih => exact ih

theorem DestOK.allocLocals {a a' : Act} {m m' : Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs)
    (ha : DestOK L a) : DestOK L a' :=
  let ⟨hu, hf, hr⟩ := allocLocals_ret h; ha.congr hu hf hr

theorem DestOK.bindParams {a a' : Act} {m m' : Mem} {ps vs bs} (h : BindParams L a m ps vs a' m' bs)
    (ha : DestOK L a) : DestOK L a' :=
  let ⟨hu, hf, hr⟩ := bindParams_ret h; ha.congr hu hf hr

theorem DestOK.enter {a a' : Act} {m m' : Mem} {fs : List PathFrame} {k k' : Cont} (h : Enter L a m fs k a' m' k')
    (ha : DestOK L a) : DestOK L a' :=
  Enter.allocs (P := fun a _ => DestOK L a) (fun hal ha => ha.allocLocals hal) h ha

/-- The activation of a suspended frame. -/
def frameAct : Frame → Act
  | .internal _ _ _ a | .pending _ _ _ _ _ _ _ a | .asm _ _ _ _ _ _ a => a

/-- **Every activation of the state meets `DestOK`.** -/
def RetDests (L : Linked) : State → Prop
  | .stmt _ _ a stk _ | .expr _ _ _ a stk _ | .ret _ _ a stk _ => DestOK L a ∧ ∀ f ∈ stk, DestOK L (frameAct f)
  | .wait stk _ => ∀ f ∈ stk, DestOK L (frameAct f)
  | .wrong | .envWrong | .halted | .trapped | .refused => True
  | .emit _ s => RetDests L s

theorem frames_recordEv {stk : List Frame} (h : ∀ f ∈ stk, DestOK L (frameAct f)) (ev : Event) :
    ∀ f ∈ recordEv stk ev, DestOK L (frameAct f) := by
  match stk, h with
  | [], h => exact h
  | .internal e c k a :: stk, h =>
    intro g hg
    simp only [recordEv, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact h (.internal e c k a) List.mem_cons_self
    · exact frames_recordEv (fun f hf => h f (List.mem_cons_of_mem _ hf)) ev g hg
  | .pending f args hist rt e c k a :: stk, h =>
    intro g hg
    simp only [recordEv, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact h (.pending f args hist rt e c k a) List.mem_cons_self
    · exact h g (List.mem_cons_of_mem _ hg)
  | .asm info ins hist rs ds k a :: stk, h =>
    intro g hg
    simp only [recordEv, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact h (.asm info ins hist rs ds k a) List.mem_cons_self
    · exact h g (List.mem_cons_of_mem _ hg)

theorem frames_recordEvs {stk : List Frame} (h : ∀ f ∈ stk, DestOK L (frameAct f)) :
    ∀ evs : List Event, ∀ f ∈ evs.foldl recordEv stk, DestOK L (frameAct f)
  | [] => h
  | ev :: evs => frames_recordEvs (frames_recordEv h ev) evs

/-- A call in starts an activation that meets `DestOK`: the result object
it provides exists exactly for a result returned in memory
(`InArgs`). -/
theorem destOK_inArgs {m : Mem} {u : Nat} {d : FunctionDecl} {body : FunctionBody} {args : List AbiVal}
    {m₂ : Mem} {vs : List Val} {dest : Option Ptr} (h : InArgs L m u d body args m₂ vs dest) :
    DestOK L (Act.startIn u d body dest) := by
  cases h with
  | scalar hr => exact fun h' => by simp only [Act.startIn, Act.start] at h'; rw [hr] at h'; cases h'
  | mem => exact fun _ => rfl

/-- **Every step keeps `RetDests`**, whatever the units. -/
theorem RetDests.step {E : EnvSpec} {log : List Event} {s s' : State} {l : Option Event}
    (h : Step L E log s l s') (hs : RetDests L s) : RetDests L s' := by
  cases h with
  | block hal => exact ⟨hs.1.allocLocals hal, hs.2⟩
  | call _ hc =>
    cases hc with
    | placeRefused | placeMemRefused => trivial
    | internal _ _ _ _ _ _ _ _ _ _ _ _ _ hrm hb | internalVol _ _ _ _ _ _ _ _ _ _ _ _ _ hrm hb =>
      refine ⟨(destOK_of_notMem (a := Act.start _ _ _) hrm).bindParams hb, fun f hf => ?_⟩
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hs.1
      · exact hs.2 f hf
    | internalMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb | internalMemVol _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb =>
      refine ⟨(show DestOK L (Act.startIn _ _ _ (some _)) from fun _ => rfl).bindParams hb, fun f hf => ?_⟩
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hs.1
      · exact hs.2 f hf
    | internalVa _ _ _ _ _ _ _ _ _ hnc _ _ _ hb =>
      have hd := (destOK_of_notMem (a := Act.start _ _ _) (retInMem_of_nonAtomic hnc)).bindParams hb
      refine ⟨hd, fun f hf => ?_⟩
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hs.1
      · exact hs.2 f hf
    | external | externalMem =>
      intro f hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hs.1
      · exact hs.2 f hf
  | retInternal | retInternalMem | retInternalMemMissing =>
    exact ⟨hs.2 _ (List.mem_cons_self ..), fun f hf => hs.2 f (List.mem_cons_of_mem _ hf)⟩
  | retOut | retOutMem | retOutMemMissing => exact frames_recordEv hs.2 _
  | vol => exact ⟨hs.1, frames_recordEv hs.2 _⟩
  | volRMW => exact ⟨hs.1, frames_recordEvs hs.2 _⟩
  | atomicVol => exact ⟨hs.1, frames_recordEv hs.2 _⟩
  | initZeroVol | initVol => exact ⟨hs.1, frames_recordEv hs.2 _⟩
  | extRet => exact ⟨hs _ (List.mem_cons_self ..), fun f hf => hs f (List.mem_cons_of_mem _ hf)⟩
  | callIn _ _ _ _ hia _ hb | callInVol _ _ _ _ hia _ hb =>
    exact ⟨(destOK_inArgs hia).bindParams hb, frames_recordEv hs _⟩
  | @envStep f₀ args hist rt e c k a stk m ops m₁ =>
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hs (.pending f₀ args hist rt e c k a) List.mem_cons_self
    · exact hs f (List.mem_cons_of_mem _ hf)
  | gotoS _ _ _ hen | switchV _ hen | gotoInS _ _ _ hen => exact ⟨hs.1.enter hen, hs.2⟩
  | stmtExprS _ _ hal => exact ⟨hs.1.allocLocals hal, hs.2⟩
  | asmEnter | asmS0 =>
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hs.1
    · exact frames_recordEv hs.2 _ f hf
  | asmRet => exact ⟨hs _ (List.mem_cons_self ..), frames_recordEv (fun f hf => hs f (List.mem_cons_of_mem _ hf)) _⟩
  | @asmStep info ins hist rs ds k a stk m ops m₁ =>
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hs (.asm info ins hist rs ds k a) List.mem_cons_self
    · exact hs f (List.mem_cons_of_mem _ hf)
  | _ => first | trivial | exact hs | (split <;> exact hs)

/-- **In every reachable state every activation meets `DestOK`**: from
an initial state of the open semantics (`openInit`), along every
execution. -/
theorem RetDests.star {E : EnvSpec} {c₀ c : State × List Event} {tr : List Event} (h₀ : openInit L c₀)
    (h : Star (openLTS L E) c₀ tr c) : RetDests L c.1 := by
  have hi : RetDests L c₀.1 := by
    obtain ⟨-, -, m, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := h₀ <;> rw [he]
    · intro f hf; cases hf
    · trivial
  clear h₀
  induction h with
  | refl => exact hi
  | step h₁ _ ih => exact ih (RetDests.step h₁.1 hi)

/-- **A reachable return into a caller of the units whose function
returns its result in memory has a result object**, which
`Step.retInternalMem`'s family needs: a return with `retInMem` true and
no result object is never reached. -/
theorem ret_internal_dest {E : EnvSpec} {c₀ : State × List Event} {tr : List Event} {log : List Event}
    {v : Val} {k : Cont} {a : Act} {e : RExpr} {c : ExprCont} {k' : Cont} {a' : Act} {stk : List Frame} {m : Mem}
    (h₀ : openInit L c₀) (h : Star (openLTS L E) c₀ tr (.ret v k a (.internal e c k' a' :: stk) m, log))
    (hm : retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = true) : a.resDest.isSome :=
  (RetDests.star h₀ h).1 hm

/-! ### The two families never both apply -/

/-- **With the result not returned in memory, a return into a caller of
the units is `retInternal`'s or undefined**: no rule of the
`retInternalMem` family applies (each needs `retInMem` true). -/
theorem ret_notMem_steps {E : EnvSpec} {log : List Event} {v : Val} {k : Cont} {a : Act} {e : RExpr}
    {c : ExprCont} {k' : Cont} {a' : Act} {stk : List Frame} {m : Mem} {l : Option Event} {s : State}
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = false)
    (hs : Step L E log (.ret v k a (.internal e c k' a' :: stk) m) l s) :
    l = none ∧ (s = .wrong ∨
      ∃ fp e', PlugRet e (.hole fp) (.val v fp.settleCall) e' ∧ s = .expr e' c k' a' stk (m.freeAll k.scopes)) := by
  cases hs with
  | retInternal _ _ hp => exact ⟨rfl, .inr ⟨_, _, hp, rfl⟩⟩
  | retIndetUB | retNoreturnUB => exact ⟨rfl, .inl rfl⟩
  | retInternalMem h | retInternalMemMissing h | retInternalMemRefused h | retInternalMemShareUB h =>
    rw [hrm] at h; cases h
  | retOut hne | retOutUB hne | retOutShareUB hne | retOutMem hne | retOutMemMissing hne | retOutMemShareUB hne
    | retOutMemMissingShareUB hne | retOutMemGone hne | retOutRefused hne | retOutMemRefused hne
    | retOutMemMissingRefused hne => exact absurd rfl (hne _ _ _ _ _)

/-- **With the result returned in memory, a return into a caller of the
units is the memory path or undefined**: `retInternal` does not apply
(it needs `retInMem` false); every other step stores into the result
object, refuses at it, or (`retInternalMemMissing`, for the missing
value) resumes the caller without a store. -/
theorem ret_mem_steps {E : EnvSpec} {log : List Event} {v : Val} {k : Cont} {a : Act} {e : RExpr}
    {c : ExprCont} {k' : Cont} {a' : Act} {stk : List Frame} {m : Mem} {l : Option Event} {s : State}
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = true)
    (hs : Step L E log (.ret v k a (.internal e c k' a' :: stk) m) l s) :
    l = none ∧ (s = .wrong ∨ ∃ p, a.resDest = some p ∧ (s = .refused ∨ ∃ e', ∃ m₂ : Mem,
      (v = .void ∨ ∃ bs, v = .agg bs) ∧ s = .expr e' c k' a' stk (m₂.freeAll k.scopes))) := by
  cases hs with
  | retInternal h => rw [hrm] at h; cases h
  | retIndetUB | retNoreturnUB => exact ⟨rfl, .inl rfl⟩
  | retInternalMem _ hp hv => exact ⟨rfl, .inr ⟨_, hp, .inr ⟨_, _, .inr ⟨_, hv⟩, rfl⟩⟩⟩
  | retInternalMemMissing _ hp => exact ⟨rfl, .inr ⟨_, hp, .inr ⟨_, _, .inl rfl, rfl⟩⟩⟩
  | retInternalMemRefused _ hp => exact ⟨rfl, .inr ⟨_, hp, .inl rfl⟩⟩
  | retInternalMemShareUB => exact ⟨rfl, .inl rfl⟩
  | retOut hne | retOutUB hne | retOutShareUB hne | retOutMem hne | retOutMemMissing hne | retOutMemShareUB hne
    | retOutMemMissingShareUB hne | retOutMemGone hne | retOutRefused hne | retOutMemRefused hne
    | retOutMemMissingRefused hne => exact absurd rfl (hne _ _ _ _ _)

end VerifiedCC.Proof.CStep
