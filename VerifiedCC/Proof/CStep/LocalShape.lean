/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.ShapeKeepStep

/-!
# The locals' blocks are objects, an integer local's at its declared alignment

**`StateShape s`**: every local an activation of `s` binds (the running
one's and the suspended frames') is bound to a block below `next`, of an
object kind (`Block.isObject`), with a declaration of that name among the
function's (the witness), and, when the witness has an integer type, at
the witness's alignment (`LocalVar.align`; where the names are distinct,
`Typed.func`, the witness is `Act.localVar`'s declaration, as
`vlaBound_init` uses; `AllocLocals` and `BindParams` allocate at it,
`localAlign`). Every step from a state where a VLA allocation binds no
integer local (`VlaAllocOk`) keeps it (`stateShape_step`): one that
keeps the activations keeps their blocks' shape (`shapeKeep_step`), and
the activations a step makes bind fresh blocks of that shape.

This is what the bound store of a VLA declarator (`Step.vlaBoundV`,
`Mem.Initialise`) needs of the bound's object for progress: it is an
object at the alignment of its `size_t` access (`Typed.boundObjOk`).
-/

namespace VerifiedCC.Proof.CStep

open VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem

/-- The declarations of an activation's function: parameters, then the
locals (`Act.localVar`'s list). -/
def Act.decls (a : Act) : List LeanCFrontend.Ast.LocalVar :=
  a.body.params.toList.map (·.var) ++ a.body.locals.toList

/-- The blocks an activation binds are objects below `next`, each with a
declaration of its name (the witness) and, when the witness has an
integer type, at the witness's alignment. -/
def ActShape (a : Act) (m : Mem) : Prop :=
  ∀ x b, a.locals x = some b → b < m.next ∧ ∃ blk, m.blocks b = some blk ∧ blk.isObject = true ∧
    ∃ lv ∈ Act.decls a, lv.name = x ∧ ((lv.type.ty matches .int _) = true → blk.align = lv.align)

def FrameShape (m : Mem) : Frame → Prop
  | .internal _ _ _ a | .pending _ _ _ _ _ _ _ a | .asm _ _ _ _ _ _ a => ActShape a m

def StkShape (m : Mem) (stk : List Frame) : Prop := ∀ f ∈ stk, FrameShape m f

/-- The shape of a state's activations. -/
def StateShape : State → Prop
  | .stmt _ _ a stk m | .expr _ _ _ a stk m | .ret _ _ a stk m => ActShape a m ∧ StkShape m stk
  | .wait stk m => StkShape m stk
  | .emit _ s => StateShape s
  | .wrong | .envWrong | .halted | .trapped | .refused => True

theorem ActShape.mono {a : Act} {m m' : Mem} (h : ActShape a m) (hk : ShapeKeep m m') : ActShape a m' := by
  intro x b hx
  obtain ⟨hlt, blk, hb, ho, lv, hlv, hn, hal⟩ := h x b hx
  obtain ⟨blk', hb', ha, hk', -, -⟩ := hk.2 b blk hlt hb
  refine ⟨Nat.lt_of_lt_of_le hlt hk.1, blk', hb', ?_, lv, hlv, hn, fun hi => ha.trans (hal hi)⟩
  simpa [Block.isObject, hk'] using ho

theorem FrameShape.mono {f : Frame} {m m' : Mem} (h : FrameShape m f) (hk : ShapeKeep m m') : FrameShape m' f := by
  cases f <;> exact ActShape.mono h hk

theorem StkShape.mono {stk : List Frame} {m m' : Mem} (h : StkShape m stk) (hk : ShapeKeep m m') : StkShape m' stk :=
  fun f hf => (h f hf).mono hk

theorem StkShape.cons {f : Frame} {stk : List Frame} {m : Mem} (h₁ : FrameShape m f) (h₂ : StkShape m stk) :
    StkShape m (f :: stk) := by
  intro g hg
  rcases List.mem_cons.1 hg with rfl | hg
  · exact h₁
  · exact h₂ g hg

theorem StkShape.head {f : Frame} {stk : List Frame} {m : Mem} (h : StkShape m (f :: stk)) : FrameShape m f :=
  h f (List.mem_cons_self ..)

theorem StkShape.tail {f : Frame} {stk : List Frame} {m : Mem} (h : StkShape m (f :: stk)) : StkShape m stk :=
  fun g hg => h g (List.mem_cons_of_mem _ hg)

theorem StkShape.recordEv {stk : List Frame} {m : Mem} (ev : Event) (h : StkShape m stk) :
    StkShape m (recordEv stk ev) := by
  match stk with
  | [] => exact h
  | .internal e c k a :: stk => exact StkShape.cons h.head (StkShape.recordEv ev h.tail)
  | .pending .. :: _ => exact StkShape.cons h.head h.tail
  | .asm .. :: _ => exact StkShape.cons h.head h.tail

theorem actShape_start (u d body) (m : Mem) : ActShape (Act.start u d body) m := by
  intro x b hx; cases hx

theorem actShape_startIn (u d body dest) (m : Mem) : ActShape (Act.startIn u d body dest) m := by
  intro x b hx; cases hx

/-- Binding `x` to a block allocated at the next block, of an object kind,
at the alignment of a declaration of `x` if it has an integer type. -/
theorem ActShape.bind_alloc {a : Act} {m : Mem} {x : String} {n al ty w o rl}
    (h : ActShape a m)
    (hal : ∃ lv ∈ Act.decls a, lv.name = x ∧ ((lv.type.ty matches .int _) = true → al = lv.align)) :
    ActShape (a.bind x (m.alloc n al ty (.object w) o rl).2) (m.alloc n al ty (.object w) o rl).1 := by
  have h' := h.mono (shk_alloc m n al ty (.object w) o rl)
  intro y b hy
  simp only [Act.bind] at hy
  split at hy
  · subst_vars; cases hy
    refine ⟨by simp, _, alloc_new .., rfl, ?_⟩
    obtain ⟨lv, hlv, hn, ha⟩ := hal
    exact ⟨lv, hlv, hn, ha⟩
  · exact h' y b hy

theorem localVar_decl {a : Act} {x : String} {lv : LeanCFrontend.Ast.LocalVar} (h : a.localVar x = some lv) :
    lv ∈ Act.decls a ∧ lv.name = x := by
  unfold Act.localVar at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem localAlign_int {T cs es} {lv : LeanCFrontend.Ast.LocalVar} (h : (lv.type.ty matches .int _) = true) :
    localAlign T cs es lv = lv.align := by
  unfold localAlign; split
  · next t _ e _ => rw [e] at h; cases h
  · rfl

theorem actShape_allocLocals {L : Linked} {a a' : Act} {m m' : Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs)
    (hs : ActShape a m) : ActShape a' m' := by
  induction h with
  | nil => exact hs
  | cons hlv _ _ _ ih =>
    refine ih (hs.bind_alloc ?_)
    obtain ⟨hm, hn⟩ := localVar_decl hlv
    exact ⟨_, hm, hn, fun hi => localAlign_int hi⟩

theorem actShape_enter {L : Linked} {a a' : Act} {m m' : Mem} {fs k k'} (h : Enter L a m fs k a' m' k')
    (hs : ActShape a m) : ActShape a' m' := by
  induction h with
  | nil => exact hs
  | block ha _ ih => exact ih (actShape_allocLocals ha hs)
  | _ => simp_all

/-- `BindParams` binds parameters of the activation's function, each at
its declared alignment. -/
theorem actShape_bindParams {L : Linked} {a a' : Act} {m m' : Mem} {ps vs bs} (h : BindParams L a m ps vs a' m' bs)
    (hps : ∀ p ∈ ps, p.var ∈ Act.decls a) (hs : ActShape a m) : ActShape a' m' := by
  induction h with
  | nil => exact hs
  | cons _ _ _ hi _ ih =>
    refine ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ((hs.bind_alloc ?_).mono (shk_initialise hi))
    exact ⟨_, hps _ (List.mem_cons_self ..), rfl, fun _ => rfl⟩
  | consFlt _ _ _ _ _ _ _ _ _ hi _ ih =>
    refine ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ((hs.bind_alloc ?_).mono (shk_initialise hi))
    exact ⟨_, hps _ (List.mem_cons_self ..), rfl, fun _ => rfl⟩
  | consAgg _ _ _ _ _ _ hi _ ih =>
    refine ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ((hs.bind_alloc ?_).mono (shk_initAgg hi))
    exact ⟨_, hps _ (List.mem_cons_self ..), rfl, fun _ => rfl⟩

theorem params_decls (u d body dest) : ∀ p ∈ body.params.toList, p.var ∈ Act.decls (Act.startIn u d body dest) :=
  fun p hp => List.mem_append_left _ (List.mem_map_of_mem hp)

theorem params_decls' (u d body) : ∀ p ∈ body.params.toList, p.var ∈ Act.decls (Act.start u d body) :=
  fun p hp => List.mem_append_left _ (List.mem_map_of_mem hp)

/-! ### Steps -/

theorem StkShape.foldl_recordEv {m : Mem} : ∀ (evs : List Event) {stk : List Frame}, StkShape m stk →
    StkShape m (evs.foldl C.recordEv stk)
  | [], _, h => h
  | ev :: evs, _, h => StkShape.foldl_recordEv evs (h.recordEv ev)

/-- The activation a call starts, from `BindParams`, from a memory that
keeps the shape of the step's source memory (`ShapeKeep source m`). -/
macro "ls_bind" : tactic => `(tactic| first
  | exact actShape_bindParams (by assumption) (params_decls' _ _ _) (actShape_start _ _ _ _)
  | exact actShape_bindParams (by assumption) (params_decls _ _ _ _) (actShape_startIn _ _ _ _ _))

theorem ActShape.withVa {a : Act} {m : Mem} (v) (h : ActShape a m) : ActShape { a with va := v } m := h

theorem callStep_shape {L : Linked} {E : EnvSpec} {log e c k a stk m l s}
    (h : CallStep L E log e c k a stk m l s) (ha : ActShape a m) (hst : StkShape m stk) : StateShape s := by
  have hsk := shk_callStep h
  cases h
  case internalVa =>
    refine ⟨ActShape.withVa _ ((actShape_bindParams (by assumption) (params_decls' _ _ _)
      (actShape_start _ _ _ _)).mono ?_), StkShape.cons (ha.mono (hsk _ rfl)) (hst.mono (hsk _ rfl))⟩
    shk_close
  all_goals (try specialize hsk _ rfl)
  all_goals simp only [StateShape]
  all_goals first
    | trivial
    | exact ⟨ha.mono hsk, hst.mono hsk⟩
    | (refine ⟨?_, StkShape.cons (ha.mono hsk) (hst.mono hsk)⟩; ls_bind)
    | (refine ⟨ActShape.withVa _ (ActShape.mono ?_ ?_), StkShape.cons (ha.mono hsk) (hst.mono hsk)⟩
       · ls_bind
       · shk_sat; shk_close)
    | exact StkShape.cons (ha.mono hsk) ((hst.recordEv _).mono hsk)
    | exact StkShape.cons (ha.mono hsk) (hst.mono hsk)
    | skip

/-- A VLA allocation does not bind a local of an integer type (`Typed`
gives a VLA's declaration an array type): its block is at the VLA
alignment (`vlaAlign`), which can be above the declaration's. -/
def VlaAllocOk : State → Prop
  | .expr _ (.vlaAlloc x _) _ a _ _ => ∀ lv, a.localVar x = some lv → (lv.type.ty matches .int _) = false
  | _ => True

/-- **Every step keeps the shape of the locals' blocks**, from a state
with `VlaAllocOk` (a raw `Step.vlaAllocV` may bind an integer local at
the VLA alignment). -/
theorem stateShape_step {L : Linked} {E : EnvSpec} {log s l s'} (h : Step L E log s l s') (hs : StateShape s)
    (hva : VlaAllocOk s) : StateShape s' := by
  have hsk := shapeKeep_step h
  cases h
  case call => exact callStep_shape (by assumption) hs.1 hs.2
  all_goals (try specialize hsk _ _ rfl rfl)
  all_goals simp only [StateShape] at hs ⊢
  all_goals first
    | trivial
    | exact ⟨hs.1.mono hsk, hs.2.mono hsk⟩
    | exact hs.2.mono hsk
    | exact hs.mono hsk
    | exact ⟨hs.1.mono hsk, (hs.2.recordEv _).mono hsk⟩
    | exact ⟨hs.1.mono hsk, (StkShape.foldl_recordEv _ hs.2).mono hsk⟩
    | exact (hs.2.recordEv _).mono hsk
    | exact (hs.recordEv _).mono hsk
    | exact ⟨hs.2.head.mono hsk, hs.2.tail.mono hsk⟩
    | exact ⟨hs.head.mono hsk, hs.tail.mono hsk⟩
    | exact ⟨hs.head.mono hsk, (hs.tail.recordEv _).mono hsk⟩
    | exact ⟨hs.2.head.mono hsk, (hs.2.tail.recordEv _).mono hsk⟩
    | (split <;> exact hs)
    | (refine ⟨hs.1.bind_alloc ?_, hs.2.mono hsk⟩
       obtain ⟨hm, hn⟩ := localVar_decl ‹_›
       exact ⟨_, hm, hn, fun hi => by simp [VlaAllocOk] at hva; simp_all⟩)
    | exact ⟨actShape_allocLocals (by assumption) hs.1, hs.2.mono hsk⟩
    | exact ⟨actShape_enter (by assumption) hs.1, hs.2.mono hsk⟩
    | (refine ⟨actShape_enter (by assumption) (hs.1.mono ?_), hs.2.mono hsk⟩; shk_sat; shk_close)
    | exact StkShape.cons (hs.2.head.mono hsk) (hs.2.tail.mono hsk)
    | exact StkShape.cons (hs.head.mono hsk) (hs.tail.mono hsk)
    | exact StkShape.cons (hs.1.mono hsk) ((hs.2.recordEv _).mono hsk)
    | (refine ⟨?_, (hs.2.recordEv _).mono hsk⟩; ls_bind)
    | (refine ⟨?_, (hs.recordEv _).mono hsk⟩; ls_bind)
    | skip

end VerifiedCC.Proof.CStep
