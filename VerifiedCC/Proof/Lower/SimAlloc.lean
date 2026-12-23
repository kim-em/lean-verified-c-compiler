/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MatchCont
import VerifiedCC.Proof.Lower.CodeFunc
import VerifiedCC.Proof.Lower.Syms

/-!
# The match relation, slots; step lemma: entering a block

The lowered code names an automatic object `x` by its slot
`slotOf x` (`funcCtx`), and the current instance of the slot is the
object's block in the C activation (`SlotR`). A block is lowered to a
`scope` of the slots of its objects (`LowS.block`); entering it
allocates, in both semantics, blocks of the same sizes, alignments and
kinds, in the same order, from the same memory, so the same blocks
(`allocSlots_allocLocals`); and the slots stay related.

`SlotsOK` collects what the lowered function's slot declarations say of
the C function's objects (from `func`: the slot of the object at index
`i` of the function's objects is declared with id `i`, the object's size,
alignment and declared type, which says which bits are `const`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-- The current instances of the slots are the blocks of the objects. -/
def SlotR (slotOf : String → Option SlotId) (σ : Slots) (locals : String → Option C.BlockId) : Prop :=
  ∀ x s, slotOf x = some s → σ s = locals x

/-- What the slot declarations say of the C function's objects. -/
def SlotsOK (T : Target) (cs : Array Composite) (es : Array EnumInfo) (slotOf : String → Option SlotId) (decls : List SlotDecl) (a : C.Act) : Prop :=
  (∀ x y s, slotOf x = some s → slotOf y = some s → x = y) ∧
  ∀ x s lv, slotOf x = some s → a.localVar x = some lv →
    ∃ d, slotDecl decls s = some d ∧ C.objSize T cs es lv.type.ty = some d.size ∧ d.align = C.localAlign T cs es lv ∧
      d.regLike = C.regLikeIn a.body lv ∧ d.type = lv.type

theorem SlotsOK.bind {es : Array LeanCFrontend.Ast.EnumInfo} {T cs slotOf decls} {a : C.Act} (h : SlotsOK T cs es slotOf decls a) (x : String)
    (b : C.BlockId) : SlotsOK T cs es slotOf decls (a.bind x b) := h

theorem SlotR.bind {slotOf : String → Option SlotId} {σ : Slots} {locals : String → Option C.BlockId}
    (h : SlotR slotOf σ locals) (hinj : ∀ x y s, slotOf x = some s → slotOf y = some s → x = y)
    {x : String} {s : SlotId} (hs : slotOf x = some s) (b : C.BlockId) :
    SlotR slotOf (σ.bind s b) (fun y => if y = x then some b else locals y) := by
  intro y s' hy
  simp only [Slots.bind]
  by_cases hyx : y = x
  · subst hyx; rw [hs] at hy; cases hy; simp
  · have : s' ≠ s := fun e => hyx (hinj y x s (e ▸ hy) hs)
    simp [this, hyx, h y s' hy]

/-- Entering a block: the lowered `scope`'s allocation is the C block's. -/
theorem allocSlots_allocLocals {L : C.Linked} {slotOf : String → Option SlotId} {decls : List SlotDecl}
    {dt : QualType → C.DeclTy} :
    ∀ {xs : List String} {ss : List SlotId} {σ σ' : Slots} {a : C.Act} {m m' : C.Mem} {bs : List C.BlockId},
    (∀ t, dt t = L.declTy a.unit t) →
    SlotsOK L.target (L.comps a.unit) (L.enums a.unit) slotOf decls a → SlotR slotOf σ a.locals → xs.map slotOf = ss.map some →
    (∀ x ∈ xs, ∃ lv, a.localVar x = some lv) →
    AllocSlots decls dt σ m ss σ' m' bs →
    ∃ a', C.AllocLocals L a m xs a' m' bs ∧ SlotR slotOf σ' a'.locals ∧ a'.fn = a.fn ∧ a'.body = a.body ∧
      a'.unit = a.unit
  | [], ss, _, _, a, _, _, _, _, _, _, hx, _, h => by
    cases ss with
    | cons _ _ => cases hx
    | nil => cases h; exact ⟨a, .nil, ‹_›, rfl, rfl, rfl⟩
  | x :: xs, ss, σ, σ', a, m, m', bs, hdt, hok, hr, hx, hlv, h => by
    cases ss with
    | nil => cases hx
    | cons s ss =>
      simp only [List.map_cons, List.cons.injEq] at hx
      obtain ⟨hs, hx⟩ := hx
      obtain ⟨lv, hlvx⟩ := hlv x (by simp)
      obtain ⟨d, hd, hsz, hal, hrl, hty⟩ := hok.2 x s lv hs hlvx
      cases h with
      | cons hd' hpl h =>
        rw [hd] at hd'; cases hd'
        rw [hdt, hty] at hpl h
        have hr' := hr.bind hok.1 hs (m.alloc d.size d.align (L.declTy a.unit lv.type) (.object true) .unit d.regLike).2
        obtain ⟨a', ha, hr'', hfn, hb, hu⟩ := allocSlots_allocLocals (xs := xs) (a := a.bind x (m.alloc d.size d.align (L.declTy a.unit lv.type) (.object true) .unit d.regLike).2)
          hdt (hok.bind _ _) hr' hx (fun y hy => hlv y (by simp [hy])) h
        refine ⟨a', ?_, hr'', hfn, hb, hu⟩
        have := C.AllocLocals.cons (L := L) (xs := xs) (a := a) (m := m) hlvx hsz (by rw [← hal, ← hrl]; exact hpl)
          (by rw [← hal, ← hrl]; exact ha)
        rw [← hal, ← hrl] at this; exact this

/-- Conversely, the C block's allocation is the lowered `scope`'s (for a
`scope` with no allocation, the C block has none either: both are
undefined, `Lc.Step.scopeUB`, `C.Step.blockUB`). -/
theorem allocLocals_allocSlots {L : C.Linked} {slotOf : String → Option SlotId} {decls : List SlotDecl}
    {dt : QualType → C.DeclTy}
    {xs : List String} {a a' : C.Act} {m m' : C.Mem} {bs : List C.BlockId}
    (h : C.AllocLocals L a m xs a' m' bs) :
    ∀ {ss : List SlotId} {σ : Slots}, (∀ t, dt t = L.declTy a.unit t) →
      SlotsOK L.target (L.comps a.unit) (L.enums a.unit) slotOf decls a → xs.map slotOf = ss.map some →
    ∃ σ', AllocSlots decls dt σ m ss σ' m' bs := by
  induction h with
  | nil => intro ss σ _ _ hx; cases ss with | nil => exact ⟨σ, .nil⟩ | cons _ _ => cases hx
  | @cons a m x xs lv n a' m' bs hlv hsz hpl _ ih =>
    intro ss σ hdt hok hx
    cases ss with
    | nil => cases hx
    | cons s ss =>
      simp only [List.map_cons, List.cons.injEq] at hx
      obtain ⟨hs, hx⟩ := hx
      obtain ⟨d, hd, hsz', hal, hrl, hty⟩ := hok.2 x s lv hs hlv
      rw [hsz] at hsz'; cases hsz'
      rw [← hal, ← hrl, ← hty] at hpl ih
      obtain ⟨σ', h'⟩ := ih (σ := σ.bind s (m.alloc d.size d.align (L.declTy a.unit d.type) (.object true) .unit d.regLike).2) hdt (hok.bind _ _) hx
      exact ⟨σ', .cons hd (by rw [hdt]; exact hpl) (by rw [hdt]; exact h')⟩

/-- The C block's objects have sizes, as `C.Step.blockUB` asks. -/
theorem localVar_sized {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {slotOf : String → Option SlotId}
    {decls : List SlotDecl} {a : C.Act} (hok : SlotsOK T cs es slotOf decls a) {xs : List String} {ss : List SlotId} (hx : xs.map slotOf = ss.map some)
    (hlv : ∀ x ∈ xs, ∃ lv, a.localVar x = some lv) :
    ∀ x ∈ xs, ∃ lv, a.localVar x = some lv ∧ (C.objSize T cs es lv.type.ty).isSome := by
  intro x hxs
  obtain ⟨lv, hl⟩ := hlv x hxs
  have : slotOf x ∈ ss.map some := hx ▸ List.mem_map_of_mem hxs
  obtain ⟨s, -, hs⟩ := List.mem_map.1 this
  obtain ⟨d, -, hsz, -⟩ := hok.2 x s lv hs.symm hl
  exact ⟨lv, hl, by simp [hsz]⟩

/-- **Entering a block.** The lowered `scope` allocates its slots as the
C block allocates its objects; the results match: the body's statements
then the end of the block, with the slots of the new instances related. -/
theorem block_step {us : List Lc.Unit} {E : C.EnvSpec} {log log' : List C.Event} {L : C.Linked}
    {X : SCtx} {xs : Array String} {body : Array Stmt} {k : C.Cont} {K : Lc.Cont} {n ss sts n₁}
    (hxs : xs.toList.map X.E.slotOf = ss.map some) (hb : LowSL X body.toList n sts n₁)
    (hk : LowK X k (kflat K).1 (kflat K).2) {a : C.Act} {stk : List C.Frame} {a' : Lc.Act}
    {stk' : List Lc.Frame} {m : C.Mem} {l t}
    (hdt : ∀ t, a'.fn.tables.declTy a'.unit t = L.declTy a.unit t)
    (hok : SlotsOK L.target (L.comps a.unit) (L.enums a.unit) X.E.slotOf a'.fn.slots a) (hr : SlotR X.E.slotOf a'.slots a.locals)
    (hlv : ∀ x ∈ xs.toList, ∃ lv, a.localVar x = some lv)
    (h : Lc.Step us E log (.stmt (.scope ss (seqList sts)) K a' stk' m) l t) :
    l = none ∧
      ((t = .wrong ∧ C.Step L E log' (.stmt (.block xs body) k a stk m) none .wrong) ∨
       ∃ σ' m' bs a₁, t = .stmt (seqList sts) (.scope bs K) { a' with slots := σ' } stk' m' ∧
        C.Step L E log' (.stmt (.block xs body) k a stk m) none
          (.stmt .null (.seq body.toList (.endBlock bs k)) a₁ stk m') ∧
        SlotR X.E.slotOf σ' a₁.locals ∧ a₁.fn = a.fn ∧ a₁.body = a.body ∧ a₁.unit = a.unit ∧
        LowK X (.seq body.toList (.endBlock bs k)) (sts.flatMap flatS ++ []) (.scope bs K)) := by
  cases h with
  | scope ha =>
    obtain ⟨a₁, hal, hr', hfn, hbd, hu⟩ := allocSlots_allocLocals hdt hok hr hxs hlv ha
    exact ⟨rfl, .inr ⟨_, _, _, a₁, rfl, .block hal, hr', hfn, hbd, hu, .seq hb (.endBlock hk)⟩⟩
  | scopeUB _ hno =>
    refine ⟨rfl, .inl ⟨rfl, .blockUB (localVar_sized hok hxs hlv) ?_⟩⟩
    rintro ⟨a₁, m', bs, hal⟩
    obtain ⟨σ', h'⟩ := allocLocals_allocSlots (σ := a'.slots) hal hdt hok hxs
    exact hno ⟨σ', m', bs, h'⟩

/-! ### The slot declarations of a lowered function -/

theorem findIdx?_find? {α : Type} {p : α → Bool} :
    ∀ {l : List α} {i : Nat} {a : α}, l.findIdx? p = some i → l.find? p = some a → l[i]? = some a
  | [], _, _, h, _ => by simp at h
  | b :: l, i, a, h₁, h₂ => by
    rw [List.findIdx?_cons] at h₁
    rw [List.find?_cons] at h₂
    by_cases hb : p b
    · simp [hb] at h₁ h₂; subst h₁; subst h₂; rfl
    · simp only [hb] at h₁ h₂
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨j, hj, rfl⟩ := h₁
      simpa using findIdx?_find? hj h₂

theorem findIdx?_getElem {α : Type} {p : α → Bool} :
    ∀ {l : List α} {i : Nat}, l.findIdx? p = some i → ∃ a, l[i]? = some a ∧ p a = true
  | [], _, h => by simp at h
  | b :: l, i, h => by
    rw [List.findIdx?_cons] at h
    by_cases hb : p b
    · simp [hb] at h; subst h; exact ⟨b, rfl, hb⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      simpa using findIdx?_getElem hj

theorem zipIdx_slotDecl {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {body : FunctionBody}
    {g : LocalVar × Nat → Except CompileError SlotDecl}
    (hg : ∀ v i d, g (v, i) = .ok d → d.id = i ∧ C.objSize T cs es v.type.ty = some d.size ∧ d.align = C.localAlign T cs es v ∧
      d.regLike = C.regLikeIn body v ∧
      d.type = v.type) :
    ∀ {l : List LocalVar} {j : Nat} {ds : List SlotDecl}, Pw (fun p d => g p = .ok d) (l.zipIdx j) ds →
    ∀ {i : Nat} {lv : LocalVar}, l[i]? = some lv →
      ∃ d, slotDecl ds (j + i) = some d ∧ C.objSize T cs es lv.type.ty = some d.size ∧ d.align = C.localAlign T cs es lv ∧
        d.regLike = C.regLikeIn body lv ∧
        d.type = lv.type
  | [], _, _, _, _, _, h => by simp at h
  | v :: l, j, ds, hp, i, lv, h => by
    rw [List.zipIdx_cons] at hp
    cases hp with
    | @cons _ d _ ds' hd hp =>
      obtain ⟨hid, hsz, hal, hr, hty⟩ := hg _ _ _ hd
      cases i with
      | zero =>
        simp at h; subst h
        exact ⟨d, by simp [slotDecl, hid], hsz, hal, hr, hty⟩
      | succ i =>
        simp at h
        obtain ⟨d', hd', h₁, h₂, h₅, h₆⟩ := zipIdx_slotDecl hg hp h
        refine ⟨d', ?_, h₁, h₂, h₅, h₆⟩
        have : ¬ (d.id == j + (i + 1)) = true := by simp [hid]
        simp only [slotDecl, List.find?_cons, this] at hd' ⊢
        rw [show j + (i + 1) = j + 1 + i by omega]; exact hd'

/-- **The slot declarations of a lowered function** describe the C
function's objects. -/
theorem slotsOK_of_func {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) {a : C.Act} (ha : a.body = body) :
    SlotsOK T P.composites P.enums (funcCtx T P body).E.slotOf fn.slots a := by
  obtain ⟨slots, extra, hs, hsl⟩ := func_slots h
  have hp := forall₂_of_mapM hs
  refine ⟨fun x y s hx hy => ?_, fun x s lv hx hlv => ?_⟩
  · obtain ⟨u, hu, hux⟩ := findIdx?_getElem hx
    obtain ⟨u', hu', huy⟩ := findIdx?_getElem hy
    rw [hu] at hu'; cases hu'
    simp only [beq_iff_eq] at hux huy
    rw [← hux, ← huy]
  · have hlv' : (funcVars body).find? (·.name == x) = some lv := by
      rw [← ha]; exact hlv
    have hi := findIdx?_find? hx hlv'
    obtain ⟨d, hd, hsz, hal, hr, hty⟩ := zipIdx_slotDecl (T := T) (cs := P.composites) (body := body) (fun v i d hd => by
      simp only [bind, Except.bind] at hd
      split at hd
      · cases hd
      · rename_i size hsize
        cases hd
        exact ⟨rfl, liftOpt_ok hsize, rfl, rfl, rfl⟩) hp hi
    rw [Nat.zero_add] at hd
    refine ⟨d, ?_, hsz, hal, by rw [hr, ha], hty⟩
    rw [hsl]; unfold slotDecl at hd ⊢; rw [List.find?_append, hd]; rfl

/-- The slot declaration of object `i` of a lowered function, by either
lowering (`func_slots`: the result slot of `funcMem` comes after the
objects'). -/
theorem func_slotDecl_any {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    {fl : Bool} (h : func T P.view f body fl = .ok fn) {i : Nat} {v : LocalVar} (hv : (funcVars body)[i]? = some v) :
    ∃ d, slotDecl fn.slots i = some d ∧ C.objSize T P.composites P.enums v.type.ty = some d.size ∧
      d.align = C.localAlign T P.composites P.enums v ∧ d.regLike = C.regLikeIn body v ∧ d.type = v.type := by
  obtain ⟨slots, extra, hs, hsl⟩ := func_slots h
  obtain ⟨d, hd, hsz, hal, hr, hty⟩ := zipIdx_slotDecl (T := T) (cs := P.composites) (body := body) (fun v i d hd => by
    simp only [bind, Except.bind] at hd
    split at hd
    · cases hd
    · rename_i size hsize
      cases hd
      exact ⟨rfl, liftOpt_ok hsize, rfl, rfl, rfl⟩) (forall₂_of_mapM hs) hv
  rw [Nat.zero_add] at hd
  refine ⟨d, ?_, hsz, hal, hr, hty⟩
  rw [hsl]; unfold slotDecl at hd ⊢; rw [List.find?_append, hd]; rfl

end VerifiedCC.Proof.Lower
