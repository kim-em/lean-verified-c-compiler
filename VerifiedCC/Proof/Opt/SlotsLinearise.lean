/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Slots
import VerifiedCC.Proof.Linearise.Corresp
import VerifiedCC.Proof.Lower.Pre

/-!
# Linearised code has a slot discipline

docs/design/OPT.md, section 2.2. `lineariseFunc_disc`: the linearisation
of a checked `Lc` function has a slot discipline (`Opt.FuncDisc`). `Lc`'s
scopes nest, and linearisation allocates a scope's slots where it is
entered and frees them where control flow leaves it (an `exit`, a
fall-through, or a `goto` out of it, `freeOf`; a return emits no `free`: `Cfg`'s return ends the
activation's remaining lifetimes, `Step.retInternal`, `Step.retOut`), so
the set at each point of the code is the slots of the enclosing scopes
and the parameters:

* a block built for code compiled in the enclosing constructs `env`
  (a continuation, a loop head, a test of a `switch`) is annotated with
  `scopeSlots env` and the parameters, given when its label is made
  (`mat_disc`, the loop case of `go_disc`);
* a labelled statement's label with the slots of the scopes around it
  in the function body (`labSets`), which is what the code that falls
  into it, a `goto` to it (keeping some scopes, entering the rest) and a
  `switch`'s test (entering the scopes on its path) all reach;
* an `exit` frees the scopes it leaves and reaches its target's set
  (`EnvDisc`);
* the dynamic statements leave the set unchanged (`dynAlloc`, `alloca`)
  or shrink it (`dynFree`, `dynExit`'s frees): the set is of the static
  slots, and the function's dynamic slots (`Dy`) are none of them.

The annotation has two parts. The source labels are annotated in
advance, from the function body (`labSets`), so a forward `goto` finds
its target's set before the target's block is built. The fresh labels
are annotated as the blocks are built: each step extends the annotation
at the labels it makes, which no earlier code refers to (`Agree`
protects the entries below the counter, with the builder's invariant
`Linearise.Inv`, whose targets are below the counter).
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Opt VerifiedCC.Compile.Linearise

-- The function's dynamic slots, as the builder's invariant (`Inv`,
-- `TailOK`) bounds them.
variable {Dy : List SlotId}

/-! ## The sets of the labelled statements -/

/-- The labelled statements of `s`, each with the slots of the scopes
around it, inside `s` and then `S`. -/
def labSets : Lc.Stmt → List SlotId → List (Nat × List SlotId)
  | .label l b, S | .case l _ _ b, S | .dflt l b, S => (l, S) :: labSets b S
  | .seq a b, S | .ite _ a b, S => labSets a S ++ labSets b S
  | .block b, S | .loop b, S | .switch _ b, S => labSets b S
  | .scope ss b, S => labSets b (ss ++ S)
  | .skip, _ | .instr _, _ | .exit _, _ | .ret _, _ | .trap, _ | .goto _ _, _ => []
  | .dynAlloc .., _ | .dynFree _, _ | .dynExit .., _ | .alloca .., _  | .callMem .., _  | .endFull, _ => []

theorem labSets_labels : ∀ (s : Lc.Stmt) (S : List SlotId), (labSets s S).map (·.1) = s.labels
  | .label l b, S | .case l _ _ b, S | .dflt l b, S => by simp [labSets, Lc.Stmt.labels, labSets_labels b S]
  | .seq a b, S | .ite _ a b, S => by simp [labSets, Lc.Stmt.labels, labSets_labels a S, labSets_labels b S]
  | .block b, S | .loop b, S | .switch _ b, S => by simp [labSets, Lc.Stmt.labels, labSets_labels b S]
  | .scope ss b, S => by simp [labSets, Lc.Stmt.labels, labSets_labels b (ss ++ S)]
  | .skip, _ | .instr _, _ | .exit _, _ | .ret _, _ | .trap, _ | .goto _ _, _ => rfl
  | .dynAlloc .., _ | .dynFree _, _ | .dynExit .., _ | .alloca .., _  | .callMem .., _  | .endFull, _ => rfl

/-- A labelled statement found by `cands` has an entry of `labSets` with
the slots of the scopes on its path. -/
theorem cands_labSets {sw : Bool} : ∀ {s : Lc.Stmt} {S : List SlotId} {p : List Lc.PathFrame × Lc.Stmt} {l : Nat},
    p ∈ s.cands sw → p.2.labelId = some l →
    ∃ S', (l, S') ∈ labSets s S ∧ ∀ x, x ∈ (Lc.PathFrame.scopes p.1).flatten ∨ x ∈ S → x ∈ S'
  | .label l' t, S, p, l, h, hl | .case l' _ _ t, S, p, l, h, hl | .dflt l' t, S, p, l, h, hl => by
    simp only [Lc.Stmt.cands, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [Lc.Stmt.labelId, Option.some.injEq] at hl; subst hl
      exact ⟨S, by simp [labSets], fun x hx => by simpa [Lc.PathFrame.scopes] using hx⟩
    · obtain ⟨S', h1, h2⟩ := cands_labSets (S := S) h hl
      exact ⟨S', by simp [labSets, h1], h2⟩
  | .seq a b, S, p, l, h, hl => by
    simp only [Lc.Stmt.cands, List.mem_append, List.mem_map] at h
    rcases h with ⟨q, hq, rfl⟩ | hq
    · obtain ⟨S', h1, h2⟩ := cands_labSets (S := S) hq hl
      exact ⟨S', by simp [labSets, h1], fun x hx => h2 x (by simpa [Lc.PathFrame.scopes] using hx)⟩
    · obtain ⟨S', h1, h2⟩ := cands_labSets (S := S) hq hl
      exact ⟨S', by simp [labSets, h1], h2⟩
  | .ite _ a b, S, p, l, h, hl => by
    simp only [Lc.Stmt.cands, List.mem_append] at h
    rcases h with hq | hq
    · obtain ⟨S', h1, h2⟩ := cands_labSets (S := S) hq hl
      exact ⟨S', by simp [labSets, h1], h2⟩
    · obtain ⟨S', h1, h2⟩ := cands_labSets (S := S) hq hl
      exact ⟨S', by simp [labSets, h1], h2⟩
  | .block b, S, p, l, h, hl | .loop b, S, p, l, h, hl => by
    simp only [Lc.Stmt.cands, List.mem_map] at h
    obtain ⟨q, hq, rfl⟩ := h
    obtain ⟨S', h1, h2⟩ := cands_labSets (S := S) hq hl
    exact ⟨S', by simpa [labSets] using h1, fun x hx => h2 x (by simpa [Lc.PathFrame.scopes] using hx)⟩
  | .scope ss b, S, p, l, h, hl => by
    simp only [Lc.Stmt.cands, List.mem_map] at h
    obtain ⟨q, hq, rfl⟩ := h
    obtain ⟨S', h1, h2⟩ := cands_labSets (S := ss ++ S) hq hl
    refine ⟨S', by simpa [labSets] using h1, fun x hx => h2 x ?_⟩
    simp only [Lc.PathFrame.scopes, List.flatten_cons, List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact .inr (.inl hx)
    · exact .inl hx
    · exact .inr (.inr hx)
  | .switch _ b, S, p, l, h, hl => by
    simp only [Lc.Stmt.cands] at h
    split at h
    · simp only [List.mem_map] at h
      obtain ⟨q, hq, rfl⟩ := h
      obtain ⟨S', h1, h2⟩ := cands_labSets (S := S) hq hl
      exact ⟨S', by simpa [labSets] using h1, fun x hx => h2 x (by simpa [Lc.PathFrame.scopes] using hx)⟩
    · simp at h
  | .skip, _, _, _, h, _ | .instr _, _, _, _, h, _ | .exit _, _, _, _, h, _ | .ret _, _, _, _, h, _
  | .trap, _, _, _, h, _ | .goto _ _, _, _, _, h, _ => by simp [Lc.Stmt.cands] at h

/-! ## The invariant -/

section

variable (P : List SlotId)

/-- `A` agrees with `A'` below `n`. -/
def Agree (n : Nat) (A A' : Label → List SlotId) : Prop := ∀ x, x < n → A' x = A x

/-- Each label in `L` has its set and the parameters as its annotation. -/
def LabOk (A : Label → List SlotId) (L : List (Nat × List SlotId)) : Prop :=
  ∀ p ∈ L, ∀ x, x ∈ A p.1 ↔ x ∈ p.2 ++ P

/-- Each `exit` target of `env` has, in its annotation, the slots of the
scopes around its construct and the parameters. -/
def EnvDisc (A : Label → List SlotId) : List Ctl → Prop
  | [] => True
  | .scope _ :: env => EnvDisc A env
  | .target l :: env => (∀ x ∈ scopeSlots env ++ P, x ∈ A l) ∧ EnvDisc A env

/-- Every block respects `A` from its label's set. -/
def BlocksOk (A : Label → List SlotId) (bs : List (Label × Cfg.Block)) : Prop :=
  ∀ lb ∈ bs, tailOk A (A lb.1) lb.2.body lb.2.term = true

end

theorem Agree.refl (n : Nat) (A : Label → List SlotId) : Agree n A A := fun _ _ => rfl

theorem Agree.trans {n n' : Nat} {A A₁ A₂ : Label → List SlotId} (h₁ : Agree n A A₁) (h₂ : Agree n' A₁ A₂)
    (hn : n ≤ n') : Agree n A A₂ := fun x hx => (h₂ x (Nat.lt_of_lt_of_le hx hn)).trans (h₁ x hx)

theorem Agree.tail {S : List SlotId} {n : Nat} {A A' : Label → List SlotId} {t : Tail} (h : Agree n A A')
    (ht : TailOK S Dy n t) (D : List SlotId) : tailOk A' D t.1 t.2 = tailOk A D t.1 t.2 :=
  (tailOk_congr (fun e he => (h e.target (ht.1 e he).2).symm) D t.1).symm

theorem Agree.blocks {S : List SlotId} {Q : List Label} {st : St} {A A' : Label → List SlotId}
    (h : Agree st.next A A') (hi : Inv S Dy Q st) (hb : BlocksOk A st.blocks) : BlocksOk A' st.blocks := by
  intro lb hlb
  have hlt := hi.lt lb.1 (List.mem_map_of_mem hlb)
  rw [h _ hlt, h.tail (hi.blocks lb hlb).2]
  exact hb lb hlb

theorem Agree.env {S : List SlotId} {n : Nat} {A A' : Label → List SlotId} (P : List SlotId) (h : Agree n A A') :
    ∀ {env : List Ctl}, EnvOK S n env → EnvDisc P A env → EnvDisc P A' env
  | [], _, _ => trivial
  | .scope _ :: env, he, hd =>
    Agree.env P h (env := env) ⟨fun l hl => he.1 l (List.mem_cons_of_mem _ hl), fun ss hs => he.2 ss (List.mem_cons_of_mem _ hs)⟩ hd
  | .target l :: env, he, hd =>
    ⟨by rw [h l (he.1 l (List.mem_cons_self ..))]; exact hd.1,
      Agree.env P h (env := env) ⟨fun l hl => he.1 l (List.mem_cons_of_mem _ hl), fun ss hs => he.2 ss (List.mem_cons_of_mem _ hs)⟩ hd.2⟩

theorem Agree.lab {n : Nat} {A A' : Label → List SlotId} (P : List SlotId) (h : Agree n A A')
    {L : List (Nat × List SlotId)} (hL : ∀ p ∈ L, p.1 < n) (hl : LabOk P A L) : LabOk P A' L := by
  intro p hp x
  rw [h _ (hL p hp)]; exact hl p hp x

/-! ## Pieces of code -/

theorem labelId_of_hits' {l : Nat} {t : Lc.Stmt} (h : (Lc.JumpTo.label l).hits t = true) : t.labelId = some l := by
  cases t <;> simp [Lc.JumpTo.hits] at h
  subst h; rfl

theorem tailOk_goto {A : Label → List SlotId} {D : List SlotId} {l : Label} (h : ∀ x ∈ D, x ∈ A l) :
    tailOk A D [] (goto l) = true := by
  simp only [tailOk, goto, Cfg.Term.edges, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true,
    decide_eq_true_eq]
  exact h

/-- Entering scopes `sss`, one `alloc` each, then a jump to `l`. -/
theorem tailOk_allocs {A : Label → List SlotId} {l : Label} :
    ∀ (sss : List (List SlotId)) (D : List SlotId), sss.flatten.Nodup → (∀ x ∈ D, x ∉ sss.flatten) →
      (∀ x, x ∈ sss.flatten ∨ x ∈ D → x ∈ A l) → tailOk A D (allocs sss) (goto l) = true
  | [], D, _, _, h => tailOk_goto fun x hx => h x (.inr hx)
  | ss :: sss, D, hnd, hd, h => by
    simp only [List.flatten_cons, List.nodup_append] at hnd
    simp only [allocs, List.map_cons, tailOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hnd.1, fun x hx hxD => hd x hxD (by simp [hx])⟩, ?_⟩
    refine tailOk_allocs sss _ hnd.2.1 (fun x hx hx' => ?_) (fun x hx => h x ?_)
    · rcases List.mem_append.1 hx with hx | hx
      · exact hnd.2.2 x hx x hx' rfl
      · exact hd x hx (by simp [hx'])
    · simp only [List.flatten_cons, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact .inl (.inr hx)
      · rcases hx with hx | hx
        · exact .inl (.inl hx)
        · exact .inr hx

theorem tailOk_freeOf {A : Label → List SlotId} {D : List SlotId} {is : List Cfg.Inst} {t : Cfg.Term}
    (X : List SlotId) (h : tailOk A (D.filter (· ∉ X)) is t = true) : tailOk A D (freeOf X ++ is) t = true := by
  unfold freeOf
  split
  · have hD : D.filter (· ∉ ([] : List SlotId)) = D := List.filter_eq_self.2 (by simp)
    rw [hD] at h; simpa using h
  · simpa [tailOk] using h

/-- An `exit`: to a target, it frees the scopes it leaves (`acc` those
already left) and jumps there; with no target (an exit past the
outermost frame, which a checked exit never is), it is a bare return,
freeing nothing. -/
theorem exitTail_disc {P : List SlotId} {A : Label → List SlotId} :
    ∀ (env : List Ctl) (n : Nat) (acc D : List SlotId), EnvDisc P A env →
      (∀ x ∈ D, x ∈ acc ∨ x ∈ scopeSlots env ++ P) → tailOk A D (exitTail env n acc).1 (exitTail env n acc).2 = true
  | [], _, _, _, _, _ => by simp [exitTail, tailOk, Cfg.Term.edges]
  | .scope ss :: env, n, acc, D, he, hD => by
    simp only [exitTail]
    refine exitTail_disc env n _ D he fun x hx => ?_
    rcases hD x hx with h | h
    · exact .inl (List.mem_append_left _ h)
    · simp only [scopeSlots, List.mem_append] at h
      rcases h with (h | h) | h
      · exact .inl (List.mem_append_right _ h)
      · exact .inr (List.mem_append_left _ h)
      · exact .inr (List.mem_append_right _ h)
  | .target l :: env, 0, acc, D, he, hD => by
    simp only [exitTail]
    have := tailOk_freeOf (A := A) (D := D) (is := []) (t := goto l) acc (tailOk_goto fun x hx => ?_)
    · simpa using this
    · obtain ⟨hx, hna⟩ := List.mem_filter.1 hx
      simp only [decide_eq_true_eq] at hna
      rcases hD x hx with h | h
      · exact absurd h hna
      · exact he.1 x (by simpa [scopeSlots] using h)
  | .target _ :: env, n + 1, acc, D, he, hD => by
    simp only [exitTail]
    exact exitTail_disc env n acc D he.2 fun x hx => by simpa [scopeSlots] using hD x hx

/-- A `dynExit`'s frees, in front of its jump's code: a `free` only
shrinks the set, and a return has no edge. -/
theorem tailOk_dynExitTail {A : Label → List SlotId} {D : List SlotId} (ss : List SlotId) :
    ∀ {t : Tail}, tailOk A D t.1 t.2 = true → tailOk A D (dynExitTail ss t).1 (dynExitTail ss t).2 = true
  | ([], .ret _ _), _ => by simp [dynExitTail, tailOk, Cfg.Term.edges]
  | (.free xs :: rest, t), h => by
    simp only [dynExitTail, tailOk] at h ⊢
    refine tailOk_anti _ h fun x hx => ?_
    simp only [List.mem_filter, List.mem_append, not_or, decide_eq_true_eq] at hx ⊢
    exact ⟨hx.1, hx.2.2⟩
  | ([], .jump _), h | ([], .branch ..), h | ([], .trap), h => by
    simp only [dynExitTail, tailOk]
    exact tailOk_anti (D := D) [] h fun x hx => (List.mem_filter.1 hx).1
  | (.op _ :: _, _), h | (.alloc _ :: _, _), h | (.dynAlloc .. :: _, _), h | (.alloca .. :: _, _), h
  | (.callMem .. :: _, _), h | (.endFull :: _, _), h => by
    simp only [dynExitTail, tailOk]
    exact tailOk_anti (D := D) _ h fun x hx => (List.mem_filter.1 hx).1

/-! ## Making a label -/

/-- `mat` gives the code `t` a label whose annotation has `D`. -/
theorem mat_disc {S : List SlotId} {Q : List Label} {st : St} {t : Tail} {A : Label → List SlotId}
    {D : List SlotId} (hi : Inv S Dy Q st) (ht : TailOK S Dy st.next t) (hb : BlocksOk A st.blocks)
    (hd : tailOk A D t.1 t.2 = true) :
    ∃ A', Agree st.next A A' ∧ BlocksOk A' (mat t st).2.blocks ∧ ∀ x ∈ D, x ∈ A' (mat t st).1 := by
  rcases mat_cases t st with ⟨l, rfl, he⟩ | ⟨-, he⟩
  · rw [he]
    refine ⟨A, Agree.refl _ _, hb, ?_⟩
    simpa [tailOk, goto, Cfg.Term.edges] using hd
  · rw [he]
    refine ⟨fun x => if x = st.next then D else A x, fun x hx => by simp [Nat.ne_of_lt hx], ?_, by simp⟩
    have hag : Agree st.next A (fun x => if x = st.next then D else A x) := fun x hx => by simp [Nat.ne_of_lt hx]
    intro lb hlb
    simp only [emit, fresh, List.mem_append, List.mem_singleton] at hlb
    rcases hlb with hlb | rfl
    · exact Agree.blocks hag hi hb lb hlb
    · simp only [↓reduceIte]
      rw [hag.tail ht D]; exact hd

/-- A compare chain from tests and a fallback that respect `A` from `D`. -/
theorem chain_disc {S : List SlotId} {D : List SlotId} (P : List SlotId) :
    ∀ (cs : List (Expr .cint × Tail)) (fb : Tail) {Q : List Label} {st : St} {A : Label → List SlotId},
      Inv S Dy Q st → (∀ c ∈ cs, TailOK S Dy st.next c.2) → TailOK S Dy st.next fb → BlocksOk A st.blocks →
      (∀ c ∈ cs, tailOk A D c.2.1 c.2.2 = true) → tailOk A D fb.1 fb.2 = true →
      ∃ A', Agree st.next A A' ∧ BlocksOk A' (chain cs fb st).2.blocks ∧
        tailOk A' D (chain cs fb st).1.1 (chain cs fb st).1.2 = true
  | [], fb, _, st, A, _, _, _, hb, _, hf => ⟨A, Agree.refl _ _, hb, hf⟩
  | (c, tt) :: cs, fb, Q, st, A, hi, hc, hft, hb, hcd, hf => by
    dsimp only [chain]
    have hc' : ∀ c ∈ cs, TailOK S Dy st.next c.2 := fun c' h => hc c' (List.mem_cons_of_mem _ h)
    obtain ⟨hi₁, hk₁, hn₁⟩ := chain_spec cs fb hi hc' hft
    obtain ⟨A₁, ha₁, hb₁, hd₁⟩ := chain_disc P cs fb hi hc' hft hb
      (fun c' h => hcd c' (List.mem_cons_of_mem _ h)) hf
    obtain ⟨hi₂, hl₂, hn₂⟩ := mat_spec hi₁ hk₁
    obtain ⟨A₂, ha₂, hb₂, hd₂⟩ := mat_disc hi₁ hk₁ hb₁ hd₁
    have htt : TailOK S Dy st.next tt := hc (c, tt) (List.mem_cons_self ..)
    have htt' := htt.mono (Nat.le_trans hn₁ hn₂)
    have hdt : tailOk A₂ D tt.1 tt.2 = true := by
      rw [(ha₁.trans ha₂ hn₁).tail htt]; exact hcd (c, tt) (List.mem_cons_self ..)
    obtain ⟨A₃, ha₃, hb₃, hd₃⟩ := mat_disc hi₂ htt' hb₂ hdt
    refine ⟨A₃, (ha₁.trans ha₂ hn₁).trans ha₃ (Nat.le_trans hn₁ hn₂), hb₃, ?_⟩
    simp only [tailOk, Cfg.Term.edges, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq]
    refine ⟨hd₃, fun x hx => ?_⟩
    rw [ha₃ _ hl₂]; exact hd₂ x hx

/-! ## Compiling a statement -/

section

variable {B : Lc.Stmt} {F : Cfg.Func}

/-- The function body's facts the `goto`s need: its binders distinct and
none a parameter, its labels below `N`, and every labelled statement's
annotation its set. -/
structure BodyOk (B : Lc.Stmt) (P : List SlotId) (N : Nat) (A : Label → List SlotId) : Prop where
  nodup : B.binders.Nodup
  par : ∀ x ∈ B.binders, x ∉ P
  labels : ∀ l ∈ B.labels, l < N
  lab : LabOk P A (labSets B [])

theorem BodyOk.agree {P : List SlotId} {N n : Nat} {A A' : Label → List SlotId} (h : BodyOk B P N A)
    (ha : Agree n A A') (hn : N ≤ n) : BodyOk B P N A' :=
  ⟨h.nodup, h.par, h.labels, ha.lab P (fun p hp => Nat.lt_of_lt_of_le (h.labels p.1
    (by rw [← labSets_labels B []]; exact List.mem_map_of_mem hp)) hn) h.lab⟩

/-- A `goto`'s code: it frees the enclosing scopes it leaves, enters the
scopes of its path it does not keep, and jumps to its label, whose
annotation has the slots of every scope on the path. -/
theorem goto_disc {P : List SlotId} {N : Nat} {A : Label → List SlotId} (hB : BodyOk B P N A) {env : List Ctl}
    {l : Nat} {path : List (List SlotId)} (hs : StmtOK B F env (.goto l path)) :
    tailOk A (scopeSlots env ++ P)
      (freeOf ((scopeSlots env).filter (· ∉ Lc.keptSlots (scopeSlots env) path)) ++
        allocs (path.drop (Lc.keptScopes (scopeSlots env) path).length)) (goto l) = true := by
  have hg := hs.gotos
  simp only [Lc.Stmt.gotosOk] at hg
  split at hg
  case h_2 => cases hg
  rename_i fs t hseek
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨hpath, hord⟩, hin⟩ := hg
  generalize hS : scopeSlots env = S at hord hin ⊢
  generalize hK : Lc.keptSlots S path = K at hord ⊢
  have hm := Lc.mem_of_seek hseek
  have hsub := Lc.mem_cands_binders hm.1
  have hlid : t.labelId = some l := labelId_of_hits' hm.2
  obtain ⟨S', hS'm, hS'⟩ := cands_labSets (S := []) hm.1 hlid
  have hAl : ∀ x, x ∈ path.flatten ∨ x ∈ P → x ∈ A l := by
    intro x hx
    have := (hB.lab _ hS'm x).2
    rcases hx with hx | hx
    · exact this (List.mem_append_left _ (hS' x (.inl (by rw [hpath]; exact hx))))
    · exact this (List.mem_append_right _ hx)
  have hpb : ∀ x ∈ path.flatten, x ∈ B.binders := fun x hx =>
    hsub.subset (List.mem_append_left _ (by rw [hpath]; exact hx))
  have hKsub : ∀ x ∈ K, x ∈ S := fun x hx => by
    rw [← hord] at hx; exact (List.mem_filter.1 hx).1
  have hKpath : ∀ x ∈ K, x ∈ path.flatten := fun x hx => by
    rw [← hK] at hx
    simp only [Lc.keptSlots, Lc.keptScopes, List.mem_flatten, List.mem_reverse] at hx
    obtain ⟨ss, hss, hx⟩ := hx
    exact List.mem_flatten.2 ⟨ss, (List.takeWhile_sublist _).subset hss, hx⟩
  have hent : ∀ x ∈ (path.drop (Lc.keptScopes S path).length).flatten, x ∈ path.flatten := fun x hx => by
    obtain ⟨ss, hss, hx⟩ := List.mem_flatten.1 hx
    exact List.mem_flatten.2 ⟨ss, List.mem_of_mem_drop hss, hx⟩
  apply tailOk_freeOf
  refine tailOk_allocs _ _ ?_ (fun x hx hx' => ?_) (fun x hx => ?_)
  · have hnd : path.flatten.Nodup := by
      rw [← hpath]; exact (hB.nodup.sublist hsub).sublist (List.sublist_append_left _ _)
    have : (path.drop (Lc.keptScopes S path).length).flatten.Sublist path.flatten := by
      conv => rhs; rw [← List.take_append_drop (Lc.keptScopes S path).length path]
      rw [List.flatten_append]; exact List.sublist_append_right _ _
    exact hnd.sublist this
  · obtain ⟨hx, hnx⟩ := List.mem_filter.1 hx
    simp only [List.mem_filter, decide_eq_true_eq, not_and, Decidable.not_not] at hnx
    rcases List.mem_append.1 hx with hx | hx
    · exact hin x hx' hx
    · exact hB.par x (hpb x (hent x hx')) hx
  · rcases hx with hx | hx
    · exact hAl x (.inl (hent x hx))
    · obtain ⟨hx, hnx⟩ := List.mem_filter.1 hx
      simp only [List.mem_filter, decide_eq_true_eq, not_and, Decidable.not_not] at hnx
      rcases List.mem_append.1 hx with hx | hx
      · exact hAl x (.inl (hKpath x (hnx hx)))
      · exact hAl x (.inr hx)

/-- A `switch`'s code entering the scopes on the path to a labelled
statement of its body, then jumping to it. -/
theorem enter_disc {P : List SlotId} {A : Label → List SlotId} {env : List Ctl} {w : Bits} {sg : Bool}
    {e : Expr (.int w sg)} {body : Lc.Stmt} (hs : StmtOK B F env (.switch e body)) (hP : P = F.params.map (·.1))
    (hlab : LabOk P A (labSets body (scopeSlots env))) {sw : Bool} {p : List Lc.PathFrame × Lc.Stmt} {l : Nat}
    (hp : p ∈ body.cands sw) (hl : p.2.labelId = some l) :
    tailOk A (scopeSlots env ++ P) (enterTail (Lc.PathFrame.scopes p.1) l).1 (enterTail (Lc.PathFrame.scopes p.1) l).2 = true := by
  have hsub := Lc.mem_cands_binders hp
  obtain ⟨S', hS'm, hS'⟩ := cands_labSets (S := scopeSlots env) hp hl
  have hbin : ∀ x ∈ (Lc.PathFrame.scopes p.1).flatten, x ∈ body.binders :=
    fun x hx => hsub.subset (List.mem_append_left _ hx)
  refine tailOk_allocs _ _ ((hs.nodup.sublist hsub).sublist (List.sublist_append_left _ _))
    (fun x hx hx' => ?_) (fun x hx => ?_)
  · rcases List.mem_append.1 hx with hx | hx
    · exact hs.disj x (hbin x hx') hx
    · exact hs.par x (hbin x hx') (hP ▸ hx)
  · have := (hlab _ hS'm x).2
    rcases hx with hx | hx
    · exact this (List.mem_append_left _ (hS' x (.inl hx)))
    · rcases List.mem_append.1 hx with hx | hx
      · exact this (List.mem_append_left _ (hS' x (.inr hx)))
      · exact this (List.mem_append_right _ hx)

/-- **Compiling a statement keeps the annotation's invariant**: from an
annotation that the blocks built so far and the code `k` respect, one
that agrees with it below the counter, that every block built respects,
and that the code `go` returns respects, from the enclosing scopes'
slots and the parameters. -/
theorem go_disc {S : List SlotId} {N : Nat} {P : List SlotId} (hP : P = F.params.map (·.1)) :
    ∀ (s : Lc.Stmt) {Q : List Label} {env : List Ctl} {k : Tail} {st : St} {A : Label → List SlotId},
      Inv S Dy (s.labels ++ Q) st → TailOK S Dy st.next k → EnvOK S st.next env → ScopesIn S s →
      GotosIn S N s → N ≤ st.next → StmtOK B F env s → BodyOk B P N A →
      LabOk P A (labSets s (scopeSlots env)) → EnvDisc P A env → BlocksOk A st.blocks →
      tailOk A (scopeSlots env ++ P) k.1 k.2 = true → (∀ x ∈ s.dynSlots, x ∈ Dy) →
      ∃ A', Agree st.next A A' ∧ BlocksOk A' (go s env k st).2.blocks ∧
        tailOk A' (scopeSlots env ++ P) (go s env k st).1.1 (go s env k st).1.2 = true
  | .skip, _, _, _, _, A, _, _, _, _, _, _, _, _, _, _, hb, hk, hdy => ⟨A, Agree.refl _ _, hb, hk⟩
  | .instr i, _, _, k, _, A, _, _, _, _, _, _, _, _, _, _, hb, hk, hdy => ⟨A, Agree.refl _ _, hb, by simpa [go, tailOk] using hk⟩
  | .seq a b, Q, env, k, st, A, hi, hk, he, hs, hg, hN, hso, hB, hlab, hed, hb, hkd, hdy => by
    have hi' : Inv S Dy (b.labels ++ (a.labels ++ Q)) st :=
      hi.perm (by simp only [Lc.Stmt.labels, List.append_assoc]; exact List.perm_append_comm_assoc _ _ _)
    have hlt : ∀ l ∈ (a.seq b).labels, l < st.next := fun l hl => (hi.pending l (List.mem_append_left _ hl)).1
    have hlab' : ∀ p ∈ labSets (a.seq b) (scopeSlots env), p.1 < st.next := fun p hp =>
      hlt _ (by rw [← labSets_labels _ (scopeSlots env)]; exact List.mem_map_of_mem hp)
    obtain ⟨hi₁, hk₁, hn₁⟩ := go_spec b hi' hk he hs.2 hg.2 hN (fun x hx => hdy x (by simp [Lc.Stmt.dynSlots, hx]))
    obtain ⟨A₁, ha₁, hb₁, hd₁⟩ := go_disc hP b hi' hk he hs.2 hg.2 hN hso.seq.2 hB
      (fun p hp => hlab p (by simp [labSets, hp])) hed hb hkd
      (fun x hx => hdy x (by simp [Lc.Stmt.dynSlots, hx]))
    have hlab₁ := ha₁.lab P hlab' hlab
    obtain ⟨A₂, ha₂, hb₂, hd₂⟩ := go_disc hP a hi₁ hk₁ (he.mono hn₁) hs.1 hg.1 (Nat.le_trans hN hn₁) hso.seq.1
      (hB.agree ha₁ hN) (fun p hp => hlab₁ p (by simp [labSets, hp])) (ha₁.env P he hed) hb₁ hd₁
      (fun x hx => hdy x (by simp [Lc.Stmt.dynSlots, hx]))
    exact ⟨A₂, ha₁.trans ha₂ hn₁, hb₂, hd₂⟩
  | .ite c a b, Q, env, k, st, A, hi, hk, he, hs, hg, hN, hso, hB, hlab, hed, hb, hkd, hdy => by
    dsimp only [go]
    have hi' : Inv S Dy (a.labels ++ (b.labels ++ Q)) st := by simpa [Lc.Stmt.labels, List.append_assoc] using hi
    have hlab' : ∀ p ∈ labSets (.ite c a b) (scopeSlots env), p.1 < st.next := fun p hp =>
      (hi.pending p.1 (List.mem_append_left _ (by rw [← labSets_labels _ (scopeSlots env)]; exact List.mem_map_of_mem hp))).1
    obtain ⟨hi₁, hl₁, hn₁⟩ := mat_spec hi' hk
    obtain ⟨A₁, ha₁, hb₁, hd₁⟩ := mat_disc hi' hk hb hkd
    have hlab₁ := ha₁.lab P hlab' hlab
    obtain ⟨hi₂, hk₂, hn₂⟩ := go_spec a hi₁ (tail_goto hl₁) (he.mono hn₁) hs.1 hg.1 (Nat.le_trans hN hn₁)
      (fun x hx => hdy x (by simp [Lc.Stmt.dynSlots, hx]))
    obtain ⟨A₂, ha₂, hb₂, hd₂⟩ := go_disc hP a hi₁ (tail_goto hl₁) (he.mono hn₁) hs.1 hg.1 (Nat.le_trans hN hn₁)
      hso.ite.1 (hB.agree ha₁ hN) (fun p hp => hlab₁ p (by simp [labSets, hp])) (ha₁.env P he hed) hb₁
      (tailOk_goto hd₁)
      (fun x hx => hdy x (by simp [Lc.Stmt.dynSlots, hx]))
    have ha₁₂ := ha₁.trans ha₂ hn₁
    obtain ⟨hi₃, hl₃, hn₃⟩ := mat_spec hi₂ hk₂
    obtain ⟨A₃, ha₃, hb₃, hd₃⟩ := mat_disc hi₂ hk₂ hb₂ hd₂
    have ha₁₃ := ha₁₂.trans ha₃ (Nat.le_trans hn₁ hn₂)
    have hn₃' : st.next ≤ _ := Nat.le_trans hn₁ (Nat.le_trans hn₂ hn₃)
    have hl₁' := Nat.lt_of_lt_of_le hl₁ (Nat.le_trans hn₂ hn₃)
    obtain ⟨hi₄, hk₄, hn₄⟩ := go_spec b hi₃ (tail_goto hl₁') (he.mono hn₃') hs.2 hg.2 (Nat.le_trans hN hn₃')
      (fun x hx => hdy x (by simp [Lc.Stmt.dynSlots, hx]))
    have hgoto : tailOk A₃ (scopeSlots env ++ P) [] (goto (mat k st).1) = true := by
      apply tailOk_goto; intro x hx
      rw [ha₃ _ (Nat.lt_of_lt_of_le hl₁ hn₂), ha₂ _ hl₁]; exact hd₁ x hx
    obtain ⟨A₄, ha₄, hb₄, hd₄⟩ := go_disc hP b hi₃ (tail_goto hl₁') (he.mono hn₃') hs.2 hg.2
      (Nat.le_trans hN hn₃') hso.ite.2 (hB.agree ha₁₃ hN)
      (fun p hp => (ha₁₃.lab P hlab' hlab) p (by simp [labSets, hp])) (ha₁₃.env P he hed) hb₃ hgoto
      (fun x hx => hdy x (by simp [Lc.Stmt.dynSlots, hx]))
    obtain ⟨hi₅, hl₅, hn₅⟩ := mat_spec hi₄ hk₄
    obtain ⟨A₅, ha₅, hb₅, hd₅⟩ := mat_disc hi₄ hk₄ hb₄ hd₄
    refine ⟨A₅, (ha₁₃.trans ha₄ hn₃').trans ha₅ (Nat.le_trans hn₃' hn₄), hb₅, ?_⟩
    simp only [tailOk, Cfg.Term.edges, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun x hx => ?_, hd₅⟩
    rw [ha₅ _ (Nat.lt_of_lt_of_le hl₃ hn₄), ha₄ _ hl₃]; exact hd₃ x hx
  | .block body, Q, env, k, st, A, hi, hk, he, hs, hg, hN, hso, hB, hlab, hed, hb, hkd, hdy => by
    have hlab' : ∀ p ∈ labSets (.block body) (scopeSlots env), p.1 < st.next := fun p hp =>
      (hi.pending p.1 (List.mem_append_left _ (by rw [← labSets_labels _ (scopeSlots env)]; exact List.mem_map_of_mem hp))).1
    obtain ⟨hi₁, hl₁, hn₁⟩ := mat_spec hi hk
    obtain ⟨A₁, ha₁, hb₁, hd₁⟩ := mat_disc hi hk hb hkd
    obtain ⟨A₂, ha₂, hb₂, hd₂⟩ := go_disc hP body hi₁ (tail_goto hl₁) (env_target (he.mono hn₁) hl₁) hs hg
      (Nat.le_trans hN hn₁) (hso.block _) (hB.agree ha₁ hN) (ha₁.lab P hlab' hlab)
      ⟨hd₁, ha₁.env P he hed⟩ hb₁ (tailOk_goto hd₁)
      (fun x hx => hdy x (by simp [Lc.Stmt.dynSlots, hx]))
    exact ⟨A₂, ha₁.trans ha₂ hn₁, hb₂, hd₂⟩
  | .loop body, Q, env, k, st, A, hi, hk, he, hs, hg, hN, hso, hB, hlab, hed, hb, hkd, hdy => by
    have hlab' : ∀ p ∈ labSets (.loop body) (scopeSlots env), p.1 < st.next := fun p hp =>
      (hi.pending p.1 (List.mem_append_left _ (by rw [← labSets_labels _ (scopeSlots env)]; exact List.mem_map_of_mem hp))).1
    obtain ⟨hi₁, hl₁, hn₁⟩ := mat_spec hi hk
    obtain ⟨A₁, ha₁, hb₁, hd₁⟩ := mat_disc hi hk hb hkd
    have hf := (inv_fresh hi₁).perm (List.perm_middle (a := (mat k st).2.next) (l₁ := body.labels) (l₂ := Q)).symm
    have hlt : (mat k st).2.next < (fresh (mat k st).2).2.next := Nat.lt_succ_self _
    -- The loop head: the enclosing scopes' slots.
    let h₀ := (mat k st).2.next
    let A₂ : Label → List SlotId := fun x => if x = h₀ then scopeSlots env ++ P else A₁ x
    have ha₂ : Agree (mat k st).2.next A₁ A₂ := fun x hx => by simp [A₂, h₀, Nat.ne_of_lt hx]
    have ha₁₂ := ha₁.trans ha₂ hn₁
    obtain ⟨hi₂, hk₂, hn₂⟩ := go_spec body hf (tail_goto hlt)
      (env_target (he.mono (Nat.le_trans hn₁ (Nat.le_of_lt hlt))) (Nat.lt_trans hl₁ hlt)) hs hg
      (Nat.le_trans hN (Nat.le_trans hn₁ (Nat.le_of_lt hlt))) (fun x hx => hdy x (by simp [Lc.Stmt.dynSlots, hx]))
    have hbf : BlocksOk A₂ (fresh (mat k st).2).2.blocks := by
      have := Agree.blocks ha₂ hi₁ hb₁; exact this
    obtain ⟨A₃, ha₃, hb₃, hd₃⟩ := go_disc hP body hf (tail_goto hlt)
      (env_target (he.mono (Nat.le_trans hn₁ (Nat.le_of_lt hlt))) (Nat.lt_trans hl₁ hlt)) hs hg
      (Nat.le_trans hN (Nat.le_trans hn₁ (Nat.le_of_lt hlt))) (hso.loop _) (hB.agree ha₁₂ hN)
      (ha₁₂.lab P hlab' hlab)
      ⟨by rw [ha₂ _ hl₁]; exact hd₁, ha₁₂.env P he hed⟩ hbf (tailOk_goto fun x hx => by
        show x ∈ A₂ h₀
        simp only [A₂, ite_true]; exact hx)
      (fun x hx => hdy x (by simp [Lc.Stmt.dynSlots, hx]))
    have hh : A₃ h₀ = scopeSlots env ++ P := by
      rw [ha₃ _ hlt]; simp [A₂, h₀]
    refine ⟨A₃, ha₁₂.trans ha₃ (Nat.le_trans hn₁ (Nat.le_of_lt hlt)), ?_, ?_⟩
    · intro lb hlb
      simp only [go, emit, List.mem_append, List.mem_singleton] at hlb
      rcases hlb with hlb | rfl
      · exact hb₃ lb hlb
      · show tailOk A₃ (A₃ h₀) _ _ = true
        rw [hh]; exact hd₃
    · show tailOk A₃ (scopeSlots env ++ P) [] (goto h₀) = true
      exact tailOk_goto fun x hx => by rw [hh]; exact hx
  | .exit n, _, env, _, st, A, _, _, _, _, _, _, _, _, _, hed, hb, _, hdy =>
    ⟨A, Agree.refl _ _, hb, exitTail_disc env n [] _ hed fun x hx => .inr hx⟩
  | .scope ss body, Q, env, k, st, A, hi, hk, he, hs, hg, hN, hso, hB, hlab, hed, hb, hkd, hdy => by
    obtain ⟨hssnd, hssd, hso'⟩ := hso.scope
    have hk' : TailOK S Dy st.next (.free ss :: k.1, k.2) :=
      TailOK.cons (instOK_free fun x hx => .inl (hs.1 x hx)) hk
    have he' : EnvOK S st.next (.scope ss :: env) := ⟨fun l h => by
        rcases List.mem_cons.1 h with h | h
        · cases h
        · exact he.1 l h,
      fun ss' h => by
        rcases List.mem_cons.1 h with h | h
        · cases h; exact hs.1
        · exact he.2 ss' h⟩
    have hkd' : tailOk A (scopeSlots (.scope ss :: env) ++ P) (.free ss :: k.1) k.2 = true := by
      simp only [tailOk]
      refine tailOk_anti _ hkd fun x hx => ?_
      simp only [scopeSlots, List.mem_filter, List.mem_append, decide_eq_true_eq] at hx ⊢
      rcases hx with ⟨(hx | hx) | hx, hn⟩
      · exact absurd hx hn
      · exact .inl hx
      · exact .inr hx
    obtain ⟨A₁, ha₁, hb₁, hd₁⟩ := go_disc hP body hi hk' he' hs.2 hg hN hso' hB hlab hed hb hkd'
      (fun x hx => hdy x (by simp [Lc.Stmt.dynSlots, hx]))
    refine ⟨A₁, ha₁, hb₁, ?_⟩
    simp only [go, tailOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hssnd, fun x hx hx' => ?_⟩, by simpa [scopeSlots, List.append_assoc] using hd₁⟩
    rcases List.mem_append.1 hx' with hx' | hx'
    · exact hssd x hx hx'
    · exact hso.par x (by simp [Lc.Stmt.binders, hx]) (hP ▸ hx')
  | .ret v, _, _, _, _, A, _, _, _, _, _, _, _, _, _, _, hb, _, hdy => ⟨A, Agree.refl _ _, hb, by simp [go, tailOk, Cfg.Term.edges]⟩
  -- A dynamic allocation leaves the set unchanged; a `dynFree` only
  -- shrinks it.
  | .dynAlloc .., _, _, _, _, A, _, _, _, _, _, _, _, _, _, _, hb, hkd, _
  | .alloca .., _, _, _, _, A, _, _, _, _, _, _, _, _, _, _, hb, hkd, _ =>
    ⟨A, Agree.refl _ _, hb, by simpa [go, tailOk] using hkd⟩
  | .dynFree _, _, _, _, _, A, _, _, _, _, _, _, _, _, _, _, hb, hkd, _ =>
    ⟨A, Agree.refl _ _, hb, by
      simp only [go, tailOk]; exact tailOk_anti _ hkd fun x hx => (List.mem_filter.1 hx).1⟩
  | .dynExit ss j, Q, env, k, st, A, hi, hk, he, hs, hg, hN, hso, hB, _, hed, hb, hkd, hdy => by
    have hi' : Inv S Dy (j.labels ++ Q) st := by rw [hs.1]; exact hi
    have hlj : labSets j (scopeSlots env) = [] := List.map_eq_nil_iff.1 (by rw [labSets_labels]; exact hs.1)
    obtain ⟨A₁, ha₁, hb₁, hd₁⟩ := go_disc hP j hi' hk he hs.2 hg hN hso.dynExit.1 hB
      (by rw [hlj]; intro p hp; cases hp) hed hb hkd (fun x hx => hdy x (by simp [Lc.Stmt.dynSlots, hx]))
    exact ⟨A₁, ha₁, hb₁, tailOk_dynExitTail ss hd₁⟩
  | .trap, _, _, _, _, A, _, _, _, _, _, _, _, _, _, _, hb, _, hdy => ⟨A, Agree.refl _ _, hb, by simp [go, tailOk, Cfg.Term.edges]⟩
  | .callMem .., _, _, _, _, A, _, _, _, _, _, _, _, _, _, _, hb, hkd, _
  | .endFull, _, _, _, _, A, _, _, _, _, _, _, _, _, _, _, hb, hkd, _ =>
    ⟨A, Agree.refl _ _, hb, by simpa [go, tailOk] using hkd⟩
  | .label l b, Q, env, k, st, A, hi, hk, he, hs, hg, hN, hso, hB, hlab, hed, hb, hkd, hdy
  | .case l _ _ b, Q, env, k, st, A, hi, hk, he, hs, hg, hN, hso, hB, hlab, hed, hb, hkd, hdy
  | .dflt l b, Q, env, k, st, A, hi, hk, he, hs, hg, hN, hso, hB, hlab, hed, hb, hkd, hdy => by
    have hl : l < st.next := (hi.pending l (by simp [Lc.Stmt.labels])).1
    have hi' : Inv S Dy (b.labels ++ (l :: Q)) st :=
      hi.perm (by simp only [Lc.Stmt.labels, List.cons_append]; exact List.perm_middle.symm)
    have hlabs : ∀ p ∈ labSets b (scopeSlots env), p.1 < st.next := fun p hp =>
      (hi'.pending p.1 (List.mem_append_left _ (by rw [← labSets_labels _ (scopeSlots env)]; exact List.mem_map_of_mem hp))).1
    obtain ⟨hi₁, hk₁, hn₁⟩ := go_spec b hi' hk he hs hg hN
      (fun x hx => hdy x (by simp [Lc.Stmt.dynSlots, hx]))
    obtain ⟨A₁, ha₁, hb₁, hd₁⟩ := go_disc hP b hi' hk he hs hg hN
      (by first | exact hso.label | exact hso.case | exact hso.dflt) hB
      (fun p hp => hlab p (by simp [labSets, hp])) hed hb hkd
      (fun x hx => hdy x (by simp [Lc.Stmt.dynSlots, hx]))
    have hAl : ∀ x, x ∈ A₁ l ↔ x ∈ scopeSlots env ++ P := by
      intro x; rw [ha₁ _ hl]; exact hlab (l, scopeSlots env) (by simp [labSets]) x
    refine ⟨A₁, ha₁, ?_, tailOk_goto fun x hx => (hAl x).2 hx⟩
    intro lb hlb
    simp only [go, emit, List.mem_append, List.mem_singleton] at hlb
    rcases hlb with hlb | rfl
    · exact hb₁ lb hlb
    · exact tailOk_anti _ hd₁ fun x hx => (hAl x).1 hx
  | .goto l path, _, env, _, st, A, _, _, _, _, _, _, hso, hB, _, _, hb, _, hdy =>
    ⟨A, Agree.refl _ _, hb, goto_disc hB hso⟩
  | .switch e body, Q, env, k, st, A, hi, hk, he, hs, hg, hN, hso, hB, hlab, hed, hb, hkd, hdy => by
    have hlab' : ∀ p ∈ labSets (.switch e body) (scopeSlots env), p.1 < st.next := fun p hp =>
      (hi.pending p.1 (List.mem_append_left _ (by rw [← labSets_labels _ (scopeSlots env)]; exact List.mem_map_of_mem hp))).1
    have hlab_ : ∀ l ∈ body.labels, l < st.next := fun l hl => (hi.pending l (List.mem_append_left _ hl)).1
    obtain ⟨hi₁, hl₁, hn₁⟩ := mat_spec hi hk
    obtain ⟨A₁, ha₁, hb₁, hd₁⟩ := mat_disc hi hk hb hkd
    obtain ⟨hi₂, -, hn₂⟩ := go_spec body hi₁ (tail_goto hl₁) (env_target (he.mono hn₁) hl₁) hs hg
      (Nat.le_trans hN hn₁) (fun x hx => hdy x (by simp [Lc.Stmt.dynSlots, hx]))
    obtain ⟨A₂, ha₂, hb₂, -⟩ := go_disc hP body hi₁ (tail_goto hl₁) (env_target (he.mono hn₁) hl₁) hs hg
      (Nat.le_trans hN hn₁) (hso.switch _) (hB.agree ha₁ hN) (ha₁.lab P hlab' hlab)
      ⟨hd₁, ha₁.env P he hed⟩ hb₁ (tailOk_goto hd₁)
      (fun x hx => hdy x (by simp [Lc.Stmt.dynSlots, hx]))
    have ha₁₂ := ha₁.trans ha₂ hn₁
    have hlab₂ : LabOk P A₂ (labSets body (scopeSlots env)) := ha₁₂.lab P hlab' hlab
    have hn := Nat.le_trans hn₁ hn₂
    -- The tests and the fallback, as `go_spec` bounds them.
    have hfb : TailOK S Dy (go body (.target (mat k st).1 :: env) ([], goto (mat k st).1) (mat k st).2).2.next
        (switchFallback body (mat k st).1) := by
      unfold switchFallback; split
      · rename_i fs t hd
        have ht := (Lc.mem_of_seek hd).1
        obtain ⟨l', h1, h2⟩ := Lc.mem_cands_label ht
        simp only at h1
        rw [h1]
        exact tail_enter (cands_scopes (s := body) hs ht) (Nat.lt_of_lt_of_le (hlab_ _ h2) hn)
      · exact tail_goto (Nat.lt_of_lt_of_le hl₁ hn₂)
    have hfbd : tailOk A₂ (scopeSlots env ++ P) (switchFallback body (mat k st).1).1
        (switchFallback body (mat k st).1).2 = true := by
      unfold switchFallback; split
      · rename_i fs t hd
        have ht := (Lc.mem_of_seek hd).1
        obtain ⟨l', h1, -⟩ := Lc.mem_cands_label ht
        simp only at h1
        rw [h1]
        exact enter_disc hso hP hlab₂ ht h1
      · exact tailOk_goto fun x hx => by rw [ha₂ _ hl₁]; exact hd₁ x hx
    have hcs : ∀ c ∈ switchTests e body (switchFallback body (mat k st).1),
        TailOK S Dy (go body (.target (mat k st).1 :: env) ([], goto (mat k st).1) (mat k st).2).2.next c.2 ∧
          tailOk A₂ (scopeSlots env ++ P) c.2.1 c.2.2 = true := by
      intro c hc
      unfold switchTests at hc
      split at hc
      · simp only [List.mem_singleton] at hc; subst hc; exact ⟨hfb, hfbd⟩
      · simp only [List.mem_map] at hc
        obtain ⟨p, hp, rfl⟩ := hc
        have ht := (Lc.mem_caseCands hp).1
        obtain ⟨l', h1, h2⟩ := Lc.mem_cands_label ht
        simp only [caseEntry, h1, Option.getD_some]
        exact ⟨tail_enter (cands_scopes (s := body) hs ht) (Nat.lt_of_lt_of_le (hlab_ _ h2) hn),
          enter_disc hso hP hlab₂ ht h1⟩
    obtain ⟨A₃, ha₃, hb₃, hd₃⟩ := chain_disc P _ _ hi₂ (fun c hc => (hcs c hc).1) hfb hb₂
      (fun c hc => (hcs c hc).2) hfbd
    exact ⟨A₃, ha₁₂.trans ha₃ hn, hb₃, hd₃⟩

end

/-! ## The function -/

/-- **The linearisation of a checked function has a slot discipline.** -/
theorem lineariseFunc_disc {f : Lc.Func} (h : f.check = true) : FuncDisc (lineariseFunc f) := by
  have hp := Proof.Lower.funcPre_of_check h
  have hso : StmtOK f.body (lineariseFunc f) [] f.body := stmtOK_body h
  let P := (lineariseFunc f).params.map (·.1)
  let N := firstLabel f.body
  let A₀ : Label → List SlotId := fun l => annOf (labSets f.body []) l ++ P
  have hkeys : ((labSets f.body []).map (·.1)).Nodup := by rw [labSets_labels]; exact hp.labels
  have hB : BodyOk f.body P N A₀ := by
    refine ⟨hso.nodup, fun x hx hx' => hso.par x hx hx', fun l hl => hp.labelsLt l hl, ?_⟩
    intro q hq x
    simp only [A₀, annOf, lookup_of_mem hkeys hq, Option.getD_some]
  have hi₀ := inv_start (D := f.dyns.map (·.id)) (f.slots.map (·.id)) f.body hp.labels hp.labelsLt hp.labelsAll
  obtain ⟨A, -, hb, hd⟩ := go_disc (B := f.body) (F := lineariseFunc f) (N := N) (Q := []) (k := ([], .ret none []))
    (A := A₀) (rfl : P = _) f.body (by simpa using hi₀)
    ⟨by simp [Cfg.Term.edges], by simp, by simp⟩ ⟨by simp, by simp⟩ hp.scopes hp.gotos (Nat.le_refl _) hso hB
    (fun q hq x => hB.lab q hq x) trivial (fun _ h => by cases h) (by simp [tailOk, Cfg.Term.edges]) hp.dynSlots
  obtain ⟨hi, hk, -⟩ := go_spec f.body (P := []) (env := []) (k := ([], .ret none []))
    (by simpa using hi₀) ⟨by simp [Cfg.Term.edges], by simp, by simp⟩ ⟨by simp, by simp⟩ hp.scopes hp.gotos
    (Nat.le_refl _) hp.dynSlots
  -- The entry block: the parameters.
  let t := go f.body [] ([], .ret none []) ⟨firstLabel f.body, []⟩
  let A' : Label → List SlotId := fun x => if x = t.2.next then P else A x
  have ha : Agree t.2.next A A' := fun x hx => by simp [A', Nat.ne_of_lt hx]
  refine ⟨A', ?_⟩
  simp only [funcOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun q hq => ?_, fun lb hlb => ?_⟩
  · simp only [lineariseFunc, Linearise.body, fresh, A', t, ↓reduceIte, P]
    exact List.mem_map_of_mem hq
  · simp only [lineariseFunc, Linearise.body, emit, fresh, List.mem_append, List.mem_singleton] at hlb
    rcases hlb with hlb | rfl
    · exact Agree.blocks ha hi hb lb hlb
    · show tailOk A' (A' t.2.next) t.1.1 t.1.2 = true
      simp only [A', ↓reduceIte]
      rw [ha.tail hk]
      simpa [scopeSlots] using hd

/-- **Linearisation gives every function a slot discipline.** -/
theorem linearise_slotDisc {q : Lc.Unit} (hok : Lc.Ok q) : SlotDisc (linearise q) := by
  intro f hf
  simp only [linearise, List.mem_map] at hf
  obtain ⟨fn, hfn, rfl⟩ := hf
  have hck : fn.check = true := by
    simp only [Lc.Ok, Lc.Unit.check, Bool.and_eq_true, List.all_eq_true] at hok; exact hok.2 fn hfn
  exact lineariseFunc_disc hck

end VerifiedCC.Proof.Opt
