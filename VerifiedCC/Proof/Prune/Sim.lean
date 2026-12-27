/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Prune.Basic
import VerifiedCC.Proof.Opt.BSim
import VerifiedCC.IR.Cfg.Lts

/-!
# The prune keeps the semantics: a lockstep simulation

Milestone 9, docs/design/VLA.md section 4.3. The prune (`Cfg.prune`)
refines its input in the open semantics over block memory, with no
escape at all (`Opt.MxBSim`, so `Opt.Refines MO` for every marking, and
`Sem.Refines`), in the shape of the passes' proofs
(`Proof.Ssa.correct`): `prune_refines`.

The simulation relates each state of the input to that state with each
activation's function pruned (`prState`; the code a state runs is not
changed), when every activation runs the rest of a block reachable from
its function's entry (`Inv`: no execution enters an unreachable block).
The two take the same steps, with the same events:

* a step reads a function by its name, signature, static slots,
  parameters and entry (unchanged, `pruneFunc_name` and its siblings;
  not by `Opt.Header`, whose `dyns` the prune can shrink), its blocks (a
  pruned function's block is the input's, `pruneFunc_block_some`, and
  the input's at a reachable label is the pruned one's,
  `pruneFunc_block_reach`: the targets of a reachable block's edges and
  the entry are reachable), and the declaration of a dynamic slot a
  `dynAlloc` allocates (kept: the `dynAlloc` is in a kept block,
  `pruneFunc_dynDecl_named`);
* the units' symbols and declarations are the input's, and a function
  found by symbol is the input's pruned (`syms_prune`, `funcIn_prune`).
-/

namespace VerifiedCC.Proof.Prune

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Sem
open VerifiedCC.Proof.Opt (MxBSim)

/-! ## The states of the output -/

/-- An activation of the output: its function pruned. -/
def prAct (a : Act) : Act := { a with fn := pruneFunc a.fn }

theorem prAct_start (u : Nat) (fn : Func) (σ : SlotId → Option C.BlockId) (bs : List C.BlockId) (vs : List C.Val) :
    prAct (Act.start u fn σ bs vs) = Act.start u (pruneFunc fn) σ bs vs := by
  simp [prAct, Act.start]

/-- A suspended frame of the output. -/
def prFrame : Frame → Frame
  | .internal dst body term a => .internal dst body term (prAct a)
  | .pending f args hist rt dst body term a => .pending f args hist rt dst body term (prAct a)

/-- **A state of the output**: the input's, with its functions pruned. -/
def prState : State → State
  | .run body term a stk m => .run body term (prAct a) (stk.map prFrame) m
  | .wait stk m => .wait (stk.map prFrame) m
  | .wrong => .wrong
  | .envWrong => .envWrong
  | .halted => .halted
  | .trapped => .trapped
  | .refused => .refused

@[simp] theorem prAct_fn (a : Act) : (prAct a).fn = pruneFunc a.fn := rfl

/-! ## The invariant: code in reachable blocks -/

/-- The code `body`, `term` is the rest of a block of `fn` reachable from
its entry. -/
def CodeIn (fn : Func) (body : List Inst) (term : Term) : Prop :=
  ∃ l b, Reachable fn l ∧ fn.block l = some b ∧ term = b.term ∧ body <:+ b.body

/-- A suspended frame's code is in a reachable block. -/
def FrameIn : Frame → Prop
  | .internal _ body term a => CodeIn a.fn body term
  | .pending _ _ _ _ _ body term a => CodeIn a.fn body term

/-- **The invariant**: every activation runs the rest of a reachable
block. -/
def Inv : State → Prop
  | .run body term a stk _ => CodeIn a.fn body term ∧ ∀ fr ∈ stk, FrameIn fr
  | .wait stk _ => ∀ fr ∈ stk, FrameIn fr
  | _ => True

section
variable {fn : Func}

theorem CodeIn.tail {i : Inst} {body : List Inst} {term : Term} (h : CodeIn fn (i :: body) term) :
    CodeIn fn body term := by
  obtain ⟨l, b, hr, hb, ht, hs⟩ := h
  exact ⟨l, b, hr, hb, ht, (List.suffix_cons i body).trans hs⟩

theorem CodeIn.head {i : Inst} {body : List Inst} {term : Term} (h : CodeIn fn (i :: body) term) :
    ∃ l b, Reachable fn l ∧ fn.block l = some b ∧ i ∈ b.body := by
  obtain ⟨l, b, hr, hb, -, hs⟩ := h
  exact ⟨l, b, hr, hb, hs.subset List.mem_cons_self⟩

theorem CodeIn.entry {eb : Block} (h : fn.block fn.entry = some eb) : CodeIn fn eb.body eb.term :=
  ⟨_, eb, ⟨_, .refl⟩, h, rfl, List.suffix_refl _⟩

theorem CodeIn.target {term : Term} (h : CodeIn fn [] term) {e : Edge} (he : e ∈ term.edges) :
    Reachable fn e.target := by
  obtain ⟨l, b, ⟨ls, hp⟩, hb, rfl, -⟩ := h
  exact ⟨_, .step hp ⟨b, hb, e, he, rfl⟩⟩

theorem CodeIn.take {term : Term} (h : CodeIn fn [] term) {e : Edge} (he : e ∈ term.edges) {blk : Block}
    (hb : fn.block e.target = some blk) : CodeIn fn blk.body blk.term :=
  ⟨_, blk, h.target he, hb, rfl, List.suffix_refl _⟩

/-- The dynamic slot of a `dynAlloc` the code runs keeps its declaration. -/
theorem CodeIn.dynDecl {s : SlotId} {n : Expr _} {dims : List (Expr .size)} {body : List Inst} {term : Term}
    (h : CodeIn fn (.dynAlloc s n dims :: body) term) : (pruneFunc fn).dynDecl s = fn.dynDecl s := by
  obtain ⟨l, b, hr, hb, hi⟩ := h.head
  exact pruneFunc_dynDecl_named hb hr hi (.inr (by simp [Inst.dynSlots]))

/-- The target of an edge of the code is the input's. -/
theorem CodeIn.block {term : Term} (h : CodeIn fn [] term) {e : Edge} (he : e ∈ term.edges) :
    (pruneFunc fn).block e.target = fn.block e.target :=
  pruneFunc_block_reach (h.target he)

end

theorem frames_recordEv : ∀ (stk : List Frame) (ev : C.Event), (∀ fr ∈ stk, FrameIn fr) →
    ∀ fr ∈ recordEv stk ev, FrameIn fr
  | [], _, _ => by simp [recordEv]
  | .internal .. :: stk, ev, h => by
    intro fr hfr
    simp only [recordEv, List.mem_cons] at hfr
    rcases hfr with rfl | hfr
    · exact h _ List.mem_cons_self
    · exact frames_recordEv stk ev (fun fr h' => h fr (List.mem_cons_of_mem _ h')) fr hfr
  | .pending .. :: stk, ev, h => by
    intro fr hfr
    simp only [recordEv, List.mem_cons] at hfr
    rcases hfr with rfl | hfr
    · have h0 := h _ List.mem_cons_self
      exact h0
    · exact h fr (List.mem_cons_of_mem _ hfr)

@[simp] theorem setDst_fn (a : Act) (dst : Option ATemp) (v : C.Val) : (a.setDst dst v).fn = a.fn := by
  cases dst <;> rfl

theorem edge_ite_mem {w : Bits} {s : Bool} {c : Expr (.int w s)} (b : Bool) (t f : Edge) : (if b then t else f) ∈ (Term.branch c t f).edges := by
  cases b <;> simp [Term.edges]

/-- **The input's steps keep the invariant.** -/
theorem step_inv {gs : List Cfg.Unit} {E : C.EnvSpec} {log : List C.Event} {s : State} {l : Option C.Event}
    {s' : State} (hi : Inv s) (h : Step instrSem gs E log s l s') : Inv s' := by
  cases h with
  | op => exact ⟨hi.1.tail, hi.2⟩
  | vol | atomVol => exact ⟨hi.1.tail, frames_recordEv _ _ hi.2⟩
  | call hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ _ _ he =>
      refine ⟨CodeIn.entry he, ?_⟩
      intro fr hfr
      rcases List.mem_cons.mp hfr with rfl | hfr
      · exact hi.1.tail
      · exact hi.2 fr hfr
    | external =>
      intro fr hfr
      rcases List.mem_cons.mp hfr with rfl | hfr
      · exact hi.1.tail
      · exact hi.2 fr hfr
    | placeRefused => trivial
  | callMem hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ _ _ _ _ he =>
      refine ⟨CodeIn.entry he, ?_⟩
      intro fr hfr
      rcases List.mem_cons.mp hfr with rfl | hfr
      · exact hi.1.tail
      · exact hi.2 fr hfr
    | external =>
      intro fr hfr
      rcases List.mem_cons.mp hfr with rfl | hfr
      · exact hi.1.tail
      · exact hi.2 fr hfr
    | placeRefused | placeMemRefused => trivial
  | endFull => exact ⟨hi.1.tail, hi.2⟩
  | alloc => exact ⟨hi.1.tail, hi.2⟩
  | free => exact ⟨hi.1.tail, hi.2⟩
  | dynAlloc => exact ⟨hi.1.tail, hi.2⟩
  | alloca => exact ⟨hi.1.tail, hi.2⟩
  | jump ht =>
    obtain ⟨hb, vs, -, -, rfl⟩ := ht
    exact ⟨hi.1.take (by simp [Term.edges]) hb, hi.2⟩
  | branch _ _ ht =>
    obtain ⟨hb, vs, -, -, rfl⟩ := ht
    exact ⟨hi.1.take (edge_ite_mem _ _ _) hb, hi.2⟩
  | retInternal =>
    have := hi.2 _ List.mem_cons_self
    exact ⟨by simpa [FrameIn] using this, fun fr h => hi.2 fr (List.mem_cons_of_mem _ h)⟩
  | retOut => exact frames_recordEv _ _ hi.2
  | extRet =>
    have := hi _ List.mem_cons_self
    exact ⟨by simpa [FrameIn] using this, fun fr h => hi fr (List.mem_cons_of_mem _ h)⟩
  | callIn _ _ _ _ _ he => exact ⟨CodeIn.entry he, frames_recordEv _ _ hi⟩
  | envIdle => exact hi
  | envStep =>
    intro fr hfr
    rcases List.mem_cons.mp hfr with rfl | hfr
    · have h0 := hi _ List.mem_cons_self
      exact h0
    · exact hi fr (List.mem_cons_of_mem _ hfr)
  | _ => trivial

/-! ## The units -/

section
variable {gs : List Cfg.Unit}

theorem ctx_pr (a : Act) : (prAct a).ctx (gs.map prune) = a.ctx gs := by
  have : resolve (gs.map prune) = resolve gs := by funext u r; simp only [resolve, syms_prune]
  simp only [Act.ctx, prAct, this]

theorem retVal_pr (a : Act) (r : Option AExpr) :
    Cfg.retVal instrSem (gs.map prune) (prAct a) r = Cfg.retVal instrSem gs a r := by
  cases r with
  | none => rfl
  | some x => simp only [Cfg.retVal, ctx_pr]; rfl

theorem callInTarget_pr {m : C.Mem} {fa u : Nat} {fn' : Func} :
    CallInTarget (gs.map prune) m fa u fn' ↔ ∃ fn, CallInTarget gs m fa u fn ∧ fn' = pruneFunc fn := by
  simp only [CallInTarget, funcIn_prune]
  constructor
  · rintro ⟨b, blk, f, h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨fn, hf, rfl⟩ := Option.map_eq_some_iff.mp h6
    exact ⟨fn, ⟨b, blk, f, h1, h2, h3, h4, h5, hf, by simpa using h7⟩, rfl⟩
  · rintro ⟨fn, ⟨b, blk, f, h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
    exact ⟨b, blk, f, h1, h2, h3, h4, h5, by rw [h6]; rfl, by simpa using h7⟩

theorem callInShape_pr {m : C.Mem} {fa : Nat} {args : List C.AbiVal} :
    CallInShape (gs.map prune) m fa args ↔ CallInShape gs m fa args := by
  simp only [CallInShape, callInTarget_pr]
  constructor
  · rintro (h | ⟨u, _, ⟨fn, ht, rfl⟩, hs⟩)
    · exact .inl fun ⟨u, fn, ht⟩ => h ⟨u, _, fn, ht, rfl⟩
    · exact .inr ⟨u, fn, ht, by simpa using hs⟩
  · rintro (h | ⟨u, fn, ht, hs⟩)
    · exact .inl fun ⟨u, _, fn, ht, _⟩ => h ⟨u, fn, ht⟩
    · exact .inr ⟨u, _, ⟨fn, ht, rfl⟩, by simpa using hs⟩

end

theorem allocSlots_congr {f g : Func} {u σ m ss σ' m' bs} (hs : g.slotDecl = f.slotDecl)
    (ht : g.tables = f.tables) (h : AllocSlots g u σ m ss σ' m' bs) : AllocSlots f u σ m ss σ' m' bs := by
  induction h with
  | nil => exact .nil
  | cons h₁ h₂ _ ih =>
    rw [ht] at h₂ ih ⊢
    exact .cons (hs ▸ h₁) h₂ ih

theorem bindParams_congr {f g : Func} {u σ m ps vs σ' m' bs} (hs : g.slotDecl = f.slotDecl)
    (ht : g.tables = f.tables) (h : BindParams g u σ m ps vs σ' m' bs) : BindParams f u σ m ps vs σ' m' bs := by
  induction h with
  | nil => exact .nil
  | cons h₁ h₂ h₃ _ ih =>
    rw [ht] at h₂ h₃ ih ⊢
    exact .cons (hs ▸ h₁) h₂ h₃ ih

theorem allocSlots_pr {f : Func} {u σ m ss σ' m' bs} :
    AllocSlots (pruneFunc f) u σ m ss σ' m' bs ↔ AllocSlots f u σ m ss σ' m' bs :=
  ⟨allocSlots_congr (pruneFunc_slotDecl f) (pruneFunc_tables f),
    allocSlots_congr (pruneFunc_slotDecl f).symm (pruneFunc_tables f).symm⟩

theorem bindParams_pr {f : Func} {u σ m ps vs σ' m' bs} :
    BindParams (pruneFunc f) u σ m ps vs σ' m' bs ↔ BindParams f u σ m ps vs σ' m' bs :=
  ⟨bindParams_congr (pruneFunc_slotDecl f) (pruneFunc_tables f),
    bindParams_congr (pruneFunc_slotDecl f).symm (pruneFunc_tables f).symm⟩

/-! ## The stacks -/

theorem prFrame_recordEv : ∀ (stk : List Frame) (ev : C.Event),
    Cfg.recordEv (stk.map prFrame) ev = (Cfg.recordEv stk ev).map prFrame
  | [], _ => rfl
  | .internal .. :: stk, ev => by simp only [List.map_cons, prFrame, Cfg.recordEv, prFrame_recordEv stk ev]
  | .pending .. :: stk, ev => rfl

theorem pr_contractOK {E : C.EnvSpec} {log : List C.Event} {V : C.Mem} (stk : List Frame) (ev : C.Event) :
    ContractOK E log V (stk.map prFrame) ev ↔ ContractOK E log V stk ev := by
  cases stk <;> exact Iff.rfl

theorem pr_retShape (stk : List Frame) (r : Option C.AbiVal) :
    RetShape (stk.map prFrame) r ↔ RetShape stk r := by
  rcases stk with _ | ⟨_ | _, _⟩ <;> rcases r with _ | ⟨_, _⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ <;> exact Iff.rfl

theorem pr_notInternal (stk : List Frame) :
    (∀ dst body term a stk'', stk.map prFrame ≠ .internal dst body term a :: stk'') ↔
      (∀ dst body term a stk'', stk ≠ .internal dst body term a :: stk'') := by
  rcases stk with _ | ⟨_ | _, _⟩
  · simp
  · exact ⟨fun h => (h _ _ _ _ _ rfl).elim, fun h => (h _ _ _ _ _ rfl).elim⟩
  · simp [prFrame]

theorem pr_notPending (stk : List Frame) :
    (∀ f args hist rt dst body term a stk'', stk.map prFrame ≠ .pending f args hist rt dst body term a :: stk'') ↔
      (∀ f args hist rt dst body term a stk'', stk ≠ .pending f args hist rt dst body term a :: stk'') := by
  rcases stk with _ | ⟨_ | _, _⟩
  · simp
  · simp [prFrame]
  · exact ⟨fun h => (h _ _ _ _ _ _ _ _ _ rfl).elim, fun h => (h _ _ _ _ _ _ _ _ _ rfl).elim⟩

theorem prFrame_eq_internal {fr : Frame} {dst body term a} (h : prFrame fr = .internal dst body term a) :
    ∃ a₀, fr = .internal dst body term a₀ ∧ a = prAct a₀ := by
  cases fr with
  | internal dst' body' term' a' =>
    simp only [prFrame, Frame.internal.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl⟩
  | pending => simp [prFrame] at h

theorem prFrame_eq_pending {fr : Frame} {f args hist rt dst body term a}
    (h : prFrame fr = .pending f args hist rt dst body term a) :
    ∃ a₀, fr = .pending f args hist rt dst body term a₀ ∧ a = prAct a₀ := by
  cases fr with
  | pending f' args' hist' rt' dst' body' term' a' =>
    simp only [prFrame, Frame.pending.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl⟩
  | internal => simp [prFrame] at h

theorem prAct_setDst (a : Act) (dst : Option ATemp) (v : C.Val) :
    prAct (a.setDst dst v) = (prAct a).setDst dst v := by
  cases dst <;> rfl

theorem pr_pendingRet (stk : List Frame) (P : Option AbiTy → Prop) :
    (∃ f args hist rt dst body term a stk', stk.map prFrame = .pending f args hist rt dst body term a :: stk' ∧ P rt) ↔
      (∃ f args hist rt dst body term a stk', stk = .pending f args hist rt dst body term a :: stk' ∧ P rt) := by
  rcases stk with _ | ⟨_ | ⟨f, args, hist, rt, dst, body, term, a⟩, stk⟩
  · simp
  · simp [prFrame]
  · constructor
    · rintro ⟨_, _, _, _, _, _, _, _, _, h, hp⟩
      simp only [List.map_cons, prFrame, List.cons.injEq, Frame.pending.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl, rfl, -⟩, -⟩ := h
      exact ⟨_, _, _, _, _, _, _, _, _, rfl, hp⟩
    · rintro ⟨_, _, _, _, _, _, _, _, _, h, hp⟩
      simp only [List.cons.injEq, Frame.pending.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl, rfl, -⟩, -⟩ := h
      exact ⟨_, _, _, _, _, _, _, _, _, rfl, hp⟩

/-! ## The steps -/

section
variable {gs : List Cfg.Unit}

theorem take_fwd {a : Act} {e : Edge} {blk : Block} {a' : Act} (h : Take instrSem gs a e blk a')
    (hb : (pruneFunc a.fn).block e.target = a.fn.block e.target) :
    Take instrSem (gs.map prune) (prAct a) e blk (prAct a') := by
  obtain ⟨hb', vs, hv, hl, rfl⟩ := h
  exact ⟨by rw [prAct_fn, hb, hb'], vs, by rw [ctx_pr]; exact hv, hl, rfl⟩

theorem take_back {a : Act} {e : Edge} {blk : Block} {a'' : Act}
    (h : Take instrSem (gs.map prune) (prAct a) e blk a'') :
    ∃ a', Take instrSem gs a e blk a' ∧ a'' = prAct a' := by
  obtain ⟨hb, vs, hv, hl, rfl⟩ := h
  rw [ctx_pr] at hv
  exact ⟨a.enter blk vs, ⟨pruneFunc_block_some hb, vs, hv, hl, rfl⟩, rfl⟩

theorem callStep_fwd {log : List C.Event} {a : Act} {dst f sig args body term stk m l s}
    (h : CallStep instrSem gs log a dst f sig args body term stk m l s) :
    CallStep instrSem (gs.map prune) log (prAct a) dst f sig args body term (stk.map prFrame) m l (prState s) := by
  cases h with
  | @internal p vs b blk u sym fn σ m' bs eb va bva m'' hp hv hn hb ha hkd hf hs hi hbp hva he =>
    have h := CallStep.internal (u := u) (fn := pruneFunc fn) (eb := eb) (dst := dst) (body := body) (term := term)
      (stk := stk.map prFrame) (log := log)
      (by rw [ctx_pr]; exact hp) (by rw [ctx_pr]; exact hv) hn hb ha hkd
      (by rw [funcIn_prune, hf]; rfl) (by rw [pruneFunc_sig, pruneFunc_va]; exact hs) hi
      (by rw [pruneFunc_params, pruneFunc_va, pruneFunc_slotArgs]; exact bindParams_pr.mpr hbp)
      (by rw [pruneFunc_params, pruneFunc_va, pruneFunc_slotArgs]; exact hva) (by rw [pruneFunc_entry, pruneFunc_block_entry, he])
    have he' : prState (.run eb.body eb.term { Act.start u fn σ bva vs with va } (.internal dst body term a :: stk) m'') =
        .run eb.body eb.term { Act.start u (pruneFunc fn) σ bva vs with va }
          (.internal dst body term (prAct a) :: stk.map prFrame) m'' := by
      simp [prState, prFrame, prAct, Act.start]
    rw [he']; exact h
  | external hp hv hn hb ha hkd hsig habi hl hx hrs =>
    exact CallStep.external (by rw [ctx_pr]; exact hp) (by rw [ctx_pr]; exact hv) hn hb ha hkd
      (by rw [decls_prune]; exact hsig) habi hl hx hrs
  | placeRefused hp hv hn hb ha hkd hsig hsa habi hl hx hno =>
    exact CallStep.placeRefused (by rw [ctx_pr]; exact hp) (by rw [ctx_pr]; exact hv) hn hb ha hkd
      (by rw [decls_prune]; exact hsig) hsa habi hl hx hno

theorem callStep_back {log : List C.Event} {a : Act} {dst f sig args body term stk m l s'}
    (h : CallStep instrSem (gs.map prune) log (prAct a) dst f sig args body term (stk.map prFrame) m l s') :
    ∃ s, CallStep instrSem gs log a dst f sig args body term stk m l s ∧ s' = prState s := by
  cases h with
  | internal hp hv hn hb ha hkd hf hs hi hbp hva he =>
    rw [ctx_pr] at hp hv
    rw [funcIn_prune] at hf
    obtain ⟨fn, hf', rfl⟩ := Option.map_eq_some_iff.mp hf
    rw [pruneFunc_entry, pruneFunc_block_entry] at he
    rw [pruneFunc_params, pruneFunc_va, pruneFunc_slotArgs] at hbp hva
    rw [pruneFunc_sig, pruneFunc_va] at hs
    exact ⟨_, .internal hp hv hn hb ha hkd hf' hs hi (bindParams_pr.mp hbp) hva he,
      by simp [prState, prFrame, prAct, Act.start]⟩
  | external hp hv hn hb ha hkd hsig habi hl hx hrs =>
    rw [ctx_pr] at hp hv
    rw [decls_prune] at hsig
    exact ⟨_, .external hp hv hn hb ha hkd hsig habi hl hx hrs, rfl⟩
  | placeRefused hp hv hn hb ha hkd hsig hsa habi hl hx hno =>
    rw [ctx_pr] at hp hv
    rw [decls_prune] at hsig
    exact ⟨.refused, .placeRefused hp hv hn hb ha hkd hsig hsa habi hl hx hno, rfl⟩

theorem callStep_iff {log : List C.Event} {a : Act} {dst f sig args body term stk m} :
    (∃ l s', CallStep instrSem (gs.map prune) log (prAct a) dst f sig args body term (stk.map prFrame) m l s') ↔
    ∃ l s, CallStep instrSem gs log a dst f sig args body term stk m l s := by
  constructor
  · rintro ⟨l, s', h⟩
    obtain ⟨s, h, -⟩ := callStep_back h
    exact ⟨l, s, h⟩
  · rintro ⟨l, s, h⟩
    exact ⟨l, _, callStep_fwd h⟩

theorem callMemStep_fwd {log : List C.Event} {a : Act} {dst f sig n al args body term stk m l s}
    (h : CallMemStep instrSem gs log a dst f sig n al args body term stk m l s) :
    CallMemStep instrSem (gs.map prune) log (prAct a) dst f sig n al args body term (stk.map prFrame) m l (prState s) := by
  cases h with
  | @internal p vs b blk u sym fn m₀ bt σ m' bs eb hp hv hn hb ha hkd hf hva hs hi hal hc hbp he =>
    have h := CallMemStep.internal (u := u) (fn := pruneFunc fn) (eb := eb) (dst := dst) (body := body) (term := term)
      (stk := stk.map prFrame) (log := log) (n := n) (al := al) (f := f) (sig := sig) (args := args) (a := prAct a) (m := m)
      (by rw [ctx_pr]; exact hp) (by rw [ctx_pr]; exact hv) hn hb ha hkd
      (by rw [funcIn_prune, hf]; rfl) (by rw [pruneFunc_va]; exact hva) (by rw [pruneFunc_sig]; exact hs) hi hal hc
      (by rw [pruneFunc_params, pruneFunc_slotArgs]; exact bindParams_pr.mpr hbp)
      (by rw [pruneFunc_entry, pruneFunc_block_entry, he])
    have he' : prState (.run eb.body eb.term (Act.start u fn σ bs (.ptr (.blk bt 0 .whole) :: vs))
        (.internal none body term (a.withRes dst bt) :: stk) m') =
        .run eb.body eb.term (Act.start u (pruneFunc fn) σ bs (.ptr (.blk bt 0 .whole) :: vs))
          (.internal none body term ((prAct a).withRes dst bt) :: stk.map prFrame) m' := by
      simp [prState, prFrame, prAct, Act.start, Act.withRes]
    rw [he']; exact h
  | external hp hv hn hb ha hkd hsig habi hl hx hrs hal hrv hbt =>
    exact CallMemStep.external (by rw [ctx_pr]; exact hp) (by rw [ctx_pr]; exact hv) hn hb ha hkd
      (by rw [decls_prune]; exact hsig) habi hl hx hrs hal hrv hbt
  | placeRefused hp hv hn hb ha hkd hsig hsa habi hl hx hno =>
    exact CallMemStep.placeRefused (by rw [ctx_pr]; exact hp) (by rw [ctx_pr]; exact hv) hn hb ha hkd
      (by rw [decls_prune]; exact hsig) hsa habi hl hx hno
  | placeMemRefused hp hv hn hb ha hkd hsig habi hl hx hrs hal hno =>
    exact CallMemStep.placeMemRefused (by rw [ctx_pr]; exact hp) (by rw [ctx_pr]; exact hv) hn hb ha hkd
      (by rw [decls_prune]; exact hsig) habi hl hx hrs hal hno

theorem callMemStep_back {log : List C.Event} {a : Act} {dst f sig n al args body term stk m l s'}
    (h : CallMemStep instrSem (gs.map prune) log (prAct a) dst f sig n al args body term (stk.map prFrame) m l s') :
    ∃ s, CallMemStep instrSem gs log a dst f sig n al args body term stk m l s ∧ s' = prState s := by
  cases h with
  | internal hp hv hn hb ha hkd hf hva hs hi hal hc hbp he =>
    rw [ctx_pr] at hp hv
    rw [funcIn_prune] at hf
    obtain ⟨fn, hf', rfl⟩ := Option.map_eq_some_iff.mp hf
    rw [pruneFunc_entry, pruneFunc_block_entry] at he
    rw [pruneFunc_params, pruneFunc_slotArgs] at hbp
    rw [pruneFunc_sig] at hs
    rw [pruneFunc_va] at hva
    exact ⟨_, .internal hp hv hn hb ha hkd hf' hva hs hi hal hc (bindParams_pr.mp hbp) he,
      by simp [prState, prFrame, prAct, Act.start, Act.withRes]⟩
  | external hp hv hn hb ha hkd hsig habi hl hx hrs hal hrv hbt =>
    rw [ctx_pr] at hp hv
    rw [decls_prune] at hsig
    exact ⟨_, .external hp hv hn hb ha hkd hsig habi hl hx hrs hal hrv hbt, rfl⟩
  | placeRefused hp hv hn hb ha hkd hsig hsa habi hl hx hno =>
    rw [ctx_pr] at hp hv
    rw [decls_prune] at hsig
    exact ⟨.refused, .placeRefused hp hv hn hb ha hkd hsig hsa habi hl hx hno, rfl⟩
  | placeMemRefused hp hv hn hb ha hkd hsig habi hl hx hrs hal hno =>
    rw [ctx_pr] at hp hv
    rw [decls_prune] at hsig
    exact ⟨.refused, .placeMemRefused hp hv hn hb ha hkd hsig habi hl hx hrs hal hno, rfl⟩

theorem callMemStep_iff {log : List C.Event} {a : Act} {dst f sig n al args body term stk m} :
    (∃ l s', CallMemStep instrSem (gs.map prune) log (prAct a) dst f sig n al args body term (stk.map prFrame) m l s') ↔
    ∃ l s, CallMemStep instrSem gs log a dst f sig n al args body term stk m l s := by
  constructor
  · rintro ⟨l, s', h⟩
    obtain ⟨s, h, -⟩ := callMemStep_back h
    exact ⟨l, s, h⟩
  · rintro ⟨l, s, h⟩
    exact ⟨l, _, callMemStep_fwd h⟩

theorem envViolation_pr {E : C.EnvSpec} {log : List C.Event} {stk : List Frame} {m : C.Mem} {ev : C.Event} :
    EnvViolation (gs.map prune) E log (stk.map prFrame) m ev ↔ EnvViolation gs E log stk m ev := by
  cases ev with
  | extRet r ops => simp only [EnvViolation, pr_retShape, pr_notPending, pr_contractOK, pr_pendingRet]
  | callIn f args ops lo w =>
    have hA : ∀ m₁, (¬ ∃ u fn', CallInTarget (gs.map prune) m₁ f u fn') ↔ ¬ ∃ u fn, CallInTarget gs m₁ f u fn := by
      intro m₁
      simp only [callInTarget_pr]
      exact ⟨fun h ⟨u, fn, ht⟩ => h ⟨u, _, fn, ht, rfl⟩, fun h ⟨u, _, fn, ht, _⟩ => h ⟨u, fn, ht⟩⟩
    have hB : ∀ m₁, (∃ u fn', CallInTarget (gs.map prune) m₁ f u fn' ∧ ¬ ∃ m₂ vs, OfAbiList m₁ fn'.abiParams args m₂ vs) ↔
        ∃ u fn, CallInTarget gs m₁ f u fn ∧ ¬ ∃ m₂ vs, OfAbiList m₁ fn.abiParams args m₂ vs := by
      intro m₁
      simp only [callInTarget_pr]
      constructor
      · rintro ⟨u, _, ⟨fn, ht, rfl⟩, hn⟩
        exact ⟨u, fn, ht, by simpa using hn⟩
      · rintro ⟨u, fn, ht, hn⟩
        exact ⟨u, _, ⟨fn, ht, rfl⟩, by simpa using hn⟩
    simp only [EnvViolation, callInShape_pr, pr_contractOK, hA, hB]
  | exit s ops => simp only [EnvViolation, pr_contractOK]
  | abort ops => simp only [EnvViolation, pr_contractOK]
  | envStep ops => simp only [EnvViolation, pr_notPending, pr_contractOK]
  | _ => exact Iff.rfl

/-- **Every step of the input from a state of the invariant is a step of
the output**, between the pruned states. -/
theorem step_fwd {E : C.EnvSpec} {log : List C.Event} {s : State} {l : Option C.Event} {s' : State}
    (hi : Inv s) (h : Step instrSem gs E log s l s') : Step instrSem (gs.map prune) E log (prState s) l (prState s') := by
  cases h with
  | op hc hv he => exact .op hc hv (by rw [ctx_pr]; exact he)
  | opUB hc hv hn ha => exact .opUB hc hv (by rw [ctx_pr]; exact hn) (by rw [ctx_pr]; exact ha)
  | vaArgPlacedUB hva hrm hn => exact .vaArgPlacedUB hva hrm (by rw [ctx_pr]; exact hn)
  | vol hv he hx =>
    show Step _ _ _ _ _ _ (.run _ _ _ (List.map _ _) _)
    rw [← prFrame_recordEv]
    exact .vol hv he (by rw [ctx_pr]; exact hx)
  | atomVol hv he hx =>
    show Step _ _ _ _ _ _ (.run _ _ _ (List.map _ _) _)
    rw [← prFrame_recordEv]
    exact .atomVol hv he (by rw [ctx_pr]; exact hx)
  | volUB hv hn => exact .volUB hv (by rw [ctx_pr]; exact hn)
  | call hc => exact .call (callStep_fwd hc)
  | callUB hn => exact .callUB fun ⟨l, s, hc⟩ => hn (callStep_iff.mp ⟨l, s, hc⟩)
  | callMem hc => exact .callMem (callMemStep_fwd hc)
  | callMemUB hn => exact .callMemUB fun ⟨l, s, hc⟩ => hn (callMemStep_iff.mp ⟨l, s, hc⟩)
  | endFull => exact .endFull
  | alloc hA => exact .alloc (allocSlots_pr.mpr hA)
  | allocUB hs hn =>
    exact .allocUB (by rw [prAct_fn, pruneFunc_slotDecl]; exact hs) fun ⟨σ, m', bs, hA⟩ => hn ⟨σ, m', bs, allocSlots_pr.mp hA⟩
  | free => exact .free
  | @dynAlloc s n dims body term a stk m sz d ds t h1 h2 h3 h4 h5 =>
    have hT : (prAct a).fn.tables = a.fn.tables := pruneFunc_tables a.fn
    have := Step.dynAlloc (R := instrSem) (gs := gs.map prune) (E := E) (log := log) (a := prAct a)
      (stk := stk.map prFrame) (body := body) (term := term) (m := m)
      (by rw [ctx_pr]; exact h1) (by rw [prAct_fn, hi.1.dynDecl]; exact h2) (by rw [ctx_pr]; exact h3)
      (by rw [hT]; exact h4) (by rw [hT]; exact h5)
    rw [hT] at this
    exact this
  | dynAllocUB h1 h2 =>
    refine .dynAllocUB (by rw [prAct_fn, hi.1.dynDecl]; exact h1) ?_
    rw [ctx_pr, show (prAct _).fn.tables = _ from pruneFunc_tables _]
    exact h2
  | alloca h1 h2 => exact .alloca (by rw [ctx_pr]; exact h1) h2
  | allocaUB h1 => exact .allocaUB (by rw [ctx_pr]; exact h1)
  | jump ht => exact .jump (take_fwd ht (hi.1.block (by simp [Term.edges])))
  | @branch w s c t f a stk m v b blk a' hv ht hT =>
    exact .branch (by rw [ctx_pr]; exact hv) ht (take_fwd hT (hi.1.block (edge_ite_mem _ _ _)))
  | branchUB hn => exact .branchUB fun v hv => hn v (by rw [ctx_pr] at hv; exact hv)
  | edgeUB he => exact .edgeUB (by rw [ctx_pr]; exact he)
  | branchEdgeUB hv ht he => exact .branchEdgeUB (by rw [ctx_pr]; exact hv) ht (by rw [ctx_pr]; exact he)
  | @retInternal r first a dst body term a' stk m v hv hi' =>
    cases dst <;> exact .retInternal (by rw [retVal_pr]; exact hv) hi'
  | retIndetUB hv hi' => exact .retIndetUB (by rw [retVal_pr]; exact hv) hi'
  | retOut hn hv ha hx hrs hs =>
    show Step _ _ _ _ _ _ (.wait (List.map _ _) _)
    rw [← prFrame_recordEv]
    exact .retOut ((pr_notInternal _).mpr hn) (by rw [retVal_pr]; exact hv)
      (by rw [prAct_fn, pruneFunc_sig, pruneFunc_resBytes]; exact ha) hx hrs hs
  | retOutRefused hn hv ha hx hno =>
    exact .retOutRefused ((pr_notInternal _).mpr hn) (by rw [retVal_pr]; exact hv)
      (by rw [prAct_fn, pruneFunc_sig, pruneFunc_resBytes]; exact ha) hx (by rw [prAct_fn, pruneFunc_sig, pruneFunc_resBytes]; exact hno)
  | retOutUB hn hv ha =>
    exact .retOutUB ((pr_notInternal _).mpr hn) (by rw [retVal_pr]; exact hv)
      (by rw [prAct_fn, pruneFunc_sig, pruneFunc_resBytes]; exact ha)
  | retUB hv => exact .retUB (by rw [retVal_pr]; exact hv)
  | trap => exact .trap
  | @extRet f args hist rt dst body term a stk m r ops m₁ m₂ v hops habi hbr =>
    cases dst <;> exact .extRet hops habi hbr
  | @callIn stk m f args ops lo w u fn m₁ m₂ vs σ m₃ bs eb hc ht hops hof hbp he hmt =>
    show Step _ _ _ _ _ _ (.run _ _ _ (List.map _ _) _)
    rw [← prFrame_recordEv, prAct_start]
    exact .callIn (u := u) (fn := pruneFunc fn) (eb := eb) ((pr_contractOK _ _).mpr hc)
      (callInTarget_pr.mpr ⟨fn, ht, rfl⟩) hops (by rw [pruneFunc_abiParams]; exact hof)
      (by rw [pruneFunc_params, pruneFunc_slotArgs]; exact bindParams_pr.mpr hbp) (by rw [pruneFunc_entry, pruneFunc_block_entry, he]) hmt
  | @callInUB stk m f args ops lo w u fn m₁ m₂ vs hc ht hops hof hn hmt =>
    exact .callInUB (u := u) (fn := pruneFunc fn) ((pr_contractOK _ _).mpr hc)
      (callInTarget_pr.mpr ⟨fn, ht, rfl⟩) hops (by rw [pruneFunc_abiParams]; exact hof)
      (fun ⟨σ, m₃, bs, hbp⟩ => hn ⟨σ, m₃, bs, bindParams_pr.mp (pruneFunc_slotArgs fn vs ▸ pruneFunc_params fn ▸ hbp)⟩) hmt
  | exit hc hops => exact .exit ((pr_contractOK _ _).mpr hc) hops
  | abort hc hops => exact .abort ((pr_contractOK _ _).mpr hc) hops
  | envIdle => exact .envIdle
  | envStep hops => exact .envStep hops
  | envBad hv => exact .envBad (envViolation_pr.mpr hv)

/-- **Every step of the output is a step of the input**, between the
pruned states. -/
theorem step_back {E : C.EnvSpec} {log : List C.Event} {s : State} {l : Option C.Event} {t : State}
    (h : Step instrSem (gs.map prune) E log (prState s) l t) : ∃ s', Step instrSem gs E log s l s' ∧ t = prState s' := by
  cases s with
  | run body term a stk m =>
    cases body with
    | nil =>
      cases term with
      | jump e =>
        simp only [prState] at h
        cases h with
        | jump ht =>
          obtain ⟨a', ht', rfl⟩ := take_back ht
          exact ⟨_, .jump ht', rfl⟩
        | edgeUB he =>
          rw [ctx_pr] at he
          exact ⟨_, .edgeUB he, rfl⟩
      | branch c tE fE =>
        simp only [prState] at h
        cases h with
        | branch hv ht hT =>
          rw [ctx_pr] at hv
          obtain ⟨a', hT', rfl⟩ := take_back hT
          exact ⟨_, .branch hv ht hT', rfl⟩
        | branchUB hn => exact ⟨_, .branchUB fun v hv => hn v (by rw [ctx_pr]; exact hv), rfl⟩
        | branchEdgeUB hv ht he =>
          rw [ctx_pr] at hv he
          exact ⟨_, .branchEdgeUB hv ht he, rfl⟩
      | ret r first =>
        simp only [prState] at h
        generalize hS : List.map prFrame stk = S at h
        cases h with
        | @retInternal _ _ _ dst body term a' stk' _ v hv hi =>
          obtain ⟨fr, stk₀, rfl, hfr, rfl⟩ := List.map_eq_cons_iff.mp hS
          obtain ⟨a₀, rfl, rfl⟩ := prFrame_eq_internal hfr
          rw [retVal_pr] at hv
          refine ⟨_, .retInternal hv hi, ?_⟩
          cases dst <;> rfl
        | retIndetUB hv hi =>
          obtain ⟨fr, stk₀, rfl, hfr, rfl⟩ := List.map_eq_cons_iff.mp hS
          obtain ⟨a₀, rfl, rfl⟩ := prFrame_eq_internal hfr
          rw [retVal_pr] at hv
          exact ⟨_, .retIndetUB hv hi, rfl⟩
        | retOut hn hv ha hx hrs hs =>
          subst hS
          rw [retVal_pr] at hv
          rw [prAct_fn, pruneFunc_sig, pruneFunc_resBytes] at ha
          refine ⟨_, .retOut ((pr_notInternal _).mp hn) hv ha hx hrs hs, ?_⟩
          simp only [prState, prFrame_recordEv]
        | retOutRefused hn hv ha hx hno =>
          subst hS
          rw [retVal_pr] at hv
          rw [prAct_fn, pruneFunc_sig, pruneFunc_resBytes] at ha hno
          exact ⟨.refused, .retOutRefused ((pr_notInternal _).mp hn) hv ha hx hno, rfl⟩
        | retOutUB hn hv ha =>
          subst hS
          rw [retVal_pr] at hv
          rw [prAct_fn, pruneFunc_sig, pruneFunc_resBytes] at ha
          exact ⟨_, .retOutUB ((pr_notInternal _).mp hn) hv ha, rfl⟩
        | retUB hv =>
          rw [retVal_pr] at hv
          exact ⟨_, .retUB hv, rfl⟩
      | trap =>
        simp only [prState] at h
        cases h with
        | trap => exact ⟨_, .trap, rfl⟩
    | cons inst body =>
      cases inst with
      | op i =>
        simp only [prState] at h
        cases h with
        | op hc hv he => rw [ctx_pr] at he; exact ⟨_, .op hc hv he, rfl⟩
        | opUB hc hv hn ha => rw [ctx_pr] at hn ha; exact ⟨_, .opUB hc hv hn ha, rfl⟩
        | vaArgPlacedUB hva hrm hn => rw [ctx_pr] at hn; exact ⟨_, .vaArgPlacedUB hva hrm hn, rfl⟩
        | vol hv he hx =>
          rw [ctx_pr] at hx
          refine ⟨_, .vol hv he hx, ?_⟩
          simp only [prState, prFrame_recordEv]; rfl
        | atomVol hv he hx =>
          rw [ctx_pr] at hx
          refine ⟨_, .atomVol hv he hx, ?_⟩
          simp only [prState, prFrame_recordEv]; rfl
        | volUB hv hn => rw [ctx_pr] at hn; exact ⟨_, .volUB hv hn, rfl⟩
        | call hc =>
          obtain ⟨s, hs, rfl⟩ := callStep_back hc
          exact ⟨_, .call hs, rfl⟩
        | callUB hn => exact ⟨_, .callUB fun hc => hn (callStep_iff.mpr hc), rfl⟩
      | alloc ss =>
        simp only [prState] at h
        cases h with
        | alloc hA => exact ⟨_, .alloc (allocSlots_pr.mp hA), rfl⟩
        | allocUB hs hn =>
          rw [prAct_fn, pruneFunc_slotDecl] at hs
          exact ⟨_, .allocUB hs fun ⟨σ, m', bs, hA⟩ => hn ⟨σ, m', bs, allocSlots_pr.mpr hA⟩, rfl⟩
      | free ss =>
        simp only [prState] at h
        cases h with
        | free => exact ⟨_, .free, rfl⟩
      | dynAlloc s n dims =>
        simp only [prState] at h
        cases h with
        | dynAlloc h1 h2 h3 h4 h5 =>
          rw [ctx_pr] at h1 h3
          rw [show (prAct a).fn.tables = a.fn.tables from pruneFunc_tables _] at h4 h5 ⊢
          exact ⟨_, .dynAlloc h1 (pruneFunc_dynDecl_some h2) h3 h4 h5, rfl⟩
        | dynAllocUB h1 h2 =>
          rw [ctx_pr, show (prAct a).fn.tables = a.fn.tables from pruneFunc_tables _] at h2
          exact ⟨_, .dynAllocUB (pruneFunc_dynDecl_some h1) h2, rfl⟩
      | alloca x n =>
        simp only [prState] at h
        cases h with
        | alloca h1 h2 => rw [ctx_pr] at h1; exact ⟨_, .alloca h1 h2, rfl⟩
        | allocaUB h1 => rw [ctx_pr] at h1; exact ⟨_, .allocaUB h1, rfl⟩
      | callMem dst f sig n al args =>
        simp only [prState] at h
        cases h with
        | callMem hc =>
          obtain ⟨s, hs, rfl⟩ := callMemStep_back hc
          exact ⟨_, .callMem hs, rfl⟩
        | callMemUB hn => exact ⟨_, .callMemUB fun hc => hn (callMemStep_iff.mpr hc), rfl⟩
      | endFull =>
        simp only [prState] at h
        cases h with
        | endFull => exact ⟨_, .endFull, rfl⟩
  | wait stk m =>
    simp only [prState] at h
    generalize hS : List.map prFrame stk = S at h
    cases h with
    | @extRet f args hist rt dst body term a stk' _ r ops m₁ m₂ v hops habi hbr =>
      obtain ⟨fr, stk₀, rfl, hfr, rfl⟩ := List.map_eq_cons_iff.mp hS
      obtain ⟨a₀, rfl, rfl⟩ := prFrame_eq_pending hfr
      refine ⟨_, .extRet hops habi hbr, ?_⟩
      cases dst <;> rfl
    | @callIn _ _ f args ops lo w u fn' m₁ m₂ vs σ m₃ bs eb' hc ht hops hof hbp he hmt =>
      subst hS
      obtain ⟨fn, ht', rfl⟩ := callInTarget_pr.mp ht
      rw [pruneFunc_entry, pruneFunc_block_entry] at he
      rw [pruneFunc_abiParams] at hof
      rw [pruneFunc_params, pruneFunc_slotArgs] at hbp
      refine ⟨_, .callIn ((pr_contractOK _ _).mp hc) ht' hops hof (bindParams_pr.mp hbp) he hmt, ?_⟩
      simp only [prState, prFrame_recordEv, prAct_start]
    | callInUB hc ht hops hof hn hmt =>
      subst hS
      obtain ⟨fn, ht', rfl⟩ := callInTarget_pr.mp ht
      rw [pruneFunc_abiParams] at hof
      exact ⟨_, .callInUB ((pr_contractOK _ _).mp hc) ht' hops hof
        (fun ⟨σ, m₃, bs, hbp⟩ => hn ⟨σ, m₃, bs, by rw [pruneFunc_params, pruneFunc_slotArgs]; exact bindParams_pr.mpr hbp⟩) hmt, rfl⟩
    | exit hc hops => subst hS; exact ⟨_, .exit ((pr_contractOK _ _).mp hc) hops, rfl⟩
    | abort hc hops => subst hS; exact ⟨_, .abort ((pr_contractOK _ _).mp hc) hops, rfl⟩
    | envIdle =>
      obtain ⟨fr, stk₀, rfl, hfr, rfl⟩ := List.map_eq_cons_iff.mp hS
      obtain ⟨a₀, rfl, rfl⟩ := prFrame_eq_pending hfr
      exact ⟨_, .envIdle, rfl⟩
    | envStep hops =>
      obtain ⟨fr, stk₀, rfl, hfr, rfl⟩ := List.map_eq_cons_iff.mp hS
      obtain ⟨a₀, rfl, rfl⟩ := prFrame_eq_pending hfr
      exact ⟨_, .envStep hops, rfl⟩
    | envBad hv =>
      subst hS
      exact ⟨_, .envBad (envViolation_pr.mp hv), rfl⟩
  | wrong => cases h
  | envWrong => cases h
  | halted => cases h
  | trapped => cases h
  | refused => cases h

end

/-! ## The simulation -/

section
variable {gs : List Cfg.Unit} {E : C.EnvSpec}

theorem pr_final (c : State × List C.Event) :
    (Cfg.lts (gs.map prune) E).final (prState c.1, c.2) ↔ (Cfg.lts gs E).final c := by
  obtain ⟨s, l⟩ := c
  cases s with
  | wait stk m => cases stk <;> simp [Cfg.lts, ltsWith, prState]
  | _ => simp [Cfg.lts, ltsWith, prState]

theorem pr_ub (c : State × List C.Event) :
    (Cfg.lts (gs.map prune) E).ub (prState c.1, c.2) ↔ (Cfg.lts gs E).ub c := by
  obtain ⟨s, l⟩ := c
  cases s <;> simp [Cfg.lts, ltsWith, prState]

theorem pr_envBad (c : State × List C.Event) :
    (Cfg.lts (gs.map prune) E).envBad (prState c.1, c.2) ↔ (Cfg.lts gs E).envBad c := by
  obtain ⟨s, l⟩ := c
  cases s <;> simp [Cfg.lts, ltsWith, prState]

theorem pr_fault (c : State × List C.Event) :
    (Cfg.lts (gs.map prune) E).fault (prState c.1, c.2) ↔ (Cfg.lts gs E).fault c := by
  obtain ⟨s, l⟩ := c
  cases s <;> simp [Cfg.lts, ltsWith, prState]

theorem pr_trap (c : State × List C.Event) :
    (Cfg.lts (gs.map prune) E).trap (prState c.1, c.2) ↔ (Cfg.lts gs E).trap c := by
  obtain ⟨s, l⟩ := c
  cases s <;> simp [Cfg.lts, ltsWith, prState]

variable (gs E)

/-- **The lockstep simulation of the pruned units against their input**:
no escape. -/
def sim : MxBSim (Cfg.lts (gs.map prune) E) (Cfg.lts gs E) where
  R _ t s := t = (prState s.1, s.2) ∧ Inv s.1
  final h hf := by obtain ⟨rfl, -⟩ := h; exact ⟨_, .refl _, (pr_final _).mp hf⟩
  ub h hu := by obtain ⟨rfl, -⟩ := h; exact ⟨_, .refl _, (pr_ub _).mp hu⟩
  envBad h he := by obtain ⟨rfl, -⟩ := h; exact ⟨_, .refl _, (pr_envBad _).mp he⟩
  trap h ht := by obtain ⟨rfl, -⟩ := h; exact ⟨_, .refl _, (pr_trap _).mp ht⟩
  progress := by
    intro _ t s h hf hu he
    obtain ⟨rfl, hi⟩ := h
    by_cases hs : ∃ l t', (Cfg.lts (gs.map prune) E).step (prState s.1, s.2) l t'
    · exact .inr (.inr (.inr hs))
    by_cases htr : (Cfg.lts (gs.map prune) E).trap (prState s.1, s.2)
    · exact .inr (.inr (.inl htr))
    by_cases hft : (Cfg.lts (gs.map prune) E).fault (prState s.1, s.2)
    · exact .inr (.inl hft)
    refine .inl ⟨s, .refl _, (fun h => hf ((pr_final _).mpr h)), (fun h => hu ((pr_ub _).mpr h)),
      (fun h => hft ((pr_fault _).mpr h)), (fun h => he ((pr_envBad _).mpr h)), (fun h => htr ((pr_trap _).mpr h)), ?_⟩
    rintro l s' ⟨hst, hl⟩
    exact hs ⟨l, (prState s'.1, s'.2), step_fwd hi hst, hl⟩
  step := by
    intro _ t s l t' h hst
    obtain ⟨rfl, hi⟩ := h
    obtain ⟨hst, hl⟩ := hst
    obtain ⟨s'', hs, he⟩ := step_back hst
    refine ⟨0, (s'', s.2 ++ l.toList), ⟨?_, step_inv hi hs⟩, .inl ?_⟩
    · obtain ⟨t₁, t₂⟩ := t'
      simp only at he hl
      rw [he, hl]
    · have := Plus.step (L := Cfg.lts gs E) (s := s) (s' := (s'', s.2 ++ l.toList)) ⟨hs, rfl⟩ (.refl _)
      simpa using this

/-- **The prune refines its input** from every start whose activations
run reachable code, with no escape: `Opt.Refines MO` for every
marking. -/
theorem refines_opt (MO : State × List C.Event → Prop) (c : State × List C.Event) (hi : Inv c.1) :
    Opt.Refines MO (Cfg.lts (gs.map prune) E) (prState c.1, c.2) (Cfg.lts gs E) c :=
  (sim gs E).refines_all (i := 0) ⟨rfl, hi⟩ MO

/-- **The prune keeps the semantics** (docs/design/VLA.md section 4.3), in
the shape of the passes' proofs (`Proof.Ssa.correct`): the pruned units
refine their input from the startup, with no premise. -/
theorem prune_refines (m₀ : C.Mem) :
    Refines (Cfg.lts (gs.map prune) E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, []) :=
  (sim gs E).refines (i := 0) (t := (.wait [] m₀, [])) (s := (.wait [] m₀, [])) ⟨rfl, by simp [Inv]⟩

end

end VerifiedCC.Proof.Prune
