/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.PromoteClaims

/-!
# Slot promotion's invariant: the tracking through a step (M3-c-2b)

docs/design/OPT.md, section 3.3 (M3). `FlowSound` (`Proof/Opt/PromoteInv.lean`)
is kept by a step of the input, when the tracking moves as the raw
rewrite (`rwFunc`, before SSA construction) does (`TrkStep`): the points
as `Ssa.adv` moves them, and the records by `TrkTemps`. At an
instruction, an activation running the rewrite (`Trk.rw`) has its
candidate temporaries (`pT`, the raw rewrite's names) set as the
rewrite's added `set` after a certified store or initialisation sets
them (`certT`), and one not running it constrains none. At an edge, a
resumption of a caller and an external call's return, the surviving
record keeps its candidate temporaries (`PromAgree`); a call or a
callback pushes a fresh record, a return out pops one, and a terminal
state has none.

* The running activation's code moves to the next point (`CodeAt`); its
  candidates' facts follow the analysis's transfer (`candOK_op` and the
  others of `Proof/Opt/PromoteFlow.lean`, with `Proof.Opt.proj_stepC`),
  an edge's by the block's state implying its target's
  (`Proof.Opt.flow_specP`), a callee's from the entry's state (a
  parameter candidate's bits set, from the prologue's facts, `EntryP`;
  every other clear); its
  claims by `claimsAt_next`, `claimsAt_edge` and `claimsAt_entry`.
* A suspended activation's candidates' instances are untouched by the
  step (`Keep`): none is the running activation's (`slot_owned`), none is
  reachable from its temporaries or context (`slot_private`), and none is
  shared with the environment.

The tracking constrains nothing the execution chooses: every step has
one, given that the records number the source's activations and `hEn`
(`trk_total`), so every execution from a state with the invariant,
`Prune.Inv` and `Bridge.LiveOwner.LO`, under `SymBelow` of the symbols'
blocks and `hEn`, is tracked (`trkStar_of_star`), and all three hold
along every tracking (`inv_star`, which consumes a `TrkStar`). `hEn`
asks of the pass's choice `En` only that every selected **input**
function `Cfg.funcIn` finds is in SSA form of its non-floating
temporaries (`SsaIntF`).

This is non-vacuity only: the records `trk_total` builds are chosen to
fit, so `inv_star` alone says nothing of the rewritten execution's real
temporaries. That they form a `TrkStar` trace (the raw rewrite's
execution, related to the final SSA output by the `ssaSel`
composition) is M3-c-2b-ii's first obligation, `Promote.trk_target`.
-/

namespace VerifiedCC.Proof.Opt.Promote

open VerifiedCC.C VerifiedCC.IR VerifiedCC.IR.Cfg
open VerifiedCC.Compile.Opt (selection Sel Cand candTab stepC claimed promT detE Claims selOk)
open VerifiedCC.Proof.Opt (proj SState Determ step1)
open VerifiedCC.Proof.Opt.Priv (MemOK ValRef CtxOK candSlots actsOf Owned SymBelow ctxOK selection_cands)
open VerifiedCC.Bridge (frameAct memOf)

/-! ### The tracking's step -/

/-- Two trackings of an activation of `f` agree on whether it runs the
rewrite and on its candidates' temporaries. -/
def PromAgree (f : Func) (t t' : Trk) : Prop :=
  t'.rw = t.rw ∧ ∀ c ∈ (selection f).cands, t'.temps (pT f c) = t.temps (pT f c)

/-- **A callee's record at its entry**: when it runs the rewrite, its
parameter candidates' facts after the prologue (`ParOK`: the prologue
has loaded each one's slot into its temporary). -/
def EntryP (m : Mem) (a : Cfg.Act) (t : Trk) : Prop :=
  t.rw = true → ∀ c ∈ (selection a.fn).cands, c.par = true → ParOK m a t.temps c

/-- **How the activations' records move** with a step of the input from
`s` with records `ts` to `s'` with `ts'`, for rewritten and unrewritten
activations alike:
* an instruction keeps the running record's flag and, when it runs the
  rewrite, sets its candidate temporaries as the raw rewrite does
  (`certT`); an unrewritten record's temporaries are unconstrained;
* a call pushes a record for the callee, running the rewrite as the pass
  chose (`En`), its parameter candidates' temporaries as the prologue
  sets them (`EntryP`), the caller's keeping its flag and candidate
  temporaries (`PromAgree`; a `callMem`'s caller gains its destination);
* an edge, a return into a caller of the units (rewritten or not) and an
  external call's return keep the surviving record's flag and candidate
  temporaries (`PromAgree`; the others may change);
* a return out drops the returning activation's record, an external
  call keeps its flag and candidate temporaries (its caller's, pending);
* a callback (waiting to running, same stack) pushes a fresh record with
  the pass's flag, as a call does; idle and the environment's other steps keep the
  records; a terminal state has none. -/
def TrkTemps (En : Nat → Func → Bool) (gs : List Cfg.Unit) : Cfg.State → List Trk → Cfg.State → List Trk → Prop
  | .run (ins :: _) _ a stk _, t :: tr, .run _ _ a' stk' m', t' :: tr' =>
    if stk'.length = stk.length then
      tr' = tr ∧ t'.rw = t.rw ∧ (t.rw = true → ∀ c ∈ (selection a.fn).cands,
        t'.temps (pT a.fn c) = certT a.fn (selection a.fn).claims c (a.ctx gs) a.temps t.temps ins)
    else (∃ t₀, tr' = t₀ :: tr ∧ PromAgree a.fn t t₀) ∧ t'.rw = En a'.unit a'.fn ∧ EntryP m' a' t'
  | .run [] (.ret ..) _ _ _, _ :: t :: tr, .run _ _ a' _ _, t' :: tr' => tr' = tr ∧ PromAgree a'.fn t t'
  | .run [] _ a _ _, t :: tr, .run _ _ _ _ _, t' :: tr' => tr' = tr ∧ PromAgree a.fn t t'
  | .run (_ :: _) _ a _ _, t :: tr, .wait _ _, t' :: tr' => tr' = tr ∧ PromAgree a.fn t t'
  | .run [] _ _ _ _, ts, .wait _ _, ts' => ts' = ts.tail
  | .wait stk _, ts, .run _ _ a' stk' m', ts' =>
    if stk'.length = stk.length then ∃ t', ts' = t' :: ts ∧ t'.rw = En a'.unit a'.fn ∧ EntryP m' a' t'
    else ∃ t tr t', ts = t :: tr ∧ ts' = t' :: tr ∧ PromAgree a'.fn t t'
  | .wait _ _, ts, .wait _ _, ts' => ts' = ts
  | _, _, _, ts' => ts' = []

/-- **The tracking's step**: the points by `Ssa.adv`, the records by
`TrkTemps`. -/
structure TrkStep (En : Nat → Func → Bool) (gs : List Cfg.Unit) (s : Cfg.State) (ts : List Trk) (s' : Cfg.State)
    (ts' : List Trk) : Prop where
  pts : ts'.map (·.pt) = Ssa.adv gs s (ts.map (·.pt)) s'
  temps : TrkTemps En gs s ts s' ts'

/-- **An unrewritten activation's real temporaries are tracked at an
instruction**, whatever they are: for a record not running the rewrite,
`TrkTemps` asks nothing of its temporaries, so the actual maps before
and after (for example `.undef` at `pT` after a certified
initialisation the activation does not copy) satisfy it. A regression
guard: demanding `certT` of every record, rewritten or not, makes this
false. -/
theorem trkTemps_unrw {En : Nat → Func → Bool} {gs : List Cfg.Unit} {ins : Inst} {body body' : List Inst}
    {term term' : Term} {a a' : Cfg.Act} {stk stk' : List Cfg.Frame} {m m' : Mem} {pt pt' : Ssa.Pt}
    {ρ ρ' : Cfg.Temps} {tr : List Trk} (hl : stk'.length = stk.length) :
    TrkTemps En gs (.run (ins :: body) term a stk m) (⟨pt, false, ρ⟩ :: tr) (.run body' term' a' stk' m')
      (⟨pt', false, ρ'⟩ :: tr) := by
  simp [TrkTemps, hl]

/-! ### Lists of activations -/

theorem F2.length {α β : Type} {P : α → β → Prop} : ∀ {l : List α} {l' : List β}, F2 P l l' → l.length = l'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.length]

theorem F2.mono {α β : Type} {P Q : α → β → Prop} (hPQ : ∀ a b, P a b → Q a b) :
    ∀ {l : List α} {l' : List β}, F2 P l l' → F2 Q l l'
  | _, _, .nil => .nil
  | _, _, .cons h hr => .cons (hPQ _ _ h) (hr.mono hPQ)

theorem F2.mono_mem {α β : Type} {P Q : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, (∀ a ∈ l, ∀ b, P a b → Q a b) → F2 P l l' → F2 Q l l'
  | _, _, _, .nil => .nil
  | _, _, hPQ, .cons h hr =>
    .cons (hPQ _ List.mem_cons_self _ h) (hr.mono_mem fun a ha => hPQ a (List.mem_cons_of_mem _ ha))

theorem f2_iff {α β : Type} {P : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, (l.length = l'.length ∧ ∀ x ∈ l.zip l', P x.1 x.2) ↔ F2 P l l'
  | [], [] => ⟨fun _ => .nil, fun _ => ⟨rfl, by simp⟩⟩
  | [], _ :: _ => ⟨fun h => by simp at h, fun h => by cases h⟩
  | _ :: _, [] => ⟨fun h => by simp at h, fun h => by cases h⟩
  | a :: l, b :: l' => by
    constructor
    · rintro ⟨hl, h⟩
      exact .cons (h (a, b) List.mem_cons_self)
        (f2_iff.mp ⟨by simpa using hl, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩)
    · intro h
      cases h with
      | cons h hr =>
        obtain ⟨hl, h'⟩ := f2_iff.mpr hr
        refine ⟨by simp [hl], fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact h' x hx

theorem flowSound_iff {En : Nat → Func → Bool} {S : Cfg.State} {ts : List Trk} :
    FlowSound En S ts ↔ F2 (ActFlow En (memOf S)) (codesOf S) ts := f2_iff

theorem frameCode_recordEv : ∀ (stk : List Cfg.Frame) (ev : Event),
    (recordEv stk ev).map codesOf.frameCode = stk.map codesOf.frameCode
  | [], _ => rfl
  | .internal .. :: stk, ev => by simp [Cfg.recordEv, frameCode_recordEv stk ev]
  | .pending .. :: _, _ => by simp [Cfg.recordEv, codesOf.frameCode]

theorem frameCode_act (stk : List Cfg.Frame) : (stk.map codesOf.frameCode).map (·.act) = stk.map frameAct := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro fr _
  cases fr <;> rfl

theorem mem_frameCode {stk : List Cfg.Frame} {x : Code} (hx : x ∈ stk.map codesOf.frameCode) :
    x.act ∈ stk.map frameAct := by
  rw [← frameCode_act]; exact List.mem_map_of_mem hx

/-! ### Keeping a suspended activation's facts -/

theorem FlowAt.keep {m m' : Mem} {a : Cfg.Act} {ρ : Cfg.Temps} {l : IR.Label} {k : Nat} (h : FlowAt m a ρ l k)
    (hk : ∀ c ∈ (selection a.fn).cands, ∀ b, a.slots c.slot = some b → Keep b m m') : FlowAt m' a ρ l k := by
  obtain ⟨blk, hb, hc⟩ := h
  exact ⟨blk, hb, fun c hc' => (hc c hc').keep rfl rfl rfl (hk c hc')⟩

theorem ActFlow.keep {En : Nat → Func → Bool} {m m' : Mem} {x : Code} {t : Trk} (h : ActFlow En m x t)
    (hk : ∀ c ∈ (selection x.act.fn).cands, ∀ b, x.act.slots c.slot = some b → Keep b m m') : ActFlow En m' x t :=
  ⟨h.1, h.2.1, fun hr => let h' := h.2.2 hr; ⟨h'.1, h'.2.1.keep hk, h'.2.2⟩⟩

/-- A record agreeing on the flag and the candidates' temporaries, at the
same point, describes the same activation. -/
theorem ActFlow.agree {En : Nat → Func → Bool} {m : Mem} {x : Code} {t t' : Trk} (h : ActFlow En m x t)
    (hpt : t'.pt = t.pt) (hag : PromAgree x.act.fn t t') : ActFlow En m x t' := by
  obtain ⟨pt, rw, ρ⟩ := t
  obtain ⟨pt', rw', ρ'⟩ := t'
  simp only at hpt
  subst hpt
  obtain ⟨hrw, hag⟩ := hag
  simp only at hrw hag
  subst hrw
  obtain ⟨hc, hr, hrest⟩ := h
  refine ⟨hc, hr, fun h => ?_⟩
  obtain ⟨hss, ⟨blk, hb, hC⟩, hcl⟩ := hrest h
  exact ⟨hss, ⟨blk, hb, fun c hc => (hC c hc).keep rfl rfl (hag c hc) fun _ _ => Keep.refl _ _⟩, hcl⟩

theorem cand_slot {f : Func} {c : Cand} (hc : c ∈ (selection f).cands) : c.slot ∈ candSlots f :=
  List.mem_map_of_mem hc

/-! ### Facts of a candidate's instance -/

section
variable {gs : List Cfg.Unit} {n₀ : Nat} {En : Nat → Func → Bool}

theorem exclL_cons_free {b : BlockId} {a : Cfg.Act} {L : List Cfg.Act} (h : ExclL b (a :: L))
    (hx : ∃ x ∈ L, ¬ FreeOf b x) : FreeOf b a := by
  rcases h with ⟨-, hF⟩ | ⟨hF, -⟩
  · obtain ⟨x, hx, hn⟩ := hx; exact absurd (hF x hx) hn
  · exact hF

theorem not_freeOf {b : BlockId} {a : Cfg.Act} {s : SlotId} (h : a.slots s = some b) : ¬ FreeOf b a :=
  fun hF => hF.1 s h

/-- **A suspended activation's candidate instance**, in a running state:
private, not the running activation's, below the next block, with its
allocation's attributes. -/
theorem susp_facts {body : List Inst} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {ts : List Trk}
    (hS : SymBelow gs n₀) (hI : Inv En n₀ (.run body term a stk m) ts) {x : Cfg.Act} (hx : x ∈ stk.map frameAct)
    {sl : SlotId} (hsl : sl ∈ candSlots x.fn) {b : BlockId} (hb : x.slots sl = some b) :
    MemOK m b ∧ (∀ y, ¬ ValRef b (a.temps y)) ∧ CtxOK (a.ctx gs) b ∧ FreeOf b a ∧ b < m.next ∧
      SlotInst m x sl b := by
  have hxa : x ∈ actsOf (.run body term a stk m) := List.mem_cons_of_mem _ hx
  have hn : n₀ ≤ b := hI.slot_private.slots x hxa sl b hb
  have hO : Owned b (.run body term a stk m) := ⟨x, hxa, sl, hb, hsl⟩
  obtain ⟨hM, hA⟩ := hI.slot_private.owned b hn hO
  have hAa := hA a List.mem_cons_self
  have hE := excl_iff.mp (hI.slot_owned b hn hO)
  exact ⟨hM, hAa.temps, ctxOK hS hn hAa, exclL_cons_free hE ⟨x, hx, not_freeOf hb⟩,
    slot_below hI.slot_private hxa hb, hI.slot_inst x hxa sl hsl b hb⟩

/-- **The running activation's candidate instance**: private, and no
other slot's. -/
theorem run_privAt {body : List Inst} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {ts : List Trk}
    (hS : SymBelow gs n₀) (hI : Inv En n₀ (.run body term a stk m) ts) {c : Cand} (hc : c ∈ (selection a.fn).cands)
    {b : BlockId} (hb : a.slots c.slot = some b) : PrivAt gs m a c b ∧ b < m.next := by
  have hxa : a ∈ actsOf (.run body term a stk m) := List.mem_cons_self
  have hn : n₀ ≤ b := hI.slot_private.slots a hxa c.slot b hb
  have hO : Owned b (.run body term a stk m) := ⟨a, hxa, c.slot, hb, cand_slot hc⟩
  obtain ⟨hM, hA⟩ := hI.slot_private.owned b hn hO
  have hAa := hA a List.mem_cons_self
  have hE := excl_iff.mp (hI.slot_owned b hn hO)
  have huniq : ∀ s, a.slots s = some b → s = c.slot := by
    rcases hE with ⟨⟨s₀, -, hs₀, hu⟩, -⟩ | ⟨hF, -⟩
    · intro s hs; rw [hu s hs, hu c.slot hb]
    · exact absurd hF (not_freeOf hb)
  exact ⟨⟨hM, hAa.temps, ctxOK hS hn hAa, huniq⟩, slot_below hI.slot_private hxa hb⟩

/-- **A suspended activation's candidate instance**, in a waiting state:
private (`MemOK`), below the next block, of the units' own (owner
`.unit`) with no loader mark, so untouched by the environment
(`EnvP`). -/
theorem wait_facts {stk : List Cfg.Frame} {m : Mem} {ts : List Trk} (hI : Inv En n₀ (.wait stk m) ts) {x : Cfg.Act}
    (hx : x ∈ stk.map frameAct) {sl : SlotId} (hsl : sl ∈ candSlots x.fn) {b : BlockId} (hb : x.slots sl = some b) :
    EnvP b m := by
  have hxa : x ∈ actsOf (.wait stk m) := hx
  have hn : n₀ ≤ b := hI.slot_private.slots x hxa sl b hb
  have hO : Owned b (.wait stk m) := ⟨x, hxa, sl, hb, hsl⟩
  obtain ⟨hM, -⟩ := hI.slot_private.owned b hn hO
  obtain ⟨d, blk, -, hblk, -, -, -, -, ho, hl⟩ := hI.slot_inst x hxa sl hsl b hb
  exact ⟨hM, slot_below hI.slot_private hxa hb, blk, hblk, ho, hl⟩

/-! ### The running activation's instruction -/

theorem take_succ_fold {α β : Type} {g : β → α → β} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) (st : β) :
    (l.take (i + 1)).foldl g st = g ((l.take i).foldl g st) x := by
  rw [List.take_add_one, h]; simp [List.foldl_append]

theorem cand_inj {f : Func} {c : Cand} (hc : c ∈ (selection f).cands) :
    Proof.Opt.Inj (candTab (selection f).cands) c.slot c :=
  have hsel := selection_cands hc
  ⟨Proof.Opt.cand_mem hsel hc, fun _ _ h' e => Proof.Opt.cand_idx_inj hsel h' (Proof.Opt.cand_mem hsel hc) e⟩

theorem cand_nf {f : Func} {c : Cand} (hc : c ∈ (selection f).cands) : c.ty.isFlt = false :=
  have hsel := selection_cands hc
  accessTy_nf (Proof.Opt.cand_specP hsel (Proof.Opt.cand_mem hsel hc)).2.2.2.2.2.2

/-- **The facts after an instruction**, from each candidate's transfer. -/
theorem flowAt_step {m m' : Mem} {a a' : Cfg.Act} {ρt ρt' : Cfg.Temps} {l : IR.Label} {blk : Cfg.Block} {i : Nat}
    {ins : Inst} (hb : a.fn.block l = some blk) (hi : blk.body[i]? = some ins) (hf : a'.fn = a.fn)
    (h : FlowAt m a ρt l i)
    (hc : ∀ c ∈ (selection a.fn).cands, ∀ p, CandOK m a ρt c p →
      CandOK m' a' ρt' c (step1 c.slot (detE (selection a.fn).claims) p ins)) :
    FlowAt m' a' ρt' l (i + 1) := by
  obtain ⟨blk', hb', hC⟩ := h
  rw [hb] at hb'; cases hb'
  unfold FlowAt
  rw [hf]
  refine ⟨blk, hb, fun c hc' => ?_⟩
  rw [take_succ_fold hi, Proof.Opt.proj_stepC (cand_inj hc')]
  exact hc c hc' _ (hC c hc')

/-- A certified store's value is determinate. -/
theorem certV_determ {a : Cfg.Act} (hs : SsaIntF a.fn) {l : IR.Label} (hr : Reachable a.fn l) {blk : Cfg.Block}
    (hb : a.fn.block l = some blk) {i : Nat} {ins : Inst} (hi : blk.body[i]? = some ins) (hC : ClaimsAt a l i)
    {c : Cand} {v : Val} (h : certV (selection a.fn).claims c (a.ctx gs) a.temps ins = some v) : Determ v := by
  have hu : ∀ y ∈ ins.uses, UseAt a.fn y l i := fun y hy => ⟨blk, hb, .inl ⟨_, hi, hy⟩⟩
  unfold certV at h
  split at h
  · next t s e al =>
    split at h
    · next hc =>
      exact Proof.Opt.eval_determ e (claims_expr hs hr hC e fun y hy =>
        hu y (by simp [Inst.uses, instrUses, hy])) hc.2.2 h
    · cases h
  · next t s e al =>
    split at h
    · next hc =>
      exact Proof.Opt.eval_determ e (claims_expr hs hr hC e fun y hy =>
        hu y (by simp [Inst.uses, instrUses, hy])) hc.2.2 h
    · cases h
  · cases h

/-- **A candidate's facts after the running activation's instruction.** -/
theorem op_cand (hS : SymBelow gs n₀) {ins : IR.Instr} {body : List Inst} {term : Term} {a : Cfg.Act}
    {stk : List Cfg.Frame} {m : Mem} {ts : List Trk} (hI : Inv En n₀ (.run (.op ins :: body) term a stk m) ts)
    (hs : SsaIntF a.fn) {l : IR.Label} (hr : Reachable a.fn l) {blk : Cfg.Block} (hb : a.fn.block l = some blk)
    {i : Nat} (hi : blk.body[i]? = some (.op ins)) (hC : ClaimsAt a l i) {ρ' : Cfg.Temps} {m' : Mem}
    (hx : InstrStep (a.ctx gs) a.temps ins m ρ' m') {c : Cand} (hc : c ∈ (selection a.fn).cands)
    {ρt ρt' : Cfg.Temps}
    (hρ : ρt' (pT a.fn c) = certT a.fn (selection a.fn).claims c (a.ctx gs) a.temps ρt (.op ins)) {p : SState}
    (h : CandOK m a ρt c p) :
    CandOK m' { a with temps := ρ' } ρt' c (step1 c.slot (detE (selection a.fn).claims) p (.op ins)) := by
  have hsel := selection_cands hc
  have hocc : Compile.Opt.instCount c.slot (.op ins) = 0 ∨ ∃ al, Compile.Opt.access c.slot ins = some (c.ty, al) := by
    rcases (Proof.Opt.occ_spec hsel (Proof.Opt.cand_mem hsel hc) (l, blk) (Func.block_mem hb)).2 _
      (List.mem_of_getElem? hi) with h0 | ⟨ins', al, he, ha, -⟩
    · exact .inl h0
    · cases he; exact .inr ⟨al, ha⟩
  exact candOK_op hx (cand_nf hc) hocc (fun b hb => (run_privAt hS hI hc hb).1)
    (fun v hv => certV_determ hs hr hb hi hC hv) hρ h

/-- **The suspended activations' facts are kept** by a step keeping
every block private to one of them. -/
theorem tail_keep_run (hS : SymBelow gs n₀) {body : List Inst} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame}
    {m : Mem} {ts : List Trk} (hI : Inv En n₀ (.run body term a stk m) ts) {tr : List Trk}
    (hR : F2 (ActFlow En m) (stk.map codesOf.frameCode) tr) {m' : Mem}
    (hk : ∀ b, MemOK m b → (∀ y, ¬ ValRef b (a.temps y)) → CtxOK (a.ctx gs) b → FreeOf b a → b < m.next →
      b ∉ a.tmps → Keep b m m')
    {stk' : List Cfg.Frame} (hstk : stk'.map codesOf.frameCode = stk.map codesOf.frameCode) :
    F2 (ActFlow En m') (stk'.map codesOf.frameCode) tr := by
  rw [hstk]
  refine hR.mono_mem fun x hx t hA => hA.keep fun c hc b hb => ?_
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := susp_facts hS hI (mem_frameCode hx) (cand_slot hc) hb
  exact hk b h1 h2 h3 h4 h5 fun hm =>
    hI.tmps_free a List.mem_cons_self b hm x.act (List.mem_cons_of_mem _ (mem_frameCode hx)) c.slot hb

theorem flowPos_none (x : Code) (hx : x.dst = none) (p : Ssa.Pt) : x.flowPos p = p.2 := by
  simp [Code.flowPos, hx]

/-- **A step of the running activation within its block keeps the
tracking**, given each candidate's transfer, the claims of the new
definitions, and that the step keeps every block private to a suspended
activation. -/
theorem flow_inst (hS : SymBelow gs n₀) {ins : Inst} {body : List Inst} {term : Term} {a a' : Cfg.Act}
    {stk stk' : List Cfg.Frame} {m m' : Mem} {ts : List Trk} (hI : Inv En n₀ (.run (ins :: body) term a stk m) ts)
    (hf : a'.fn = a.fn) (hu : a'.unit = a.unit) (hstk : stk'.map codesOf.frameCode = stk.map codesOf.frameCode)
    (hlen : stk'.length = stk.length)
    (hcand : SsaIntF a.fn → ∀ l blk i, Reachable a.fn l → a.fn.block l = some blk → blk.body[i]? = some ins →
      ClaimsAt a l i → ∀ c ∈ (selection a.fn).cands, ∀ ρt ρt' : Cfg.Temps,
      ρt' (pT a.fn c) = certT a.fn (selection a.fn).claims c (a.ctx gs) a.temps ρt ins → ∀ p, CandOK m a ρt c p →
      CandOK m' a' ρt' c (step1 c.slot (detE (selection a.fn).claims) p ins))
    (hfr : ∀ y, y ∉ ins.defs → a'.temps y = a.temps y)
    (hnew : SsaIntF a.fn → ∀ l blk i (ρt : Cfg.Temps), Reachable a.fn l → a.fn.block l = some blk →
      blk.body[i]? = some ins → ClaimsAt a l i → FlowAt m a ρt l i →
      ∀ x ∈ ins.defs, claimed (selection a.fn).claims x = true → Determ (a'.temps x))
    (hk : ∀ b, MemOK m b → (∀ y, ¬ ValRef b (a.temps y)) → CtxOK (a.ctx gs) b → FreeOf b a → b < m.next →
      b ∉ a.tmps → Keep b m m')
    {ts' : List Trk} (hT : TrkStep En gs (.run (ins :: body) term a stk m) ts (.run body term a' stk' m') ts') :
    FlowSound En (.run body term a' stk' m') ts' := by
  have hF := flowSound_iff.mp hI.flow_sound
  simp only [codesOf] at hF
  cases hF with
  | cons hA hR =>
    rename_i t tr
    obtain ⟨⟨l, i⟩, rw, ρt⟩ := t
    obtain ⟨hpts, htemps⟩ := hT
    simp only [Ssa.adv, List.map_cons, hlen, ite_true] at hpts
    cases ts' with
    | nil => cases hpts
    | cons t' tr' =>
      obtain ⟨pt', rw', ρt'⟩ := t'
      simp only [List.map_cons, List.cons.injEq] at hpts
      obtain ⟨rfl, -⟩ := hpts
      simp only [TrkTemps, hlen, ite_true] at htemps
      obtain ⟨rfl, hrw, hρ⟩ := htemps
      apply flowSound_iff.mpr
      simp only [codesOf]
      refine .cons ?_ (tail_keep_run hS hI hR hk hstk)
      obtain ⟨⟨hpath, blk, hb, hterm, hle, hbody⟩, hrwE, hrest⟩ := hA
      obtain ⟨hi, hrest'⟩ := Proof.Ssa.drop_eq_cons hbody.symm
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      refine ⟨⟨by rw [hf]; exact hpath, blk, by rw [hf]; exact hb, hterm, hlt, hrest'.symm⟩,
        by rw [hf, hu]; exact hrw.trans hrwE, fun hr => ?_⟩
      obtain ⟨hss, hfl, hcl⟩ := hrest (hrw ▸ hr)
      rw [flowPos_none _ rfl] at hfl ⊢
      exact ⟨hf ▸ hss, flowAt_step hb hi hf hfl fun c hc p hp => hcand hss l blk i hpath hb hi hcl c hc _ _ (hρ (hrw ▸ hr) c hc) p hp,
        claimsAt_next hf hb hi hcl hfr (hnew hss l blk i ρt hpath hb hi hcl hfl)⟩

/-- **An instruction keeps the tracking.** -/
theorem flow_op (hS : SymBelow gs n₀) {ins : IR.Instr} {body : List Inst} {term : Term} {a : Cfg.Act}
    {stk : List Cfg.Frame} {m : Mem} {ts : List Trk} (hI : Inv En n₀ (.run (.op ins :: body) term a stk m) ts)
    {ρ' : Cfg.Temps} {m' : Mem} (hx : InstrStep (a.ctx gs) a.temps ins m ρ' m') {ts' : List Trk}
    (hT : TrkStep En gs (.run (.op ins :: body) term a stk m) ts (.run body term { a with temps := ρ' } stk m') ts') :
    FlowSound En (.run body term { a with temps := ρ' } stk m') ts' :=
  flow_inst (a' := { a with temps := ρ' }) hS hI rfl rfl rfl rfl
    (fun hss _ _ _ hr hb hi hcl _ hc _ _ hρ _ hp => op_cand hS hI hss hr hb hi hcl hx hc hρ hp)
    (Proof.Ssa.instrStep_frame hx)
    (fun hss _ _ _ _ hr hb hi hcl hfl => claims_new_op (m := m) hss hr hb hi hx hcl hfl)
    (fun _ _ h2 h3 h4 _ _ => instr_keep hx h2 h3 fun s _ _ hbb e => h4.1 s (e ▸ hbb)) hT

theorem certT_none {f : Func} {D : Claims} {c : Cand} {X : Cfg.Ctx} {ρ ρt : Cfg.Temps} {i : Inst}
    (h : certV D c X ρ i = none) : certT f D c X ρ ρt i = ρt (pT f c) := by
  simp [certT, h]

theorem certV_vol {i : IR.Instr} (hv : isVol i = true) (D : Claims) (c : Cand) (X : Cfg.Ctx) (ρ : Cfg.Temps) :
    certV D c X ρ (.op i) = none := by
  cases i <;> simp_all [isVol, certV]

/-- The claims' justification of an instruction of a block. -/
theorem defOk_at {a : Cfg.Act} {x : ATemp} (hc : claimed (selection a.fn).claims x = true) {l : IR.Label}
    {blk : Cfg.Block} (hb : a.fn.block l = some blk) {i : Nat} {ins : Inst} (hi : blk.body[i]? = some ins) :
    Compile.Opt.defOk (candTab (selection a.fn).cands) (selection a.fn).claims
      ((blk.body.take i).foldl (stepC (candTab (selection a.fn).cands) (selection a.fn).claims)
        ((selection a.fn).st l)) ins = true :=
  (Proof.Opt.claims_spec (selection_claimed hc) (l, blk) (Func.block_mem hb)).2 _ _ _ (split_at hi)

/-- **A volatile access keeps the tracking.** -/
theorem flow_vol (hS : SymBelow gs n₀) {ins : IR.Instr} {body : List Inst} {term : Term} {a : Cfg.Act}
    {stk : List Cfg.Frame} {m : Mem} {ts : List Trk} (hI : Inv En n₀ (.run (.op ins :: body) term a stk m) ts)
    (hv : isVol ins = true) {ev : Event} {ρ' : Cfg.Temps} {m' : Mem} (hx : VolInstrStep (a.ctx gs) a.temps ins m ev ρ' m')
    {ts' : List Trk}
    (hT : TrkStep En gs (.run (.op ins :: body) term a stk m) ts
      (.run body term { a with temps := ρ' } (recordEv stk ev) m') ts') :
    FlowSound En (.run body term { a with temps := ρ' } (recordEv stk ev) m') ts' :=
  flow_inst (a' := { a with temps := ρ' }) hS hI rfl rfl (frameCode_recordEv stk ev) (Proof.Ssa.length_recordEv stk ev)
    (fun _ l blk _ _ hb hi _ c hc _ _ hρ _ hp => by
      have hsel := selection_cands hc
      have h0 : Compile.Opt.instCount c.slot (.op ins) = 0 := by
        rcases (Proof.Opt.occ_spec hsel (Proof.Opt.cand_mem hsel hc) (l, blk) (Func.block_mem hb)).2 _
          (List.mem_of_getElem? hi) with h0 | ⟨ins', al, he, ha, -⟩
        · exact h0
        · cases he; cases ins <;> simp_all [isVol, Compile.Opt.access]
      rw [certT_none (certV_vol hv _ _ _ _)] at hρ
      exact candOK_vol hx h0 (fun b hb => (run_privAt hS hI hc hb).1) hρ hp)
    (Proof.Ssa.volInstrStep_frame hx)
    (fun _ _ _ _ _ _ hb hi _ _ x hx hc => by
      have hok := defOk_at hc hb hi
      cases ins <;> simp_all [isVol, Compile.Opt.defOk, Inst.defs, instrDef])
    (fun _ _ h2 h3 h4 _ _ => vinstr_keep hx h2 h3 fun s _ _ hbb e => h4.1 s (e ▸ hbb)) hT

theorem certV_atomic {i : IR.Instr} (hv : i.isAtomic = true) (D : Claims) (c : Cand) (X : Cfg.Ctx) (ρ : Cfg.Temps) :
    certV D c X ρ (.op i) = none := by
  cases i <;> simp_all [Instr.isAtomic, certV]

/-- **An atomic access that hits a volatile bit keeps the tracking**, as
a volatile access does. -/
theorem flow_atomVol (hS : SymBelow gs n₀) {ins : IR.Instr} {body : List Inst} {term : Term} {a : Cfg.Act}
    {stk : List Cfg.Frame} {m : Mem} {ts : List Trk} (hI : Inv En n₀ (.run (.op ins :: body) term a stk m) ts)
    (hv : ins.isAtomic = true) {ev : Event} {ρ' : Cfg.Temps} {m' : Mem}
    (hx : AtomVolInstrStep (a.ctx gs) a.temps ins m ev ρ' m') {ts' : List Trk}
    (hT : TrkStep En gs (.run (.op ins :: body) term a stk m) ts
      (.run body term { a with temps := ρ' } (recordEv stk ev) m') ts') :
    FlowSound En (.run body term { a with temps := ρ' } (recordEv stk ev) m') ts' :=
  flow_inst (a' := { a with temps := ρ' }) hS hI rfl rfl (frameCode_recordEv stk ev) (Proof.Ssa.length_recordEv stk ev)
    (fun _ l blk _ _ hb hi _ c hc _ _ hρ _ hp => by
      have hsel := selection_cands hc
      have h0 : Compile.Opt.instCount c.slot (.op ins) = 0 := by
        rcases (Proof.Opt.occ_spec hsel (Proof.Opt.cand_mem hsel hc) (l, blk) (Func.block_mem hb)).2 _
          (List.mem_of_getElem? hi) with h0 | ⟨ins', al, he, ha, -⟩
        · exact h0
        · cases he; cases ins <;> simp_all [Instr.isAtomic, Compile.Opt.access]
      rw [certT_none (certV_atomic hv _ _ _ _)] at hρ
      exact candOK_atomVol hx h0 (fun b hb => (run_privAt hS hI hc hb).1) hρ hp)
    (Proof.Ssa.atomVolInstrStep_frame hx)
    (fun _ _ _ _ _ _ hb hi _ _ x hx hc => by
      have hok := defOk_at hc hb hi
      cases ins <;> simp_all [Instr.isAtomic, Compile.Opt.defOk, Inst.defs, instrDef])
    (fun _ _ h2 h3 h4 _ _ => avinstr_keep hx h2 h3 fun s _ _ hbb e => h4.1 s (e ▸ hbb)) hT

/-- **An `alloc` keeps the tracking.** -/
theorem flow_alloc (hS : SymBelow gs n₀) {ss : List SlotId} {body : List Inst} {term : Term} {a : Cfg.Act}
    {stk : List Cfg.Frame} {m : Mem} {ts : List Trk} (hI : Inv En n₀ (.run (.alloc ss :: body) term a stk m) ts)
    {σ : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId}
    (hA : Cfg.AllocSlots a.fn a.unit a.slots m ss σ m' bs) {ts' : List Trk}
    (hT : TrkStep En gs (.run (.alloc ss :: body) term a stk m) ts
      (.run body term { a with slots := σ, live := bs ++ a.live } stk m') ts') :
    FlowSound En (.run body term { a with slots := σ, live := bs ++ a.live } stk m') ts' :=
  flow_inst (a' := { a with slots := σ, live := bs ++ a.live }) hS hI rfl rfl rfl rfl
    (fun _ _ _ _ _ _ _ _ c hc _ _ hρ _ hp =>
      candOK_alloc hA (fun b hb => (run_privAt hS hI hc hb).2) (by rw [hρ]; rfl) hp)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ x hx => by simp [Inst.defs] at hx)
    (fun _ _ _ _ _ h5 _ => Keep.allocSlots hA h5) hT

/-- **A `free` keeps the tracking.** -/
theorem flow_free (hS : SymBelow gs n₀) {ss : List SlotId} {body : List Inst} {term : Term} {a : Cfg.Act}
    {stk : List Cfg.Frame} {m : Mem} {ts : List Trk} (hI : Inv En n₀ (.run (.free ss :: body) term a stk m) ts)
    {ts' : List Trk}
    (hT : TrkStep En gs (.run (.free ss :: body) term a stk m) ts
      (.run body term { a with live := eraseEach a.live (a.instances ss) } stk (m.freeAll (a.instances ss))) ts') :
    FlowSound En (.run body term { a with live := eraseEach a.live (a.instances ss) } stk
      (m.freeAll (a.instances ss))) ts' :=
  flow_inst (a' := { a with live := eraseEach a.live (a.instances ss) }) hS hI rfl rfl rfl rfl
    (fun _ _ _ _ _ _ _ _ c hc _ _ hρ _ hp =>
      candOK_free (fun b hb => (run_privAt hS hI hc hb).1.uniq) (by rw [hρ]; rfl) hp)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ x hx => by simp [Inst.defs] at hx)
    (fun _ _ _ _ h4 _ _ => Keep.freeAll fun hm => by
      obtain ⟨_, _, _, hl⟩ := mem_instances hm
      exact h4.2 hl) hT

/-- **A dynamic allocation keeps the tracking**: its slot is no
candidate. -/
theorem flow_dynAlloc (hS : SymBelow gs n₀) {s : SlotId} {n : Expr .size} {dims : List (Expr .size)}
    {body : List Inst} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {ts : List Trk}
    (hI : Inv En n₀ (.run (.dynAlloc s n dims :: body) term a stk m) ts) {d : DynDecl} (hd : a.fn.dynDecl s = some d)
    {sz : Int} {ty : DeclTy} {ts' : List Trk}
    (hT : TrkStep En gs (.run (.dynAlloc s n dims :: body) term a stk m) ts
      (.run body term { a with slots := setSlot a.slots s (allocDyn m sz (.object true) ty).2,
                               live := (allocDyn m sz (.object true) ty).2 :: a.live } stk
        (allocDyn m sz (.object true) ty).1) ts') :
    FlowSound En (.run body term { a with slots := setSlot a.slots s (allocDyn m sz (.object true) ty).2,
                                            live := (allocDyn m sz (.object true) ty).2 :: a.live } stk
        (allocDyn m sz (.object true) ty).1) ts' :=
  flow_inst (a' := { a with slots := setSlot a.slots s (allocDyn m sz (.object true) ty).2,
                            live := (allocDyn m sz (.object true) ty).2 :: a.live }) hS hI rfl rfl rfl rfl
    (fun _ _ _ _ _ _ _ _ c hc _ _ hρ _ hp => by
      have hsel := selection_cands hc
      have hnd := (Proof.Opt.cand_specP hsel (Proof.Opt.cand_mem hsel hc)).2.2.1
      have hne : c.slot ≠ s := fun e => hnd (e ▸ Priv.dynDecl_dynIds hd)
      refine candOK_allocNew ?_ ?_ (fun b hb => (run_privAt hS hI hc hb).2) ?_ hp
      · rfl
      · simp [setSlot, hne]
      · rw [hρ]; rfl)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ x hx => by simp [Inst.defs] at hx)
    (fun _ _ _ _ _ h5 _ => Keep.alloc h5 _ _ _ _ _ _) hT

/-- **An `alloca` keeps the tracking**: its result is a pointer. -/
theorem flow_alloca (hS : SymBelow gs n₀) {x : Temp .ptr} {n : Expr .size} {body : List Inst} {term : Term}
    {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {ts : List Trk}
    (hI : Inv En n₀ (.run (.alloca x n :: body) term a stk m) ts) {sz : Int} {ts' : List Trk}
    (hT : TrkStep En gs (.run (.alloca x n :: body) term a stk m) ts
      (.run body term { a with temps := a.temps.set ⟨_, x⟩ (.ptr (.blk (allocDyn m sz (.object true)).2 0 .whole)),
                               live := a.live ++ [(allocDyn m sz (.object true)).2] } stk
        (allocDyn m sz (.object true)).1) ts') :
    FlowSound En (.run body term { a with temps := a.temps.set ⟨_, x⟩ (.ptr (.blk (allocDyn m sz (.object true)).2 0 .whole)),
                                            live := a.live ++ [(allocDyn m sz (.object true)).2] } stk
        (allocDyn m sz (.object true)).1) ts' :=
  flow_inst (a' := { a with temps := a.temps.set ⟨_, x⟩ (.ptr (.blk (allocDyn m sz (.object true)).2 0 .whole)),
                            live := a.live ++ [(allocDyn m sz (.object true)).2] }) hS hI rfl rfl rfl rfl
    (fun _ _ _ _ _ _ _ _ c hc _ _ hρ _ hp => by
      refine candOK_allocNew ?_ ?_ (fun b hb => (run_privAt hS hI hc hb).2) ?_ hp
      · rfl
      · rfl
      · rw [hρ]; rfl)
    (fun y hy => Proof.Ssa.set_ne (by simpa [Inst.defs] using hy))
    (fun _ _ _ _ _ _ _ _ _ _ y hy _ => by
      simp only [Inst.defs, List.mem_singleton] at hy
      subst hy
      show Determ (a.temps.set _ _ _)
      rw [Proof.Ssa.set_eq]; exact .inr (.inl ⟨_, rfl⟩))
    (fun _ _ _ _ _ h5 _ => Keep.alloc h5 _ _ _ _ _ _) hT

/-! ### Edges -/

/-- **Taking an edge keeps the tracking**: the target's state is implied
by the block's (`Proof.Opt.flow_spec`), the target's claims by the
edge's (`claimsAt_edge`). -/
theorem flow_edge {term : Term} {a a' : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {t t' : Trk} {tr : List Trk}
    (hI : Inv En n₀ (.run [] term a stk m) (t :: tr)) {e : Edge} (he : e ∈ term.edges) {blk' : Cfg.Block}
    (ht : Cfg.Take instrSem gs a e blk' a') (hpt : t'.pt = (e.target, 0)) (hag : PromAgree a.fn t t') :
    FlowSound En (.run blk'.body blk'.term a' stk m) (t' :: tr) := by
  have hF := flowSound_iff.mp hI.flow_sound
  simp only [codesOf] at hF
  cases hF with
  | cons hA hR =>
    apply flowSound_iff.mpr
    simp only [codesOf]
    refine .cons ?_ hR
    obtain ⟨hb', vs, hvs, hlen, rfl⟩ := ht
    obtain ⟨⟨l, i⟩, rw, ρt⟩ := t
    obtain ⟨pt', rw', ρt'⟩ := t'
    simp only at hpt; subst hpt
    obtain ⟨hrw, hag⟩ := hag
    simp only at hrw hag
    obtain ⟨hpath, blk, hb, hterm, hle, hbody⟩ := hA.1
    have hge := Proof.Ssa.length_le_of_drop_nil hbody.symm
    have hi : i = blk.body.length := Nat.le_antisymm hle hge
    subst hi
    have he' : e ∈ blk.term.edges := hterm ▸ he
    have hsucc : Succ a.fn l e.target := ⟨blk, hb, e, he', rfl⟩
    obtain ⟨ls, hp⟩ := hpath
    refine ⟨⟨⟨_, .step hp hsucc⟩, blk', hb', rfl, Nat.zero_le _, rfl⟩, hrw.trans hA.2.1, fun hr => ?_⟩
    obtain ⟨hss, hfl, hcl⟩ := hA.2.2 (hrw ▸ hr)
    rw [flowPos_none _ rfl] at hfl ⊢
    refine ⟨hss, ?_, claimsAt_edge hss ⟨_, hp⟩ hb hcl he' ⟨hb', vs, hvs, hlen, rfl⟩⟩
    obtain ⟨blk₀, hb₀, hC⟩ := hfl
    rw [hb] at hb₀; cases hb₀
    refine ⟨blk', hb', fun c hc => ?_⟩
    replace hc : c ∈ (selection a.fn).cands := hc
    have hsel := selection_cands hc
    have hcm := Proof.Opt.cand_mem hsel hc
    have h := hC c hc
    rw [List.take_of_length_le (Nat.le_refl _), Proof.Opt.proj_foldl (cand_inj hc)] at h
    have himp := (Proof.Opt.flow_specP hsel hcm).2 (l, blk) (Func.block_mem hb) e.target
      (List.mem_map_of_mem he')
    simp only [List.take_zero, List.foldl_nil]
    exact (h.imp himp).keep rfl rfl (hag c hc) fun b _ => Keep.refl b m

/-- **A jump keeps the tracking.** -/
theorem flow_jump {e : Edge} {a a' : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {ts : List Trk}
    (hI : Inv En n₀ (.run [] (.jump e) a stk m) ts) {blk : Cfg.Block} (ht : Cfg.Take instrSem gs a e blk a')
    {ts' : List Trk} (hT : TrkStep En gs (.run [] (.jump e) a stk m) ts (.run blk.body blk.term a' stk m) ts') :
    FlowSound En (.run blk.body blk.term a' stk m) ts' := by
  obtain ⟨hpts, htemps⟩ := hT
  have hl := hI.flow_sound.1
  cases ts with
  | nil => simp [codesOf] at hl
  | cons t tr =>
    cases ts' with
    | nil => simp [Ssa.adv] at hpts
    | cons t' tr' =>
      simp only [TrkTemps] at htemps
      obtain ⟨rfl, hag⟩ := htemps
      simp only [Ssa.adv, List.map_cons, List.cons.injEq] at hpts
      exact flow_edge hI (by simp [Term.edges]) ht hpts.1 hag

/-- **A branch keeps the tracking.** -/
theorem flow_branch {w : Bits} {sg : Bool} {c : Expr (.int w sg)} {et ef : Edge} {a a' : Cfg.Act}
    {stk : List Cfg.Frame} {m : Mem} {ts : List Trk} (hI : Inv En n₀ (.run [] (.branch c et ef) a stk m) ts)
    {v : Val} {b : Bool} (hv : instrSem.eval (a.ctx gs) a.temps c = some v) (htr : C.truth m v = some b)
    {blk : Cfg.Block} (ht : Cfg.Take instrSem gs a (if b then et else ef) blk a') {ts' : List Trk}
    (hT : TrkStep En gs (.run [] (.branch c et ef) a stk m) ts (.run blk.body blk.term a' stk m) ts') :
    FlowSound En (.run blk.body blk.term a' stk m) ts' := by
  obtain ⟨hpts, htemps⟩ := hT
  have hl := hI.flow_sound.1
  cases ts with
  | nil => simp [codesOf] at hl
  | cons t tr =>
    cases ts' with
    | nil => simp [Ssa.adv, hv, htr] at hpts
    | cons t' tr' =>
      simp only [TrkTemps] at htemps
      obtain ⟨rfl, hag⟩ := htemps
      simp only [Ssa.adv, List.map_cons, hv, Option.bind_some, htr, List.cons.injEq] at hpts
      exact flow_edge hI (by cases b <;> simp [Term.edges]) ht hpts.1 hag

/-! ### Calls and returns -/

/-- **A started activation's tracking**: at its entry, where only a
parameter candidate's bits are set, its facts those of the prologue
(`EntryP`), and no claimed temporary is in scope. -/
theorem callee_flow {a : Cfg.Act} (hEn : En a.unit a.fn = true → SsaIntF a.fn) {eb : Cfg.Block}
    (heb : a.fn.block a.fn.entry = some eb) {t : Trk} (hpt : t.pt = (a.fn.entry, 0))
    (hrw : t.rw = En a.unit a.fn) (m : Mem) (hP : EntryP m a t) : ActFlow En m ⟨a, eb.body, eb.term, none⟩ t := by
  obtain ⟨pt, rw, ρt⟩ := t
  simp only at hpt hrw
  subst hpt hrw
  refine ⟨⟨⟨_, .refl⟩, eb, heb, rfl, Nat.zero_le _, rfl⟩, rfl, fun hr => ?_⟩
  have hss := hEn hr
  rw [flowPos_none _ rfl]
  refine ⟨hss, ⟨eb, heb, fun c hc => ?_⟩, claimsAt_entry hss.ok⟩
  have hsel := selection_cands hc
  simp only [List.take_zero, List.foldl_nil]
  rw [(Proof.Opt.flow_specP hsel (Proof.Opt.cand_mem hsel hc)).1]
  cases hp : c.par
  · exact CandOK.zero _ _ _ _
  · obtain ⟨b, v, hb, ho, hh, hρ⟩ := hP hr c hc hp
    exact ⟨fun _ => ⟨b, hb, ho⟩, fun _ => ⟨b, v, hb, ho, hh, hρ⟩⟩

/-- **A caller suspended at its call keeps its tracking** (its point at
the call, its state read after it: a call changes no candidate's bits),
and so do the other suspended activations, when the call keeps every
block below the next one. -/
theorem caller_flow (hS : SymBelow gs n₀) {dst : Option ATemp} {f : Callee} {sig : Sig} {args : List AExpr}
    {body : List Inst} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {t : Trk} {tr : List Trk}
    (hI : Inv En n₀ (.run (.op (.call dst f sig args) :: body) term a stk m) (t :: tr)) {m' : Mem}
    (hk : ∀ b, b < m.next → Keep b m m') :
    ActFlow En m' ⟨a, body, term, some dst⟩ t ∧ F2 (ActFlow En m') (stk.map codesOf.frameCode) tr := by
  have hF := flowSound_iff.mp hI.flow_sound
  simp only [codesOf] at hF
  cases hF with
  | cons hA hR =>
    refine ⟨?_, tail_keep_run hS hI hR (fun b _ _ _ _ h5 _ => hk b h5) rfl⟩
    obtain ⟨⟨l, i⟩, rw, ρt⟩ := t
    obtain ⟨⟨hpath, blk, hb, hterm, hle, hbody⟩, hrwE, hrest⟩ := hA
    obtain ⟨hi, hrest'⟩ := Proof.Ssa.drop_eq_cons hbody.symm
    refine ⟨⟨hpath, blk, hb, hterm, .inl ⟨f, sig, args, hi⟩, hrest'.symm⟩, hrwE, fun hr => ?_⟩
    obtain ⟨hss, hfl, hcl⟩ := hrest hr
    rw [flowPos_none _ rfl] at hfl
    refine ⟨hss, ?_, hcl⟩
    simp only [Code.flowPos, Option.isSome_some, ite_true]
    exact flowAt_step hb hi rfl hfl fun c hc p hp =>
      hp.keep rfl rfl rfl fun b hb => hk b (run_privAt hS hI hc hb).2

/-- **A caller suspended at its `callMem` keeps its tracking**, its
activation holding the result object's address in the call's
destination, which no claim names; and so do the other suspended
activations, when the call keeps every block below the next one. -/
theorem caller_flowMem (hS : SymBelow gs n₀) {x : Temp .ptr} {f : Callee} {sig : Sig} {n al : Nat}
    {args : List AExpr} {body : List Inst} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {t : Trk}
    {tr : List Trk} (hI : Inv En n₀ (.run (.callMem x f sig n al args :: body) term a stk m) (t :: tr)) {m' : Mem}
    (bt : BlockId) (hk : ∀ b, b < m.next → Keep b m m') :
    ActFlow En m' ⟨a.withRes x bt, body, term, some none⟩ t ∧ F2 (ActFlow En m') (stk.map codesOf.frameCode) tr := by
  have hF := flowSound_iff.mp hI.flow_sound
  simp only [codesOf] at hF
  cases hF with
  | cons hA hR =>
    refine ⟨?_, tail_keep_run hS hI hR (fun b _ _ _ _ h5 _ => hk b h5) rfl⟩
    obtain ⟨⟨l, i⟩, rw, ρt⟩ := t
    obtain ⟨⟨hpath, blk, hb, hterm, hle, hbody⟩, hrwE, hrest⟩ := hA
    obtain ⟨hi, hrest'⟩ := Proof.Ssa.drop_eq_cons hbody.symm
    refine ⟨⟨hpath, blk, hb, hterm, .inr ⟨rfl, x, f, sig, n, al, args, hi⟩, hrest'.symm⟩, hrwE, fun hr => ?_⟩
    obtain ⟨hss, hfl, hcl⟩ := hrest hr
    rw [flowPos_none _ rfl] at hfl
    refine ⟨hss, ?_, fun y hy hd => ?_⟩
    · simp only [Code.flowPos, Option.isSome_some, ite_true]
      exact flowAt_step (a' := a.withRes x bt) hb hi rfl hfl fun c hc p hp =>
        hp.keep rfl rfl rfl fun b hb => hk b (run_privAt hS hI hc hb).2
    · have hne : y ≠ ⟨.ptr, x⟩ := by
        rintro rfl
        have hok := defOk_at hy hb hi
        simp_all [Compile.Opt.defOk, Inst.defs]
      show Determ (a.temps.set ⟨.ptr, x⟩ _ y)
      rw [Proof.Ssa.set_ne hne]
      exact hcl y hy hd

theorem setDst_fn (a : Cfg.Act) (d : Option ATemp) (v : Val) : (a.setDst d v).fn = a.fn := by
  cases d <;> rfl

theorem setDst_slots (a : Cfg.Act) (d : Option ATemp) (v : Val) : (a.setDst d v).slots = a.slots := by
  cases d <;> rfl

theorem setDst_unit (a : Cfg.Act) (d : Option ATemp) (v : Val) : (a.setDst d v).unit = a.unit := by
  cases d <;> rfl

/-- **A caller resumed after its call keeps its tracking**, when the
return keeps its candidates' instances. -/
theorem resume_flow {a : Cfg.Act} {dst : Option ATemp} {body : List Inst} {term : Term} {m m' : Mem} {t t' : Trk}
    (hC : ActFlow En m ⟨a, body, term, some dst⟩ t)
    (hk : ∀ c ∈ (selection a.fn).cands, ∀ b, a.slots c.slot = some b → Keep b m m')
    (hpt : t'.pt = (t.pt.1, t.pt.2 + 1)) (hag : PromAgree a.fn t t') (v : Val) :
    ActFlow En m' ⟨a.setDst dst v, body, term, none⟩ t' := by
  obtain ⟨⟨l, i⟩, rw, ρt⟩ := t
  obtain ⟨pt', rw', ρt'⟩ := t'
  simp only at hpt; subst hpt
  obtain ⟨hrw, hag⟩ := hag
  simp only at hrw hag
  obtain ⟨⟨hpath, blk, hb, hterm, hcall, hbody⟩, hrwE, hrest⟩ := hC
  obtain ⟨ins, hi, hfr, hnc⟩ : ∃ ins, blk.body[i]? = some ins ∧
      (∀ y, y ∉ ins.defs → (a.setDst dst v).temps y = a.temps y) ∧
      ∀ x ∈ ins.defs, claimed (selection a.fn).claims x = true → False := by
    rcases hcall with ⟨f, sig, args, hi⟩ | ⟨rfl, y, f, sig, n, al, args, hi⟩
    · refine ⟨_, hi, fun y hy => ?_, fun x hx hc => ?_⟩
      · cases dst with
        | none => rfl
        | some x =>
          simp only [Inst.defs, instrDef, Option.toList_some, List.mem_singleton] at hy
          exact Proof.Ssa.set_ne hy
      · have hok := defOk_at hc hb hi
        cases dst <;> simp_all [Compile.Opt.defOk, Inst.defs, instrDef]
    · refine ⟨_, hi, fun _ _ => rfl, fun x hx hc => ?_⟩
      have hok := defOk_at hc hb hi
      simp_all [Compile.Opt.defOk, Inst.defs]
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  have hfn := setDst_fn a dst v
  refine ⟨⟨by rw [hfn]; exact hpath, blk, by rw [hfn]; exact hb, hterm, hlt, hbody⟩,
    by rw [hfn, setDst_unit]; exact hrw.trans hrwE, fun hr => ?_⟩
  obtain ⟨hss, hfl, hcl⟩ := hrest (hrw ▸ hr)
  simp only [Code.flowPos, Option.isSome_some, ite_true] at hfl
  rw [flowPos_none _ rfl]
  refine ⟨hfn ▸ hss, ?_, ?_⟩
  · obtain ⟨blk₀, hb₀, hc⟩ := hfl
    unfold FlowAt
    rw [hfn]
    exact ⟨blk₀, hb₀, fun c hc' => (hc c hc').keep hfn (by rw [setDst_slots]) (hag c hc') (hk c hc')⟩
  · exact claimsAt_next hfn hb hi hcl hfr fun x hx hc => (hnc x hx hc).elim

theorem retFrees_live {a : Cfg.Act} {first : List SlotId} {b : BlockId} (h : b ∈ a.retFrees first) : b ∈ a.live := by
  simp only [Act.retFrees, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨_, _, _, hl⟩ := mem_instances h
    exact hl
  · exact eraseEach_sub h

theorem retAll_cases {a : Cfg.Act} {first : List SlotId} {b : BlockId} (h : b ∈ a.retAll first) :
    b ∈ a.retFrees first ∨ b ∈ a.tmps := by
  unfold Act.retAll at h; exact List.mem_append.mp h

theorem flowSound_nil {S : Cfg.State} (h : codesOf S = []) : FlowSound En S [] :=
  ⟨by rw [h]; rfl, fun _ hx => by rw [h] at hx; simp at hx⟩

/-- **A call keeps the tracking**: the callee's record is pushed (an
internal call), or the caller's becomes the pending call's (an external
one). -/
theorem flow_call (hS : SymBelow gs n₀) (hEn : ∀ u sym f, Cfg.funcIn gs u sym = some f → En u f = true → SsaIntF f) {log : List Event}
    {dst : Option ATemp} {f : Callee} {sig : Sig} {args : List AExpr} {body : List Inst} {term : Term} {a : Cfg.Act}
    {stk : List Cfg.Frame} {m : Mem} {ts : List Trk} {l : Option Event} {s' : Cfg.State}
    (hI : Inv En n₀ (.run (.op (.call dst f sig args) :: body) term a stk m) ts)
    (hc : Cfg.CallStep instrSem gs log a dst f sig args body term stk m l s') {ts' : List Trk}
    (hT : TrkStep En gs (.run (.op (.call dst f sig args) :: body) term a stk m) ts s' ts') : FlowSound En s' ts' := by
  have hl := hI.flow_sound.1
  cases ts with
  | nil => simp [codesOf] at hl
  | cons t tr =>
    obtain ⟨hpts, htemps⟩ := hT
    cases hc with
    | internal _ _ _ _ _ _ hf _ _ hB hV heb =>
      obtain ⟨⟨l, i⟩, rw, ρt⟩ := t
      simp only [Ssa.adv, List.map_cons, List.length_cons, Nat.succ_ne_self, ite_false] at hpts
      cases ts' with
      | nil => cases hpts
      | cons t' tr' =>
        simp only [List.map_cons, List.cons.injEq] at hpts
        simp only [TrkTemps, List.length_cons, Nat.succ_ne_self, ite_false] at htemps
        obtain ⟨⟨t₀, rfl, hag⟩, hrw, hP⟩ := htemps
        have hk : ∀ b, b < m.next → Keep b m _ := fun b hb =>
          (Keep.bindParams hB hb).trans
            (Keep.vaEntry hV (Nat.lt_of_lt_of_le hb (Bridge.LiveOwner.bindParams hB).1.next))
        obtain ⟨hC, hR⟩ := caller_flow hS hI hk
        apply flowSound_iff.mpr
        simp only [codesOf, List.map_cons]
        refine .cons ?_ (.cons (hC.agree (List.cons.inj hpts.2).1 hag) hR)
        exact callee_flow (hEn _ _ _ hf) (by exact heb) (by exact hpts.1) (by exact hrw) _ hP
    | external _ _ _ _ _ _ _ h1 _ h2 h3 =>
      cases ts' with
      | nil => simp [Ssa.adv] at hpts
      | cons t' tr' =>
      simp only [TrkTemps] at htemps
      obtain ⟨rfl, hag⟩ := htemps
      simp only [Ssa.adv, List.map_cons, List.cons.injEq] at hpts
      have hk : ∀ b, b < m.next → Keep b m _ := fun b _ =>
        (Keep.toAbiList h1).trans ((Keep.ofGrow (Bridge.exposeClosure_grow h2)).trans
          ((Keep.ofGrow (Bridge.revealShared_grow h3)).trans (Keep.ofEq (m' := Mem.pushView _) rfl)))
      obtain ⟨hC, hR⟩ := caller_flow hS hI hk
      apply flowSound_iff.mpr
      simp only [codesOf, List.map_cons]
      exact .cons (hC.agree hpts.1 hag) hR
    | placeRefused =>
      simp only [Ssa.adv, List.map_eq_nil_iff] at hpts
      subst hpts
      exact flowSound_nil rfl

/-- **A `callMem` keeps the tracking**: the callee's record is pushed
(an internal call), or the caller's becomes the pending call's (an
external one); the caller's activation gains the result object. -/
theorem flow_callMem (hS : SymBelow gs n₀) (hEn : ∀ u sym f, Cfg.funcIn gs u sym = some f → En u f = true → SsaIntF f)
    {log : List Event} {x : Temp .ptr} {f : Callee} {sig : Sig} {n al : Nat} {args : List AExpr} {body : List Inst}
    {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {ts : List Trk} {l : Option Event} {s' : Cfg.State}
    (hI : Inv En n₀ (.run (.callMem x f sig n al args :: body) term a stk m) ts)
    (hc : Cfg.CallMemStep instrSem gs log a x f sig n al args body term stk m l s') {ts' : List Trk}
    (hT : TrkStep En gs (.run (.callMem x f sig n al args :: body) term a stk m) ts s' ts') : FlowSound En s' ts' := by
  have hl := hI.flow_sound.1
  cases ts with
  | nil => simp [codesOf] at hl
  | cons t tr =>
    obtain ⟨hpts, htemps⟩ := hT
    cases hc with
    | @internal p vs bb blk u sym fn m₀ bt σ m' bs eb _ _ _ _ _ _ hf _ _ _ hal _ hB heb =>
      obtain ⟨⟨l, i⟩, rw, ρt⟩ := t
      simp only [Ssa.adv, List.map_cons, List.length_cons, Nat.succ_ne_self, ite_false] at hpts
      cases ts' with
      | nil => cases hpts
      | cons t' tr' =>
        simp only [List.map_cons, List.cons.injEq] at hpts
        simp only [TrkTemps, List.length_cons, Nat.succ_ne_self, ite_false] at htemps
        obtain ⟨⟨t₀, rfl, hag⟩, hrw, hP⟩ := htemps
        have hk : ∀ b, b < m.next → Keep b m m' := fun b hb => by
          have h1 := Keep.alloc hb n al .untyped (.object true) .unit false
          rw [hal] at h1
          exact h1.trans (Keep.bindParams hB (Nat.lt_of_lt_of_le hb (Bridge.LiveOwner.OwnK.alloc_eq hal).next))
        obtain ⟨hC, hR⟩ := caller_flowMem hS hI bt hk
        apply flowSound_iff.mpr
        simp only [codesOf, List.map_cons]
        refine .cons ?_ (.cons (hC.agree (List.cons.inj hpts.2).1 hag) hR)
        exact callee_flow (hEn _ _ _ hf) (by exact heb) (by exact hpts.1) (by exact hrw) _ hP
    | @external p vs bb blk sym m₁ abis m₂ m₃ m₃' bt m₄ a₀ blkT w _ _ _ _ _ _ _ hta _ hec hrs hal hrv hbt =>
      cases ts' with
      | nil => simp [Ssa.adv] at hpts
      | cons t' tr' =>
      simp only [TrkTemps] at htemps
      obtain ⟨rfl, hag⟩ := htemps
      simp only [Ssa.adv, List.map_cons, List.cons.injEq] at hpts
      have hn : m.next ≤ m₃.next := ((Bridge.LiveOwner.OwnK.toAbiList hta).trans
        (Bridge.LiveOwner.OwnK.ofGrow ((Bridge.exposeClosure_grow hec).trans (Bridge.revealShared_grow hrs)))).next
      obtain ⟨-, hbt'⟩ : m₃'.next = m₃.next + 1 ∧ bt = m₃.next := by
        have := Priv.alloc_next m₃ n al .untyped (.object true) .unit false; rw [hal] at this; exact this
      have hk : ∀ b, b < m.next → Keep b m _ := fun b hb => by
        have hb₃ := Nat.lt_of_lt_of_le hb hn
        have h1 := Keep.alloc hb₃ n al .untyped (.object true) .unit false
        rw [hal] at h1
        exact (Keep.toAbiList hta).trans ((Keep.ofGrow (Bridge.exposeClosure_grow hec)).trans
          ((Keep.ofGrow (Bridge.revealShared_grow hrs)).trans (h1.trans ((Keep.ofGrow (Bridge.reveal_grow hrv)).trans
            ((Keep.update_ne (b' := bt) { blkT with shared := true } (by rw [hbt']; exact Nat.ne_of_gt hb₃)).trans
              (Keep.ofEq (m := m₄.update bt { blkT with shared := true })
                (m' := (m₄.update bt { blkT with shared := true }).pushView) rfl))))))
      obtain ⟨hC, hR⟩ := caller_flowMem hS hI bt hk
      apply flowSound_iff.mpr
      simp only [codesOf, List.map_cons]
      exact .cons (hC.agree hpts.1 hag) hR
    | placeRefused =>
      simp only [Ssa.adv, List.map_eq_nil_iff] at hpts
      subst hpts
      exact flowSound_nil rfl
    | placeMemRefused =>
      simp only [Ssa.adv, List.map_eq_nil_iff] at hpts
      subst hpts
      exact flowSound_nil rfl

/-- **An `endFull` keeps the tracking**: the result objects it frees
are no slot's. -/
theorem flow_endFull (hS : SymBelow gs n₀) {body : List Inst} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame}
    {m : Mem} {ts : List Trk} (hI : Inv En n₀ (.run (.endFull :: body) term a stk m) ts) {ts' : List Trk}
    (hT : TrkStep En gs (.run (.endFull :: body) term a stk m) ts
      (.run body term { a with tmps := [] } stk (m.freeAll a.tmps)) ts') :
    FlowSound En (.run body term { a with tmps := [] } stk (m.freeAll a.tmps)) ts' :=
  flow_inst (a' := { a with tmps := [] }) hS hI rfl rfl rfl rfl
    (fun _ _ _ _ _ _ _ _ c hc _ _ hρ _ hp => hp.keep rfl rfl (by rw [hρ]; rfl) fun b hb =>
      Keep.freeAll fun hm => hI.tmps_free a List.mem_cons_self b hm a List.mem_cons_self c.slot hb)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ x hx => by simp [Inst.defs] at hx)
    (fun _ _ _ _ _ _ ht => Keep.freeAll ht) hT

/-- **A return into a caller of the units keeps the tracking**: the
returning activation frees only its own blocks. -/
theorem flow_retInternal (hS : SymBelow gs n₀) {r : Option AExpr} {first : List SlotId} {a a' : Cfg.Act}
    {dst : Option ATemp} {body : List Inst} {term : Term} {stk : List Cfg.Frame} {m : Mem} {v : Val} {ts ts' : List Trk}
    (hI : Inv En n₀ (.run [] (.ret r first) a (.internal dst body term a' :: stk) m) ts)
    (hT : TrkStep En gs (.run [] (.ret r first) a (.internal dst body term a' :: stk) m) ts
      (.run body term (a'.setDst dst v) stk (m.freeAll (a.retAll first))) ts') :
    FlowSound En (.run body term (a'.setDst dst v) stk (m.freeAll (a.retAll first))) ts' := by
  have hF := flowSound_iff.mp hI.flow_sound
  simp only [codesOf, List.map_cons] at hF
  cases hF with
  | cons _ hF =>
    cases hF with
    | cons hC hR =>
      rename_i t₀ _ t tr
      obtain ⟨hpts, htemps⟩ := hT
      obtain ⟨⟨l, i⟩, rw, ρt⟩ := t
      simp only [Ssa.adv, List.map_cons] at hpts
      cases ts' with
      | nil => cases hpts
      | cons t' tr' =>
        simp only [List.map_cons, List.cons.injEq] at hpts
        simp only [TrkTemps] at htemps
        obtain ⟨rfl, hag⟩ := htemps
        rw [setDst_fn] at hag
        have hk : ∀ x ∈ (Cfg.Frame.internal dst body term a' :: stk).map frameAct, ∀ c ∈ (selection x.fn).cands,
            ∀ b, x.slots c.slot = some b → Keep b m (m.freeAll (a.retAll first)) := fun x hx c hc b hb =>
          Keep.freeAll fun hm => (retAll_cases hm).elim
            (fun hm => (susp_facts hS hI hx (cand_slot hc) hb).2.2.2.1.2 (retFrees_live hm))
            (fun hm => hI.tmps_free a List.mem_cons_self b hm x (List.mem_cons_of_mem _ hx) c.slot hb)
        apply flowSound_iff.mpr
        simp only [codesOf]
        refine .cons (resume_flow hC (hk a' List.mem_cons_self) hpts.1 hag v) ?_
        exact hR.mono_mem fun x hx t hA => hA.keep (hk x.act (List.mem_cons_of_mem _ (mem_frameCode hx)))

/-- **A return out keeps the tracking** of the suspended activations. -/
theorem flow_retOut (hS : SymBelow gs n₀) {r : Option AExpr} {first : List SlotId} {a : Cfg.Act}
    {stk : List Cfg.Frame} {m : Mem} {v : Val} {m₁ m₃ m₄ : Mem} {x : Option AbiVal} {ev : Event} {ts ts' : List Trk}
    (hI : Inv En n₀ (.run [] (.ret r first) a stk m) ts) (hP : RetPrep a.fn.resBytes a.fn.sig.ret m v m₁ x)
    (hX : (m₁.freeAll (a.retAll first)).ExposeClosure [v] m₃) (hR3 : m₃.RevealShared m₄)
    (hT : TrkStep En gs (.run [] (.ret r first) a stk m) ts (.wait (recordEv stk ev) m₄.recordRet) ts') :
    FlowSound En (.wait (recordEv stk ev) m₄.recordRet) ts' := by
  have hF := flowSound_iff.mp hI.flow_sound
  simp only [codesOf] at hF
  cases hF with
  | cons _ hR =>
    obtain ⟨-, htemps⟩ := hT
    simp only [TrkTemps, List.tail_cons] at htemps
    subst htemps
    apply flowSound_iff.mpr
    simp only [codesOf]
    exact tail_keep_run hS hI hR (fun b _ _ _ h4 _ ht =>
      (Keep.retPrep hP).trans ((Keep.freeAll fun hm => (retAll_cases hm).elim (fun hm => h4.2 (retFrees_live hm)) ht).trans
        ((Keep.ofGrow (Bridge.exposeClosure_grow hX)).trans
          ((Keep.ofGrow (Bridge.revealShared_grow hR3)).trans (Keep.ofEq (m' := m₄.recordRet) rfl))))) (frameCode_recordEv stk ev)

/-! ### The environment -/

theorem wait_keep {stk : List Cfg.Frame} {m : Mem} {ts : List Trk} (hI : Inv En n₀ (.wait stk m) ts) {m' : Mem}
    (hk : ∀ b, EnvP b m → Keep b m m') : ∀ x ∈ stk.map codesOf.frameCode, ∀ c ∈ (selection x.act.fn).cands,
      ∀ b, x.act.slots c.slot = some b → Keep b m m' :=
  fun _ hx _ hc _ hb => hk _ (wait_facts hI (mem_frameCode hx) (cand_slot hc) hb)

/-- **An external call's return keeps the tracking.** -/
theorem flow_extRet {f : String} {args : List AbiVal} {hist : List Event} {rt : Option AbiTy} {dst : Option ATemp}
    {body : List Inst} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {A : Nat → Prop}
    {ops : List EnvOp} {m₁ m₂ : Mem} {r : Option AbiVal} {v : Val} {ts ts' : List Trk}
    (hI : Inv En n₀ (.wait (.pending f args hist rt dst body term a :: stk) m) ts) (hE : m.EnvOps A ops m₁)
    (hO : OfAbiRet m₁ rt r m₂ v)
    (hT : TrkStep En gs (.wait (.pending f args hist rt dst body term a :: stk) m) ts
      (.run body term (a.setDst dst v) stk m₂.popView) ts') :
    FlowSound En (.run body term (a.setDst dst v) stk m₂.popView) ts' := by
  have hk := wait_keep hI (m' := m₂.popView) fun b hP =>
    (envOps_keep hE hP).trans ((Keep.ofAbiRet hO).trans (Keep.ofEq rfl))
  have hF := flowSound_iff.mp hI.flow_sound
  simp only [codesOf, List.map_cons] at hF
  cases hF with
  | cons hC hR =>
    rename_i t tr
    obtain ⟨hpts, htemps⟩ := hT
    obtain ⟨⟨l, i⟩, rw, ρt⟩ := t
    simp only [TrkTemps, List.length_cons, Nat.ne_of_lt (Nat.lt_succ_self _), ite_false] at htemps
    obtain ⟨t₀, tr₀, t', he, rfl, hag⟩ := htemps
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [setDst_fn] at hag
    simp only [Ssa.adv, List.length_cons, Nat.ne_of_lt (Nat.lt_succ_self _), ite_false, List.map_cons,
      List.cons.injEq] at hpts
    apply flowSound_iff.mpr
    simp only [codesOf]
    refine .cons (resume_flow hC (hk (codesOf.frameCode (.pending f args hist rt dst body term a))
      List.mem_cons_self) hpts.1 hag v) ?_
    exact hR.mono_mem fun x hx t hA => hA.keep (hk x (List.mem_cons_of_mem _ hx))

/-- **A call in keeps the tracking**: the callee's record is pushed. -/
theorem flow_callIn {stk : List Cfg.Frame} {m : Mem} {A : Nat → Prop}
    {ops : List EnvOp} {m₁ m₂ m₃ : Mem} {tys : List AbiTy} {args : List AbiVal} {vs : List Val} {fn : Func} {u : Nat}
    {σ : SlotId → Option BlockId} {bs : List BlockId} {eb : Cfg.Block} {ev : Event} {ts ts' : List Trk}
    (hEn : En u fn = true → SsaIntF fn) (hI : Inv En n₀ (.wait stk m) ts) (hE : m.EnvOps A ops m₁) (hO : OfAbiList m₁ tys args m₂ vs)
    (hB : Cfg.BindParams fn u (fun _ => none) m₂ fn.params (fn.slotArgs vs) σ m₃ bs)
    (heb : fn.block fn.entry = some eb)
    (hT : TrkStep En gs (.wait stk m) ts (.run eb.body eb.term (Act.start u fn σ bs vs) (recordEv stk ev) m₃) ts') :
    FlowSound En (.run eb.body eb.term (Act.start u fn σ bs vs) (recordEv stk ev) m₃) ts' := by
  have hk := wait_keep hI (m' := m₃) fun b hP =>
    (envOps_keep hE hP).trans ((Keep.ofAbiList hO).trans (Keep.bindParams hB
      (Nat.lt_of_lt_of_le hP.2.1 (Nat.le_trans (Bridge.LiveOwner.OwnK.envOps hE).next
        (Bridge.LiveOwner.OwnK.ofAbiList hO).next))))
  have hF := flowSound_iff.mp hI.flow_sound
  simp only [codesOf] at hF
  obtain ⟨hpts, htemps⟩ := hT
  simp only [TrkTemps, Proof.Ssa.length_recordEv, ite_true] at htemps
  obtain ⟨t', rfl, hrw, hP⟩ := htemps
  simp only [Ssa.adv, Proof.Ssa.length_recordEv, ite_true, List.map_cons, List.cons.injEq] at hpts
  apply flowSound_iff.mpr
  simp only [codesOf]
  rw [frameCode_recordEv]
  exact .cons (callee_flow hEn heb hpts.1 hrw _ hP) (hF.mono_mem fun x hx t hA => hA.keep (hk x hx))

/-- **The environment's operations during an external call keep the
tracking.** -/
theorem flow_envStep {f : String} {args : List AbiVal} {hist : List Event} {rt : Option AbiTy} {dst : Option ATemp}
    {body : List Inst} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {A : Nat → Prop}
    {ops : List EnvOp} {m₁ : Mem} {ts ts' : List Trk}
    (hI : Inv En n₀ (.wait (.pending f args hist rt dst body term a :: stk) m) ts) (hE : m.EnvOps A ops m₁)
    (hT : TrkStep En gs (.wait (.pending f args hist rt dst body term a :: stk) m) ts
      (.wait (.pending f args (hist ++ [.envStep ops]) rt dst body term a :: stk) m₁) ts') :
    FlowSound En (.wait (.pending f args (hist ++ [.envStep ops]) rt dst body term a :: stk) m₁) ts' := by
  have hk := wait_keep hI (m' := m₁) fun b hP => envOps_keep hE hP
  obtain ⟨-, htemps⟩ := hT
  simp only [TrkTemps] at htemps
  subst htemps
  have hF := flowSound_iff.mp hI.flow_sound
  apply flowSound_iff.mpr
  exact hF.mono_mem fun x hx t hA => hA.keep (hk x hx)

/-! ### Every step -/

/-- **The tracking is kept by every step** of the input, when it moves as
`TrkStep` says, given `SymBelow` and that every selected input function
`Cfg.funcIn` finds (`En u f = true`) is in SSA form of its non-floating
temporaries (`hEn`). -/
theorem flow_step (hS : SymBelow gs n₀) (hEn : ∀ u sym f, Cfg.funcIn gs u sym = some f → En u f = true → SsaIntF f) {E : EnvSpec} {log : List Event}
    {s s' : Cfg.State} {l : Option Event} (hs : Cfg.Step instrSem gs E log s l s') {ts ts' : List Trk}
    (hI : Inv En n₀ s ts) (hT : TrkStep En gs s ts s' ts') : FlowSound En s' ts' := by
  cases hs with
  | op _ _ hx => exact flow_op hS hI hx hT
  | vol hv _ hx => exact flow_vol hS hI hv hx hT
  | atomVol hv _ hx => exact flow_atomVol hS hI hv hx hT
  | call hc => exact flow_call hS hEn hI hc hT
  | callMem hc => exact flow_callMem hS hEn hI hc hT
  | endFull => exact flow_endFull hS hI hT
  | alloc hA => exact flow_alloc hS hI hA hT
  | free => exact flow_free hS hI hT
  | dynAlloc _ hd _ _ _ => exact flow_dynAlloc hS hI hd hT
  | alloca => exact flow_alloca hS hI hT
  | jump ht => exact flow_jump hI ht hT
  | branch hv hb ht => exact flow_branch hI hv hb ht hT
  | retInternal => exact flow_retInternal hS hI hT
  | retOut _ _ hP hX hR _ => exact flow_retOut hS hI hP hX hR hT
  | extRet hE hO _ => exact flow_extRet hI hE hO hT
  | callIn _ ht hE hO hB heb _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hf, _⟩ := ht
    exact flow_callIn (hEn _ _ _ hf) hI hE hO hB heb hT
  | envIdle =>
    obtain ⟨-, htemps⟩ := hT
    simp only [TrkTemps] at htemps
    subst htemps
    exact hI.flow_sound
  | envStep hE => exact flow_envStep hI hE hT
  | _ =>
    obtain ⟨hpts, -⟩ := hT
    simp only [Ssa.adv, List.map_eq_nil_iff] at hpts
    subst hpts
    exact flowSound_nil rfl

/-! ### The invariant -/

/-- **Slot promotion's invariant is kept by every step**, with the
tracking moving as `TrkStep` says; with the code invariant
(`Prune.Inv`) the privacy step uses, and the live lists' bound
(`Bridge.LiveOwner.LO`) in the state after. -/
theorem inv_step (hS : SymBelow gs n₀) (hEn : ∀ u sym f, Cfg.funcIn gs u sym = some f → En u f = true → SsaIntF f) {E : EnvSpec} {log : List Event}
    {s s' : Cfg.State} {l : Option Event} (hs : Cfg.Step instrSem gs E log s l s') (hc : Prune.Inv s)
    (hL : Bridge.LiveOwner.LO s') {ts ts' : List Trk} (hI : Inv En n₀ s ts) (hT : TrkStep En gs s ts s' ts') :
    Inv En n₀ s' ts' :=
  ⟨Priv.inv_step hS hs hc hI.slot_private, slot_inst_step hs hI.slot_private hI.slot_inst, live_below_of_lo hL,
    slot_owned_step hs hI.slot_private hI.slot_owned hI.live_below, flow_step hS hEn hs hI hT,
    (tmps_step hs hI.slot_private hI.tmps_below hI.tmps_free).1, (tmps_step hs hI.slot_private hI.tmps_below hI.tmps_free).2⟩

/-- An execution with its tracking: each step's records as `TrkStep`
says. -/
inductive TrkStar (En : Nat → Func → Bool) (gs : List Cfg.Unit) (E : EnvSpec) :
    Cfg.State × List Event → List Trk → Cfg.State × List Event → List Trk → Prop
  | refl {c : Cfg.State × List Event} {ts : List Trk} : TrkStar En gs E c ts c ts
  | step {c c₁ c' : Cfg.State × List Event} {ts ts₁ ts' : List Trk} {ev : Option Event} :
      (Cfg.lts gs E).step c ev c₁ → TrkStep En gs c.1 ts c₁.1 ts₁ → TrkStar En gs E c₁ ts₁ c' ts' →
      TrkStar En gs E c ts c' ts'

/-- **The invariant along a tracked execution.** -/
theorem inv_star (hS : SymBelow gs n₀) (hEn : ∀ u sym f, Cfg.funcIn gs u sym = some f → En u f = true → SsaIntF f) {E : EnvSpec}
    {c c' : Cfg.State × List Event} {ts ts' : List Trk} (h : TrkStar En gs E c ts c' ts') (hc : Prune.Inv c.1)
    (hL : Bridge.LiveOwner.LO c.1) (hI : Inv En n₀ c.1 ts) :
    Prune.Inv c'.1 ∧ Bridge.LiveOwner.LO c'.1 ∧ Inv En n₀ c'.1 ts' := by
  induction h with
  | refl => exact ⟨hc, hL, hI⟩
  | step h₁ hT _ ih =>
    have hL' := Bridge.LiveOwner.lo_step h₁.1 hL
    exact ih (Prune.step_inv hc h₁.1) hL' (inv_step hS hEn h₁.1 hc hL' hI hT)

/-! ### Every execution is tracked -/

/-- Distinct candidates have distinct temporaries. -/
theorem pT_inj {f : Func} {c c' : Cand} (hc : c ∈ (selection f).cands) (hc' : c' ∈ (selection f).cands)
    (h : pT f c = pT f c') : c = c' := by
  have hsel := selection_cands hc
  have hi : c.idx = c'.idx := by
    have := congrArg (fun x : ATemp => x.2.idx) h
    simp only [pT, promT] at this
    omega
  have hm := Proof.Opt.cand_mem hsel hc
  have hm' := Proof.Opt.cand_mem hsel hc'
  have hs := Proof.Opt.cand_idx_inj hsel hm hm' hi
  rw [hs, hm'] at hm
  cases hm; rfl

/-- The temporaries `ρ` with each candidate's temporary set to `val`. -/
noncomputable def setP (f : Func) (val : Cand → Val) (ρ : Cfg.Temps) : Cfg.Temps := fun y =>
  if h : ∃ c ∈ (selection f).cands, pT f c = y then val (Classical.choose h) else ρ y

theorem setP_pT {f : Func} {val : Cand → Val} {ρ : Cfg.Temps} {c : Cand} (hc : c ∈ (selection f).cands) :
    setP f val ρ (pT f c) = val c := by
  have h : ∃ c' ∈ (selection f).cands, pT f c' = pT f c := ⟨c, hc, rfl⟩
  simp only [setP, h, ↓reduceDIte]
  obtain ⟨hm, he⟩ := Classical.choose_spec h
  rw [pT_inj hm hc he]

theorem trk_same {ins : Inst} {body body' : List Inst} {term term' : Term} {a a' : Cfg.Act}
    {stk stk' : List Cfg.Frame} {m m' : Mem} {ts : List Trk} (hlen : stk'.length = stk.length)
    (hl : (codesOf (.run (ins :: body) term a stk m)).length = ts.length) :
    ∃ ts', TrkStep En gs (.run (ins :: body) term a stk m) ts (.run body' term' a' stk' m') ts' := by
  cases ts with
  | nil => simp [codesOf] at hl
  | cons t tr =>
    obtain ⟨⟨l, i⟩, rw, ρ⟩ := t
    refine ⟨⟨(l, i + 1), rw, setP a.fn (fun c => certT a.fn (selection a.fn).claims c (a.ctx gs) a.temps ρ ins) ρ⟩ :: tr,
      ?_, ?_⟩
    · simp [Ssa.adv, hlen]
    · simp only [TrkTemps, hlen, ite_true]
      exact ⟨by trivial, by trivial, fun _ c hc => setP_pT hc⟩

/-- **A callee's temporaries at its entry, as the prologue sets them**:
given its parameter candidates' instances' facts, the temporaries with
each one's temporary set to its value rounded meet `ParOK`. -/
theorem entry_temps {m : Mem} {a : Cfg.Act}
    (h : ∀ c ∈ (selection a.fn).cands, c.par = true → ∃ b v, a.slots c.slot = some b ∧ LiveObj m b ∧
      SlotHolds m b c.ty v) :
    ∃ ρ, ∀ c ∈ (selection a.fn).cands, c.par = true → ParOK m a ρ c := by
  classical
  let P : Cand → Val → Prop := fun c v => ∃ b, a.slots c.slot = some b ∧ LiveObj m b ∧ SlotHolds m b c.ty v
  refine ⟨setP a.fn (fun c => if hx : ∃ v, P c v then Proof.Opt.roundVal c.ty (Classical.choose hx) else .undef)
    Temps.init, fun c hc hp => ?_⟩
  obtain ⟨b₀, v₀, hb₀, ho₀, hh₀⟩ := h c hc hp
  have hx : ∃ v, P c v := ⟨v₀, b₀, hb₀, ho₀, hh₀⟩
  obtain ⟨b, hb, ho, hh⟩ := Classical.choose_spec hx
  refine ⟨b, Classical.choose hx, hb, ho, hh, ?_⟩
  show setP a.fn _ Temps.init (pT a.fn c) = _
  rw [setP_pT hc]
  simp only [hx, ↓reduceDIte]

/-- A record for a callee entered by a step, meeting `EntryP`, given its
parameter candidates' instances' facts when it runs the rewrite. -/
theorem entry_rec {m : Mem} {a : Cfg.Act}
    (h : En a.unit a.fn = true → ∀ c ∈ (selection a.fn).cands, c.par = true → ∃ b v, a.slots c.slot = some b ∧
      LiveObj m b ∧ SlotHolds m b c.ty v) :
    ∃ ρ, EntryP m a ⟨(a.fn.entry, 0), En a.unit a.fn, ρ⟩ := by
  cases hE : En a.unit a.fn with
  | false => exact ⟨Temps.init, fun h => by simp at h⟩
  | true =>
    obtain ⟨ρ, hρ⟩ := entry_temps (h hE)
    exact ⟨ρ, fun _ => hρ⟩

theorem trk_push {ins : Inst} {body body' : List Inst} {term term' : Term} {a a' : Cfg.Act}
    {stk stk' : List Cfg.Frame} {m m' : Mem} {t : Trk} {tr : List Trk} (hlen : stk'.length ≠ stk.length)
    (hP : En a'.unit a'.fn = true → ∀ c ∈ (selection a'.fn).cands, c.par = true → ∃ b v, a'.slots c.slot = some b ∧
      LiveObj m' b ∧ SlotHolds m' b c.ty v) :
    ∃ ts', TrkStep En gs (.run (ins :: body) term a stk m) (t :: tr) (.run body' term' a' stk' m') ts' := by
  obtain ⟨⟨l, i⟩, rw, ρ⟩ := t
  obtain ⟨ρ', hρ'⟩ := entry_rec hP
  refine ⟨⟨(a'.fn.entry, 0), En a'.unit a'.fn, ρ'⟩ :: ⟨(l, i), rw, ρ⟩ :: tr, ?_, ?_⟩
  · simp [Ssa.adv, hlen]
  · simp only [TrkTemps, hlen, ite_false]
    exact ⟨⟨_, rfl, rfl, fun _ _ => rfl⟩, by trivial, hρ'⟩

theorem trk_jump {e : Edge} {body' : List Inst} {term' : Term} {a a' : Cfg.Act} {stk stk' : List Cfg.Frame}
    {m m' : Mem} {t : Trk} {tr : List Trk} :
    ∃ ts', TrkStep En gs (.run [] (.jump e) a stk m) (t :: tr) (.run body' term' a' stk' m') ts' :=
  ⟨⟨(e.target, 0), t.rw, t.temps⟩ :: tr, by simp [Ssa.adv], by simp [TrkTemps, PromAgree]⟩

theorem trk_branch {w : Bits} {sg : Bool} {c : Expr (.int w sg)} {et ef : Edge} {body' : List Inst} {term' : Term}
    {a a' : Cfg.Act} {stk stk' : List Cfg.Frame} {m m' : Mem} {t : Trk} {tr : List Trk} {v : Val} {b : Bool}
    (hv : instrSem.eval (a.ctx gs) a.temps c = some v) (htr : C.truth m v = some b) :
    ∃ ts', TrkStep En gs (.run [] (.branch c et ef) a stk m) (t :: tr) (.run body' term' a' stk' m') ts' :=
  ⟨⟨((if b then et else ef).target, 0), t.rw, t.temps⟩ :: tr, by simp [Ssa.adv, hv, htr],
    by simp [TrkTemps, PromAgree]⟩

theorem trk_callIn {stk stk' : List Cfg.Frame} {m m' : Mem} {body' : List Inst} {term' : Term} {a' : Cfg.Act}
    {ts : List Trk} (hlen : stk'.length = stk.length)
    (hP : En a'.unit a'.fn = true → ∀ c ∈ (selection a'.fn).cands, c.par = true → ∃ b v, a'.slots c.slot = some b ∧
      LiveObj m' b ∧ SlotHolds m' b c.ty v) :
    ∃ ts', TrkStep En gs (.wait stk m) ts (.run body' term' a' stk' m') ts' := by
  obtain ⟨ρ', hρ'⟩ := entry_rec hP
  refine ⟨⟨(a'.fn.entry, 0), En a'.unit a'.fn, ρ'⟩ :: ts, ?_, ?_⟩
  · simp [Ssa.adv, hlen]
  · simp only [TrkTemps, hlen, ite_true]
    exact ⟨_, rfl, rfl, hρ'⟩

/-- **Every step has a tracking** (`TrkStep`), given that the records
are as many as the activations and `hEn` (a callee's SSA form, for a
parameter candidate's entry facts, `entry_par`): the tracking constrains nothing
the execution chooses (`trkStar_of_star` for a whole execution). -/
theorem trk_total (hEn : ∀ u sym f, Cfg.funcIn gs u sym = some f → En u f = true → SsaIntF f) {E : EnvSpec}
    {log : List Event} {s s' : Cfg.State} {l : Option Event}
    (hs : Cfg.Step instrSem gs E log s l s') {ts : List Trk} (hl : (codesOf s).length = ts.length) :
    ∃ ts', TrkStep En gs s ts s' ts' := by
  cases hs with
  | op => exact trk_same rfl hl
  | vol => exact trk_same (Proof.Ssa.length_recordEv _ _) hl
  | atomVol => exact trk_same (Proof.Ssa.length_recordEv _ _) hl
  | alloc => exact trk_same rfl hl
  | free => exact trk_same rfl hl
  | dynAlloc => exact trk_same rfl hl
  | alloca => exact trk_same rfl hl
  | call hc =>
    cases ts with
    | nil => simp [codesOf] at hl
    | cons t tr =>
      obtain ⟨⟨l, i⟩, rw, ρ⟩ := t
      cases hc with
      | internal _ _ _ _ _ _ hf _ hvs hB hV _ =>
        refine trk_push (by simp) fun hE c hc hp => ?_
        obtain ⟨b, v, hb, ho, hh⟩ := entry_par (hEn _ _ _ hf hE).ok hB
          (fun v hv => hvs v (Priv.slotArgs_mem (Priv.namedArgs_mem hv))) hc hp
        have hlt : b < _ := (Priv.bindParams_slots hB).2 _ b hb |>.elim (fun h => by cases h) (·.2.2)
        have hk := Keep.vaEntry hV hlt
        exact ⟨b, v, hb, liveObj_keep hk ho, slotHolds_keep hk hh⟩
      | external => exact ⟨⟨(l, i), rw, ρ⟩ :: tr, by simp [Ssa.adv], by simp [TrkTemps, PromAgree]⟩
      | placeRefused => exact ⟨[], by simp [Ssa.adv], by simp [TrkTemps]⟩
  | callMem hc =>
    cases ts with
    | nil => simp [codesOf] at hl
    | cons t tr =>
      obtain ⟨⟨l, i⟩, rw, ρ⟩ := t
      cases hc with
      | internal _ _ _ _ _ _ hf _ _ hvs _ _ hB _ =>
        refine trk_push (by simp) fun hE c hc hp => ?_
        refine entry_par (hEn _ _ _ hf hE).ok hB (fun v hv => ?_) hc hp
        rcases List.mem_cons.mp (Priv.slotArgs_mem hv) with rfl | hv
        · simp [Val.Indet]
        · exact hvs v hv
      | external => exact ⟨⟨(l, i), rw, ρ⟩ :: tr, by simp [Ssa.adv], by simp [TrkTemps, PromAgree]⟩
      | placeRefused => exact ⟨[], by simp [Ssa.adv], by simp [TrkTemps]⟩
      | placeMemRefused => exact ⟨[], by simp [Ssa.adv], by simp [TrkTemps]⟩
  | endFull => exact trk_same rfl hl
  | jump =>
    cases ts with
    | nil => simp [codesOf] at hl
    | cons t tr => exact trk_jump
  | branch hv htr =>
    cases ts with
    | nil => simp [codesOf] at hl
    | cons t tr => exact trk_branch hv htr
  | retInternal =>
    cases ts with
    | nil => simp [codesOf] at hl
    | cons t₀ ts =>
      cases ts with
      | nil => simp [codesOf] at hl
      | cons t tr =>
        obtain ⟨⟨l, i⟩, rw, ρ⟩ := t
        exact ⟨⟨(l, i + 1), rw, ρ⟩ :: tr, by simp [Ssa.adv], by simp [TrkTemps, PromAgree]⟩
  | retOut =>
    cases ts with
    | nil => simp [codesOf] at hl
    | cons t tr => exact ⟨tr, by simp [Ssa.adv], by simp [TrkTemps]⟩
  | extRet =>
    cases ts with
    | nil => simp [codesOf] at hl
    | cons t tr =>
      obtain ⟨⟨l, i⟩, rw, ρ⟩ := t
      refine ⟨⟨(l, i + 1), rw, ρ⟩ :: tr, ?_, ?_⟩
      · simp [Ssa.adv]
      · simp only [TrkTemps, List.length_cons, Nat.ne_of_lt (Nat.lt_succ_self _), ite_false]
        exact ⟨_, _, _, rfl, rfl, rfl, fun _ _ => rfl⟩
  | callIn _ ht _ hO hB _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hf, _⟩ := ht
    exact trk_callIn (Proof.Ssa.length_recordEv _ _) fun hE c hc hp =>
      entry_par (hEn _ _ _ hf hE).ok hB (fun v hv => Proof.Opt.ofAbiList_not_indet hO v (Priv.slotArgs_mem hv)) hc hp
  | envIdle => exact ⟨ts, by simp [Ssa.adv], by simp [TrkTemps]⟩
  | envStep => exact ⟨ts, by simp [Ssa.adv], by simp [TrkTemps]⟩
  | _ => exact ⟨[], by simp [Ssa.adv], by simp [TrkTemps]⟩

/-- **Every execution from a state with the invariant is tracked**:
from a state with `Promote.Inv`, `Prune.Inv` and `LO`, under `SymBelow`
(`hS`) and SSA form of the selected input functions (`hEn`)
(`trk_total` at each step, `inv_step` carrying the invariant and so the
records' number). The records are existential: this is non-vacuity, not
`Promote.trk_target`. -/
theorem trkStar_of_star (hS : SymBelow gs n₀) (hEn : ∀ u sym f, Cfg.funcIn gs u sym = some f → En u f = true → SsaIntF f) {E : EnvSpec}
    {c c' : Cfg.State × List Event} {tr : List Event} (h : Sem.Star (Cfg.lts gs E) c tr c')
    (hc : Prune.Inv c.1) (hL : Bridge.LiveOwner.LO c.1) {ts : List Trk} (hI : Inv En n₀ c.1 ts) :
    ∃ ts', TrkStar En gs E c ts c' ts' := by
  induction h generalizing ts with
  | refl => exact ⟨ts, .refl⟩
  | step h₁ _ ih =>
    obtain ⟨ts₁, hT⟩ := trk_total (En := En) hEn h₁.1 hI.flow_sound.1
    have hL' := Bridge.LiveOwner.lo_step h₁.1 hL
    obtain ⟨ts', h'⟩ := ih (Prune.step_inv hc h₁.1) hL' (inv_step hS hEn h₁.1 hc hL' hI hT)
    exact ⟨ts', .step h₁ hT h'⟩

end

end VerifiedCC.Proof.Opt.Promote
