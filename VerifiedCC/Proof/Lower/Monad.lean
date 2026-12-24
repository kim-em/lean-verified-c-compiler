/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Lower

/-!
# Reasoning about the lowering monad

`Succ x P`: the lowering action `x` succeeds from every state, with a
result satisfying `P`. The lowering's internal errors (`Lower.fail`) are
the only way it fails, so totality is `Succ` of each part.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Lower

open VerifiedCC.Compile VerifiedCC.Compile.Lower

/-- A statement the lowering of an expression may emit: it passes
`Stmt.check` at every result type and depth (it has no `exit` or
`return`, and its calls agree with their signatures), and it has no
`scope`, no jump or label, and no dynamic statement. -/
def StOk (st : IR.Lc.Stmt) : Prop :=
  (∀ r d, st.check r d = true) ∧ st.binders = [] ∧ st.jumpFree = true ∧ st.isStatic = true

theorem jumpFree_labels : ∀ {st : IR.Lc.Stmt}, st.jumpFree = true → st.labels = []
  | .skip, _ | .instr _, _ | .exit _, _ | .ret _, _ | .trap, _ | .dynAlloc .., _ | .dynFree _, _ | .alloca .., _
  | .callMem .., _ | .endFull, _ | .dynExit .., _ => rfl
  | .seq a b, h | .ite _ a b, h => by
    simp only [IR.Lc.Stmt.jumpFree, Bool.and_eq_true] at h
    simp [IR.Lc.Stmt.labels, jumpFree_labels h.1, jumpFree_labels h.2]
  | .block b, h | .loop b, h | .scope _ b, h => by
    simp only [IR.Lc.Stmt.jumpFree] at h; simp [IR.Lc.Stmt.labels, jumpFree_labels h]
  | .label .., h | .case .., h | .dflt .., h | .goto .., h | .switch .., h => by simp [IR.Lc.Stmt.jumpFree] at h

theorem jumpFree_gotosOk (B : IR.Lc.Stmt) : ∀ {S : List IR.SlotId} {st : IR.Lc.Stmt}, st.jumpFree = true →
    IR.Lc.Stmt.gotosOk B S st = true
  | _, .skip, _ | _, .instr _, _ | _, .exit _, _ | _, .ret _, _ | _, .trap, _ | _, .dynAlloc .., _ | _, .dynFree _, _
  | _, .alloca .., _ | _, .callMem .., _ | _, .endFull, _ => rfl
  | _, .seq a b, h | _, .ite _ a b, h => by
    simp only [IR.Lc.Stmt.jumpFree, Bool.and_eq_true] at h
    simp [IR.Lc.Stmt.gotosOk, jumpFree_gotosOk B h.1, jumpFree_gotosOk B h.2]
  | _, .block b, h | _, .loop b, h | _, .scope _ b, h | _, .dynExit _ b, h => by
    simp only [IR.Lc.Stmt.jumpFree] at h; simp [IR.Lc.Stmt.gotosOk, jumpFree_gotosOk B h]
  | _, .label .., h | _, .case .., h | _, .dflt .., h | _, .goto .., h | _, .switch .., h => by
    simp [IR.Lc.Stmt.jumpFree] at h

/-- The statement has no `goto`. -/
def gotoFree : IR.Lc.Stmt → Bool
  | .goto .. => false
  | .seq a b | .ite _ a b => gotoFree a && gotoFree b
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b | .dynExit _ b => gotoFree b
  | .skip | .instr _ | .exit _ | .ret _ | .trap | .dynAlloc .. | .dynFree _ | .alloca .. | .callMem .. | .endFull => true

/-- The ranges of the statement's `case` labels outside nested
`switch`es, in order (`Typed.caseRanges`). -/
def caseRangesLc : IR.Lc.Stmt → List (Int × Int)
  | .case _ lo hi b => (lo, hi) :: caseRangesLc b
  | .label _ b | .dflt _ b | .block b | .loop b | .scope _ b => caseRangesLc b
  | .seq a b | .ite _ a b => caseRangesLc a ++ caseRangesLc b
  | .switch .. | .goto .. | .skip | .instr _ | .exit _ | .ret _ | .trap | .dynAlloc .. | .dynFree _ | .dynExit ..
  | .alloca .. | .callMem .. | .endFull => []

theorem jumpFree_gotoFree : ∀ {st : IR.Lc.Stmt}, st.jumpFree = true → gotoFree st = true
  | .skip, _ | .instr _, _ | .exit _, _ | .ret _, _ | .trap, _ | .dynAlloc .., _ | .dynFree _, _ | .alloca .., _  | .callMem .., _  | .endFull, _ => rfl
  | .seq a b, h | .ite _ a b, h => by
    simp only [IR.Lc.Stmt.jumpFree, Bool.and_eq_true] at h
    simp [gotoFree, jumpFree_gotoFree h.1, jumpFree_gotoFree h.2]
  | .block b, h | .loop b, h | .scope _ b, h | .dynExit _ b, h => by
    simp only [IR.Lc.Stmt.jumpFree] at h; simp [gotoFree, jumpFree_gotoFree h]
  | .label .., h | .case .., h | .dflt .., h | .goto .., h | .switch .., h => by simp [IR.Lc.Stmt.jumpFree] at h

theorem jumpFree_caseRanges : ∀ {st : IR.Lc.Stmt}, st.jumpFree = true → caseRangesLc st = []
  | .skip, _ | .instr _, _ | .exit _, _ | .ret _, _ | .trap, _ | .dynAlloc .., _ | .dynFree _, _ | .alloca .., _
  | .callMem .., _ | .endFull, _ | .dynExit .., _ => rfl
  | .seq a b, h | .ite _ a b, h => by
    simp only [IR.Lc.Stmt.jumpFree, Bool.and_eq_true] at h
    simp [caseRangesLc, jumpFree_caseRanges h.1, jumpFree_caseRanges h.2]
  | .block b, h | .loop b, h | .scope _ b, h => by
    simp only [IR.Lc.Stmt.jumpFree] at h; simp [caseRangesLc, jumpFree_caseRanges h]
  | .label .., h | .case .., h | .dflt .., h | .goto .., h | .switch .., h => by simp [IR.Lc.Stmt.jumpFree] at h

theorem gotoFree_gotosOk (B : IR.Lc.Stmt) : ∀ {S : List IR.SlotId} {st : IR.Lc.Stmt}, gotoFree st = true →
    IR.Lc.Stmt.gotosOk B S st = true
  | _, .skip, _ | _, .instr _, _ | _, .exit _, _ | _, .ret _, _ | _, .trap, _ | _, .dynAlloc .., _ | _, .dynFree _, _
  | _, .alloca .., _ | _, .callMem .., _ | _, .endFull, _ => rfl
  | _, .seq a b, h | _, .ite _ a b, h => by
    simp only [gotoFree, Bool.and_eq_true] at h
    simp [IR.Lc.Stmt.gotosOk, gotoFree_gotosOk B h.1, gotoFree_gotosOk B h.2]
  | _, .block b, h | _, .loop b, h | _, .scope _ b, h | _, .label _ b, h | _, .case _ _ _ b, h
  | _, .dflt _ b, h | _, .switch _ b, h | _, .dynExit _ b, h => by
    simp only [gotoFree] at h; simp [IR.Lc.Stmt.gotosOk, gotoFree_gotosOk B h]
  | _, .goto .., h => by simp [gotoFree] at h

/-- A `case` label the body of a `switch` jumps to has a range of
`caseRangesLc`. -/
theorem mem_cands_caseRanges : ∀ {st : IR.Lc.Stmt} {c : List IR.Lc.PathFrame × IR.Lc.Stmt},
    c ∈ st.cands false → c.2.isCase = true → c.2.caseRange ∈ caseRangesLc st
  | .label _ t, c, h, hc | .dflt _ t, c, h, hc => by
    simp only [IR.Lc.Stmt.cands, List.mem_cons] at h
    rcases h with rfl | h
    · simp [IR.Lc.Stmt.isCase] at hc
    · simp only [caseRangesLc]; exact mem_cands_caseRanges (st := t) h hc
  | .case _ lo hi t, c, h, hc => by
    simp only [IR.Lc.Stmt.cands, List.mem_cons] at h
    rcases h with rfl | h
    · simp [IR.Lc.Stmt.caseRange, caseRangesLc]
    · exact List.mem_cons_of_mem _ (mem_cands_caseRanges (st := t) h hc)
  | .seq a b, c, h, hc => by
    simp only [IR.Lc.Stmt.cands, List.mem_append, List.mem_map] at h
    simp only [caseRangesLc, List.mem_append]
    rcases h with ⟨p, hp, rfl⟩ | h
    · exact .inl (mem_cands_caseRanges (st := a) (c := p) hp hc)
    · exact .inr (mem_cands_caseRanges (st := b) h hc)
  | .ite _ a b, c, h, hc => by
    simp only [IR.Lc.Stmt.cands, List.mem_append] at h
    simp only [caseRangesLc, List.mem_append]
    rcases h with h | h
    · exact .inl (mem_cands_caseRanges h hc)
    · exact .inr (mem_cands_caseRanges h hc)
  | .block t, c, h, hc | .loop t, c, h, hc | .scope _ t, c, h, hc => by
    simp only [IR.Lc.Stmt.cands, List.mem_map] at h
    obtain ⟨p, hp, rfl⟩ := h
    simp only [caseRangesLc]; exact mem_cands_caseRanges (st := t) hp hc
  | .switch .., _, h, _ => by simp [IR.Lc.Stmt.cands] at h
  | .skip, _, h, _ | .instr _, _, h, _ | .exit _, _, h, _ | .ret _, _, h, _ | .trap, _, h, _ | .goto .., _, h, _
  | .dynAlloc .., _, h, _ | .dynFree _, _, h, _ | .dynExit .., _, h, _ | .alloca .., _, h, _ => by
    simp [IR.Lc.Stmt.cands] at h

/-- Every statement emitted so far is `StOk`. -/
def OutOk (s : LState) : Prop := ∀ st ∈ s.out.toList, StOk st

/-- `x` succeeds from every state whose output is `OutOk`, keeping it
so, with a result satisfying `P`. -/
def Succ {α : Type} (x : LM α) (P : α → Prop) : Prop :=
  ∀ s, OutOk s → ∃ a s', x.run s = .ok (a, s') ∧ OutOk s' ∧ P a

variable {α β : Type}

theorem Succ.pure {a : α} {P : α → Prop} (h : P a) : Succ (Pure.pure a : LM α) P :=
  fun s hs => ⟨a, s, rfl, hs, h⟩

theorem Succ.mono {x : LM α} {P Q : α → Prop} (h : Succ x P) (hPQ : ∀ a, P a → Q a) : Succ x Q := by
  intro s hs; obtain ⟨a, s', h1, h0, h2⟩ := h s hs; exact ⟨a, s', h1, h0, hPQ a h2⟩

theorem Succ.bind {x : LM α} {f : α → LM β} {Q : α → Prop} {P : β → Prop} (hx : Succ x Q)
    (hf : ∀ a, Q a → Succ (f a) P) : Succ (x >>= f) P := by
  intro s hs
  obtain ⟨a, s', h1, h0, h2⟩ := hx s hs
  obtain ⟨b, s'', h3, h0', h4⟩ := hf a h2 s' h0
  refine ⟨b, s'', ?_, h0', h4⟩
  show (x.run s >>= fun p => (f p.1).run p.2) = _
  rw [h1]; exact h3

theorem Succ.map {x : LM α} {f : α → β} {Q : α → Prop} {P : β → Prop} (hx : Succ x Q)
    (hf : ∀ a, Q a → P (f a)) : Succ (f <$> x) P := by
  intro s hs
  obtain ⟨a, s', h1, h0, h2⟩ := hx s hs
  refine ⟨f a, s', ?_, h0, hf a h2⟩
  show (x.run s >>= fun p => Pure.pure (f p.1, p.2)) = _
  rw [h1]; rfl

theorem Succ.seqRight {x : LM α} {y : LM β} {Q : α → Prop} {P : β → Prop} (hx : Succ x Q) (hy : Succ y P) :
    Succ (x *> y) P := by
  intro s hs
  obtain ⟨a, s', h1, h0, -⟩ := hx s hs
  obtain ⟨b, s'', h3, h0', h4⟩ := hy s' h0
  refine ⟨b, s'', ?_, h0', h4⟩
  show (x.run s >>= fun p => y.run p.2) = _
  rw [h1]; exact h3


theorem succ_fresh (t : IR.Sty) : Succ (fresh t) (fun _ => True) := fun s hs => ⟨⟨s.next⟩, _, rfl, hs, trivial⟩

theorem succ_emit (st : IR.Lc.Stmt) (h : StOk st) : Succ (emit st) (fun _ => True) := fun s hs =>
  ⟨(), _, rfl, fun st' h' => by
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h'
    rcases h' with h' | rfl
    · exact hs st' h'
    · exact h, trivial⟩

theorem succ_emitI (i : IR.Instr) (h : i.sigOk = true := by rfl) : Succ (emitI i) (fun _ => True) :=
  succ_emit _ ⟨fun _ _ => h, rfl, rfl, rfl⟩

/-- A read through a non-volatile lvalue is a `load` (`loadI`). -/
theorem succ_loadI {t : IR.Sty} (x : IR.Temp t) (a : IR.Expr .ptr) (al : Nat) (k : IR.LoadKind) {q : LeanCFrontend.Ast.QualType}
    {rmw : Bool}
    (hv : q.quals.volatile = false) : Succ (loadI x a al k q rmw) (fun _ => True) := by
  unfold loadI ldInstr; simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact succ_emitI _

/-- A store through a non-volatile lvalue is a `store` (`storeI`). -/
theorem succ_storeI {es : Array LeanCFrontend.Ast.EnumInfo} {t : IR.Sty} (T : LeanCFrontend.Target) (a : IR.Expr .ptr) (v : IR.Expr t) (al : Nat) {q : LeanCFrontend.Ast.QualType}
    (hv : q.quals.volatile = false) : Succ (storeI T es a v al q) (fun _ => True) := by
  unfold storeI stInstr; simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact succ_emitI _

theorem succ_emitList : ∀ {sts : List IR.Lc.Stmt}, (∀ st ∈ sts, StOk st) → Succ (emitList sts) (fun _ => True)
  | [], _ => Succ.pure trivial
  | st :: sts, h => Succ.bind (succ_emit st (h st (by simp)))
      fun _ _ => succ_emitList fun st' h' => h st' (List.mem_cons_of_mem _ h')

theorem stOk_seqList : ∀ {l : List IR.Lc.Stmt}, (∀ st ∈ l, StOk st) → StOk (seqList l)
  | [], _ => ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
  | [st], h => h st (by simp)
  | st :: st' :: l, h => by
    have h1 := h st (by simp)
    have h2 := stOk_seqList (l := st' :: l) fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨fun r d => ?_, ?_, ?_, ?_⟩
    · show (st.check r d && (seqList (st' :: l)).check r d) = true
      rw [h1.1, h2.1]; rfl
    · show st.binders ++ (seqList (st' :: l)).binders = []
      rw [h1.2.1, h2.2.1]; rfl
    · show (st.jumpFree && (seqList (st' :: l)).jumpFree) = true
      rw [h1.2.2.1, h2.2.2.1]; rfl
    · show (st.isStatic && (seqList (st' :: l)).isStatic) = true
      rw [h1.2.2.2, h2.2.2.2]; rfl

theorem stOk_instr {i : IR.Instr} (h : i.sigOk = true := by rfl) : StOk (.instr i) := ⟨fun _ _ => h, rfl, rfl, rfl⟩

theorem stOk_ite {w s} {c : IR.Expr (.int w s)} {a b : IR.Lc.Stmt} (ha : StOk a) (hb : StOk b) : StOk (.ite c a b) :=
  ⟨fun r d => by show (a.check r d && b.check r d) = true; rw [ha.1, hb.1]; rfl,
   by show a.binders ++ b.binders = []; rw [ha.2.1, hb.2.1]; rfl,
   by show (a.jumpFree && b.jumpFree) = true; rw [ha.2.2.1, hb.2.2.1]; rfl,
   by show (a.isStatic && b.isStatic) = true; rw [ha.2.2.2, hb.2.2.2]; rfl⟩

/-- `sub x` succeeds if `x` does, and what `x` emits is `StOk`. -/
theorem succ_sub' {x : LM α} {P : α → Prop} (h : Succ x P) : Succ (sub x) (fun r => P r.2 ∧ StOk r.1) := by
  intro s hs
  obtain ⟨a, s2, h1, h0, h2⟩ := h { s with out := #[] } (by simp [OutOk])
  refine ⟨(seqList s2.out.toList, a), { s2 with out := s.out }, ?_, hs, h2, stOk_seqList h0⟩
  simp only [sub, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, Except.bind] at h1 ⊢
  simp only [Except.pure, h1]

theorem succ_sub {x : LM α} {P : α → Prop} (h : Succ x P) : Succ (sub x) (fun r => P r.2) :=
  Succ.mono (succ_sub' h) fun _ h => h.1

end VerifiedCC.Proof.Lower
