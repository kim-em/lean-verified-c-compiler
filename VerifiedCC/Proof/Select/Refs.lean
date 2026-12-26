/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.BitField

/-!
# The slots and symbols selected code names

A tile names only slots and symbols its source expression or instruction
names, and contains no call (`selExpr_in`, `tileInstr_in`, `selArgs_in`):
the holes' tiles by induction on the size, the rule's code by its
`Rule.refs_ok` (its slots and symbols are the match's, which are the
source's: `matchE_in`, `matchI_in`) and its type (`Mx.Straight`).
`Select.ok` (`Ok.lean`) takes the slots, emission's totality
(`Proof/Emit/TotalSource.lean`) the symbols.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR Rules

/-! ### The slots and symbols of `Cfg` syntax -/

/-- The slots an expression names. -/
def exprSlots : {t : Sty} → Expr t → List SlotId
  | _, .temp _ | _, .const _ | _, .sym _ | _, .null => []
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b => exprSlots a ++ exprSlots b
  | _, .un _ a | _, .lnot a | _, .conv a => exprSlots a
  | _, .slot s => [s]
  | _, .fconst _ => []
  | _, .fcmp _ a b => exprSlots a ++ exprSlots b
  | _, .fneg a | _, .ftruth a | _, .itof a | _, .ftoi a => exprSlots a

def argsSlots : List AExpr → List SlotId
  | [] => []
  | ⟨_, e⟩ :: es => exprSlots e ++ argsSlots es

def instrSlots : IR.Instr → List SlotId
  | .set _ e | .load _ e _ _ | .ptrToInt _ e | .intToPtr _ e | .ptrTruth _ e => exprSlots e
  | .store p v _ | .init p v _ => exprSlots p ++ exprSlots v
  | .ptrAdd _ p k _ _ => exprSlots p ++ exprSlots k
  | .ptrCmp _ _ p q | .ptrDiff _ p q _ | .copy p q _ _ => exprSlots p ++ exprSlots q
  | .call _ (.direct _) _ args => argsSlots args
  | .call _ (.indirect p) _ args => exprSlots p ++ argsSlots args
  | .farith _ _ a b => exprSlots a ++ exprSlots b
  | .fconv _ a => exprSlots a
  | .vload _ p _ _ => exprSlots p
  | .vstore p v _ => exprSlots p ++ exprSlots v
  | .ptrAddDyn _ p k _ st => exprSlots p ++ exprSlots k ++ exprSlots st
  | .ptrDiffDyn _ p q st => exprSlots p ++ exprSlots q ++ exprSlots st
  | .aload _ p _ _ _ => exprSlots p
  | .astore p v _ _ | .armw _ _ p v _ _ _ => exprSlots p ++ exprSlots v
  | .afence _ | .asfence _ => []
  | .vaStart p | .vaEnd p | .vaArg _ p _ => exprSlots p
  | .vaCopy p q => exprSlots p ++ exprSlots q
  | .bfload _ p _ _ => exprSlots p
  | .bfstore p v _ _ _ => exprSlots p ++ exprSlots v

/-- The symbols an expression names. -/
def exprSyms : {t : Sty} → Expr t → List SymRef
  | _, .temp _ | _, .const _ | _, .slot _ | _, .null => []
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b => exprSyms a ++ exprSyms b
  | _, .un _ a | _, .lnot a | _, .conv a => exprSyms a
  | _, .sym g => [g]
  | _, .fconst _ => []
  | _, .fcmp _ a b => exprSyms a ++ exprSyms b
  | _, .fneg a | _, .ftruth a | _, .itof a | _, .ftoi a => exprSyms a

/-- The symbols the operands of a straight-line instruction name. -/
def instrSymsIR : IR.Instr → List SymRef
  | .set _ e | .load _ e _ _ | .ptrToInt _ e | .intToPtr _ e | .ptrTruth _ e => exprSyms e
  | .store p v _ | .init p v _ => exprSyms p ++ exprSyms v
  | .ptrAdd _ p k _ _ => exprSyms p ++ exprSyms k
  | .ptrCmp _ _ p q | .ptrDiff _ p q _ | .copy p q _ _ => exprSyms p ++ exprSyms q
  | .farith _ _ a b => exprSyms a ++ exprSyms b
  | .fconv _ a => exprSyms a
  | .vload _ p _ _ => exprSyms p
  | .vstore p v _ => exprSyms p ++ exprSyms v
  | .ptrAddDyn _ p k _ st => exprSyms p ++ exprSyms k ++ exprSyms st
  | .ptrDiffDyn _ p q st => exprSyms p ++ exprSyms q ++ exprSyms st
  | .aload _ p _ _ _ => exprSyms p
  | .astore p v _ _ | .armw _ _ p v _ _ _ => exprSyms p ++ exprSyms v
  | .afence _ | .asfence _ => []
  | .vaStart p | .vaEnd p | .vaArg _ p _ => exprSyms p
  | .vaCopy p q => exprSyms p ++ exprSyms q
  | .bfload _ p _ _ => exprSyms p
  | .bfstore p v _ _ _ => exprSyms p ++ exprSyms v
  | .call .. => []

/-! ### Code naming slots and symbols of given sets -/

section
variable {S : SlotId → Prop} {G : SymRef → Prop}

/-- Straight-line code naming only slots in `S` and symbols in `G`. -/
def CodeIn (S : SlotId → Prop) (G : SymRef → Prop) (is : List Mx.Instr) : Prop :=
  ∀ i ∈ is, i.straight = true ∧ (∀ s ∈ i.slots, S s) ∧ (∀ g ∈ i.refSyms, G g)

theorem CodeIn.nil : CodeIn S G [] := fun _ h => nomatch h

theorem CodeIn.append {a b : List Mx.Instr} (ha : CodeIn S G a) (hb : CodeIn S G b) : CodeIn S G (a ++ b) := by
  intro i h; rcases List.mem_append.1 h with h | h
  · exact ha i h
  · exact hb i h

/-- An expression naming only slots in `S` and symbols in `G`. -/
def ExprIn (S : SlotId → Prop) (G : SymRef → Prop) {t : Sty} (e : Expr t) : Prop :=
  (∀ s ∈ exprSlots e, S s) ∧ (∀ g ∈ exprSyms e, G g)

theorem ExprIn.two {t₁ t₂ : Sty} {a : Expr t₁} {b : Expr t₂} {sl : List SlotId} {sy : List SymRef}
    (hs : sl = exprSlots a ++ exprSlots b) (hy : sy = exprSyms a ++ exprSyms b)
    (h : (∀ s ∈ sl, S s) ∧ (∀ g ∈ sy, G g)) : ExprIn S G a ∧ ExprIn S G b := by
  subst hs hy
  simp only [List.mem_append] at h
  exact ⟨⟨fun s hs => h.1 s (.inl hs), fun g hg => h.2 g (.inl hg)⟩,
    ⟨fun s hs => h.1 s (.inr hs), fun g hg => h.2 g (.inr hg)⟩⟩

/-- A binding naming only slots in `S` and symbols in `G`. -/
def _root_.VerifiedCC.Backend.X64.Rules.Bound.In (S : SlotId → Prop) (G : SymRef → Prop) : Bound → Prop
  | .expr _ e _ => ExprIn S G e
  | .addr p => ExprIn S G p
  | _ => True

def _root_.VerifiedCC.Backend.X64.Rules.MetaV.In (S : SlotId → Prop) (G : SymRef → Prop) : MetaV → Prop
  | .slot s => S s
  | .sym g => G g
  | _ => True

/-- A match naming only slots in `S` and symbols in `G`. -/
def MatchIn (S : SlotId → Prop) (G : SymRef → Prop) (m : Match) : Prop :=
  (∀ b ∈ m.holes, b.In S G) ∧ ∀ v ∈ m.metas, v.In S G

theorem MatchIn.append {m₁ m₂ : Match} (h₁ : MatchIn S G m₁) (h₂ : MatchIn S G m₂) : MatchIn S G (m₁ ++ m₂) := by
  refine ⟨fun b hb => ?_, fun v hv => ?_⟩
  · simp only [Match.append_holes, List.mem_append] at hb; exact hb.elim (h₁.1 b) (h₂.1 b)
  · simp only [Match.append_metas, List.mem_append] at hv; exact hv.elim (h₁.2 v) (h₂.2 v)

theorem MatchIn.slots {m : Match} (h : MatchIn S G m) : ∀ s ∈ m.slots, S s := by
  intro s hs
  simp only [Match.slots, List.mem_append, List.mem_flatMap] at hs
  rcases hs with ⟨v, hv, hs⟩ | ⟨b, hb, hs⟩
  · have := h.2 v hv
    cases v <;> simp only [MetaV.slots, List.mem_singleton, List.not_mem_nil] at hs
    subst hs; exact this
  · have := h.1 b hb
    cases b with
    | addr p =>
      cases p <;> simp only [Bound.slots, List.mem_singleton, List.not_mem_nil] at hs
      subst hs; exact this.1 _ (by simp [exprSlots])
    | _ => simp [Bound.slots] at hs

theorem MatchIn.syms {m : Match} (h : MatchIn S G m) : ∀ g ∈ m.syms, G g := by
  intro g hg
  simp only [Match.syms, List.mem_append, List.mem_flatMap] at hg
  rcases hg with ⟨v, hv, hg⟩ | ⟨b, hb, hg⟩
  · have := h.2 v hv
    cases v <;> simp only [MetaV.syms, List.mem_singleton, List.not_mem_nil] at hg
    subst hg; exact this
  · have := h.1 b hb
    cases b with
    | addr p =>
      cases p <;> simp only [Bound.syms, List.mem_singleton, List.not_mem_nil] at hg
      subst hg; exact this.2 _ (by simp [exprSyms])
    | _ => simp [Bound.syms] at hg

theorem MatchIn.meta {ms : List MetaV} {m : Match} (hm : ∀ v ∈ ms, v.In S G) (h : MatchIn S G m) :
    MatchIn S G (⟨[], ms⟩ ++ m) :=
  MatchIn.append ⟨(fun _ h => nomatch h), hm⟩ h

/-- A match names only what the matched expression names. -/
theorem matchAt_in : ∀ (p : Pat) (t : Sty) (e : Expr t) (m : Match), p.matchAt t e = some m →
    ExprIn S G e → MatchIn S G m := by
  intro p
  induction p with
  | expr | reg =>
    intro t e m h he; simp only [Pat.matchAt, Option.some.injEq] at h; subst h
    exact ⟨fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact he, (fun _ h => nomatch h)⟩
  | addr =>
    intro t e m h he
    cases t with
    | ptr =>
      simp only [Pat.matchAt, Option.some.injEq] at h; subst h
      exact ⟨fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact he, (fun _ h => nomatch h)⟩
    | int | flt => cases e <;> simp [Pat.matchAt] at h
  | temp t' | const _ _ =>
    intro t e m h he
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      exact ⟨fun b hb => by simp only [List.mem_singleton] at hb; subst hb; trivial, (fun _ h => nomatch h)⟩
    · cases h
  | bin _ _ _ pa pb iha ihb | cmp _ _ _ pa pb iha ihb | shift _ _ _ _ _ pa pb iha ihb
  | fcmp _ _ pa pb iha ihb =>
    intro t e m h he
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [both_eq_some] at h
      obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := h
      obtain ⟨ha, hb⟩ := ExprIn.two rfl rfl he
      exact (iha _ _ _ h₁ ha).append (ihb _ _ _ h₂ hb)
    · cases h
  | un _ _ _ pa ih | lnot _ _ pa ih | conv _ _ _ _ pa ih | fneg _ pa ih | ftruth _ pa ih | itof _ _ _ pa ih
  | ftoi _ _ _ pa ih =>
    intro t e m h he
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · exact ih _ _ _ h he
    · cases h
  | fconst _ =>
    intro t e m h he
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      exact ⟨(fun _ h => nomatch h), fun v hv => by simp only [List.mem_singleton] at hv; subst hv; trivial⟩
    · cases h
  | sym | slot | null =>
    intro t e m h he
    cases e <;> simp only [Pat.matchAt, reduceCtorEq, Option.some.injEq] at h
    all_goals subst h
    all_goals refine ⟨(fun _ h => nomatch h), fun v hv => ?_⟩
    all_goals simp only [List.mem_singleton, List.not_mem_nil] at hv
    all_goals subst hv
    all_goals first | exact he.2 _ (by simp [exprSyms]) | exact he.1 _ (by simp [exprSlots])
  | set | load | store | init | ptrAdd | ptrCmp | ptrDiff | ptrToInt | intToPtr | ptrTruth | copy | farith | fconv =>
    intro t e m h; cases e <;> simp [Pat.matchAt] at h

theorem matchE_in {p : Pat} {t : Sty} {e : Expr t} {m : Match} (h : p.matchE e = some m) (he : ExprIn S G e) :
    MatchIn S G m :=
  matchAt_in p t e m h he

/-- An instruction naming only slots in `S` and symbols in `G`. -/
def InstrIn (S : SlotId → Prop) (G : SymRef → Prop) (i : IR.Instr) : Prop :=
  (∀ s ∈ instrSlots i, S s) ∧ (∀ g ∈ instrSymsIR i, G g)

/-- A match names only what the matched instruction names. -/
theorem matchI_in {p : Pat} {i : IR.Instr} {m : Match} (h : p.matchI i = some m) (hi : InstrIn S G i) :
    MatchIn S G m := by
  cases p <;> cases i <;> simp only [Pat.matchI, reduceCtorEq] at h
  all_goals (try (split at h <;> try contradiction))
  all_goals (try simp only [withMeta_eq_some, both_eq_some] at h)
  all_goals first
    | exact matchE_in h hi
    | (obtain ⟨m₁, h₁, rfl⟩ := h
       exact MatchIn.meta (by simp [MetaV.In]) (matchE_in h₁ hi))
    | (obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := h
       obtain ⟨ha, hb⟩ := ExprIn.two rfl rfl hi
       exact (matchE_in h₁ ha).append (matchE_in h₂ hb))
    | (obtain ⟨m', ⟨m₁, h₁, m₂, h₂, rfl⟩, rfl⟩ := h
       obtain ⟨ha, hb⟩ := ExprIn.two rfl rfl hi
       exact MatchIn.meta (by simp [MetaV.In]) ((matchE_in h₁ ha).append (matchE_in h₂ hb)))

/-! ### Tiles -/

theorem toReg_in {x : Tile} {k : Nat} (h : CodeIn S G x.1) (hr : ResOK k x.2.1) : CodeIn S G (toReg x).1 := by
  obtain ⟨is, o, k'⟩ := x
  cases o with
  | reg r => exact h
  | imm v =>
    refine h.append fun i hi => ?_
    simp only [List.mem_singleton] at hi; subst hi
    exact ⟨rfl, by simp [Mx.Instr.slots, Mx.Opnd.slots], by simp [Mx.Instr.refSyms, Mx.Opnd.refSyms]⟩
  | mem => exact hr.elim

/-- A hole's tile names only what the hole names. -/
theorem tileHole_in (T : ETiler) (b : Bound)
    (hT : ∀ t (e : Expr t) k, sizeOf e ≤ b.size → ExprIn S G e → CodeIn S G (T t e k).1 ∧ ResOK (T t e k).2.2 (T t e k).2.1)
    (hb : b.In S G) (k : Nat) : CodeIn S G (tileHole T b k).1 := by
  cases b with
  | expr t e r =>
    obtain ⟨h1, h2⟩ := hT t e k (Nat.le_refl _) hb
    cases r
    · exact h1
    · exact toReg_in h1 h2
  | addr p =>
    cases p with
    | sym g => exact CodeIn.nil
    | slot s => exact CodeIn.nil
    | _ =>
      obtain ⟨h1, h2⟩ := hT _ _ k (Nat.le_refl _) hb
      exact toReg_in h1 h2
  | temp => exact CodeIn.nil
  | const => exact CodeIn.nil

theorem tileHoles_in (T : ETiler) :
    ∀ (l : List Bound), (∀ b ∈ l, ∀ t (e : Expr t) k, sizeOf e ≤ b.size → ExprIn S G e →
      CodeIn S G (T t e k).1 ∧ ResOK (T t e k).2.2 (T t e k).2.1) → (∀ b ∈ l, b.In S G) → ∀ k,
      CodeIn S G (tileHoles T l k).1
  | [], _, _, _ => CodeIn.nil
  | b :: l, hT, hb, k => by
    rw [tileHoles_cons]
    exact (tileHole_in T b (hT b (List.mem_cons_self ..)) (hb b (List.mem_cons_self ..)) k).append
      (tileHoles_in T l (fun b' h => hT b' (List.mem_cons_of_mem _ h)) (fun b' h => hb b' (List.mem_cons_of_mem _ h)) _)

/-- A rule's code names only what its match names, and has no call. -/
theorem code_in (r : Rule) {m : Match} (hb : r.pat.Binds m) (hm : MatchIn S G m) {k : Nat} {os : Operands}
    (hs : Shaped m k os) (d : Dest) : CodeIn S G ((r.code m os d k).1.map (·.val)) := by
  obtain ⟨hsl, hsy⟩ := r.refs_ok m hb k os hs d
  intro i hi
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hi
  refine ⟨c.property, fun s hs' => hm.slots s (hsl s ?_), fun g hg => hm.syms g (hsy g ?_)⟩
  · exact List.mem_flatMap.2 ⟨c, hc, hs'⟩
  · exact List.mem_flatMap.2 ⟨c, hc, hg⟩

/-- An expression's tile names only what the expression names, and has no call. -/
theorem selExpr_in_lt (opt : List Rule) : ∀ (n : Nat) {t : Sty} (e : Expr t), sizeOf e < n → ∀ k,
    ExprIn S G e → CodeIn S G (selExpr opt e k).1
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, t, e, hn, k, he => by
    obtain ⟨s, hsig⟩ := sigOf_expr_table e
    rw [selExpr_eq (hs := hsig)]
    dsimp only
    generalize pick opt e s hsig = p
    have hme := matchE_in (matchTop_matchE p.hmatch) he
    have hholes := tileHoles_in (ET opt) p.m.holes (fun b hb t' e' k' he' hi =>
      ⟨selExpr_in_lt opt n e' (by have := Pick.hole_lt p hb he'; omega) k' hi,
        (selExpr_shape opt (n + 1) e' (by have := Pick.hole_lt p hb he'; omega) k').1⟩) hme.1 k
    have hshape := tileHoles_shape (ET opt) p.m.holes (fun b hb t' e' k' he' =>
      selExpr_shape opt (n + 1) e' (by have := Pick.hole_lt p hb he'; omega) k') k
    obtain ⟨⟨ih, os, k₁⟩, hx⟩ : ∃ x, tileHoles (ET opt) p.m.holes k = x := ⟨_, rfl⟩
    rw [hx] at hholes hshape ⊢
    exact hholes.append (code_in p.rule (matchE_binds (matchTop_matchE p.hmatch)) hme hshape.1 .none)

theorem selExpr_in (opt : List Rule) {t : Sty} (e : Expr t) (k : Nat) (he : ExprIn S G e) :
    CodeIn S G (selExpr opt e k).1 :=
  selExpr_in_lt opt _ e (Nat.lt_succ_self _) k he

theorem selExpr_resOK (opt : List Rule) {t : Sty} (e : Expr t) (k : Nat) :
    ResOK (selExpr opt e k).2.2 (selExpr opt e k).2.1 :=
  (selExpr_shape opt _ e (Nat.lt_succ_self _) k).1

theorem toReg_selExpr_in (opt : List Rule) {t : Sty} (e : Expr t) (k : Nat) (he : ExprIn S G e) :
    CodeIn S G (toReg (ET opt t e k)).1 :=
  toReg_in (selExpr_in opt e k he) (selExpr_resOK opt e k)

/-- The arguments' tiles name only what the arguments name. -/
theorem selArgs_in (opt : List Rule) : ∀ (es : List AExpr) (k : Nat), (∀ a ∈ es, ExprIn S G a.2) →
    CodeIn S G (selArgs (ET opt) es k).1
  | [], _, _ => CodeIn.nil
  | ⟨t, e⟩ :: es, k, h => by
    simp only [selArgs]
    exact (toReg_selExpr_in opt e k (h _ (List.mem_cons_self ..))).append
      (selArgs_in opt es _ fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- A pointer as an address (`selAddr`, a volatile access's): its code
and the address name only what the pointer names. -/
theorem selAddr_in (opt : List Rule) (p : Expr .ptr) (k : Nat) (he : ExprIn S G p) :
    CodeIn S G (selAddr (ET opt) p k).1 ∧ (∀ s ∈ (selAddr (ET opt) p k).2.1.slots, S s) ∧
      (∀ g ∈ (selAddr (ET opt) p k).2.1.refSyms, G g) := by
  unfold selAddr
  split
  · exact ⟨CodeIn.nil, by simp [Mx.Addr.slots], fun g hg => he.2 g (by simpa [Mx.Addr.refSyms, exprSyms] using hg)⟩
  · exact ⟨CodeIn.nil, fun s hs => he.1 s (by simpa [Mx.Addr.slots, exprSlots] using hs), by simp [Mx.Addr.refSyms]⟩
  · exact ⟨toReg_selExpr_in opt _ k he, by simp [Mx.Addr.slots], by simp [Mx.Addr.refSyms]⟩

/-- A straight-line instruction's tile names only what the instruction
names, and has no call. -/
theorem tileInstr_in (opt : List Rule) (i : IR.Instr) (hi : InstrIn S G i) (k : Nat) :
    CodeIn S G (tileInstr opt i k).1 := by
  unfold tileInstr
  split
  · rename_i s hsig
    dsimp only
    generalize ipick opt i s hsig = p
    have hm := matchI_in p.hmatch hi
    have hholes := tileHoles_in (ET opt) p.m.holes (fun _ _ _ e k _ hi =>
      ⟨selExpr_in opt e k hi, selExpr_resOK opt e k⟩) hm.1 k
    have hshape := tileHoles_shape (ET opt) p.m.holes (fun _ _ _ e k _ =>
      selExpr_shape opt _ e (Nat.lt_succ_self _) k) k
    obtain ⟨⟨ih, os, k₁⟩, hx⟩ : ∃ x, tileHoles (ET opt) p.m.holes k = x := ⟨_, rfl⟩
    rw [hx] at hholes hshape ⊢
    exact hholes.append (code_in p.rule (matchI_binds p.hmatch) hm hshape.1 _)
  · exact CodeIn.nil

end

end VerifiedCC.Backend.X64.Select
