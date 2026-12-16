/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.PieTransfer.Basic

/-!
# Our data at a load bias (milestone 6)

`initMem_at`: the initial data of our units, which the check establishes
at the link addresses (`Link.InitMem` of the reader's view), is the
loader's memory at every bias (`Elf.dataByteAt`), given rule 2 of the
PIE check (`ImageCheck.relativeProblems`): the bytes of our pieces
outside address words are no bias relocation's, so they are the file's,
and the model's bytes for them (constants, label differences, PC-relative
words) do not move; an address word is exactly one bias relocation's
field, holding `β` plus its link-time value, which is the moved model's
value. `codeUnmapped_at`: the code stays unmapped as data. Nothing here
is trusted.
-/

namespace VerifiedCC.Target.PieTransfer

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck VerifiedCC.Target.ImageCheck

namespace Data

/-! ## Directives' extents -/

/-- `Piece.withAddrs` by structural recursion. -/
def wa : Nat → List SDir → List (Nat × SDir)
  | _, [] => []
  | a, d :: ds => (a, d) :: wa (a + d.size) ds

theorem fold_wa (ds : List SDir) (acc : List (Nat × SDir)) (a : Nat) :
    (ds.foldl (fun (acc : List (Nat × SDir) × Nat) d => (acc.1 ++ [(acc.2, d)], acc.2 + d.size)) (acc, a)).1 =
      acc ++ wa a ds := by
  induction ds generalizing acc a with
  | nil => simp [wa]
  | cons d ds ih => simp [wa, ih]

theorem withAddrs_eq (p : Piece) : p.withAddrs = wa p.base p.dirs := by
  unfold Piece.withAddrs; simpa using fold_wa p.dirs [] p.base

theorem wa_bounds : ∀ (ds : List SDir) (a : Nat) (x : Nat × SDir), x ∈ wa a ds →
    a ≤ x.1 ∧ x.1 + x.2.size ≤ a + (ds.map (·.size)).sum
  | [], _, _, h => by simp [wa] at h
  | d :: ds, a, x, h => by
    simp only [wa, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := wa_bounds ds _ x h; simp only [List.map_cons, List.sum_cons]; omega

theorem wa_disjoint : ∀ (ds : List SDir) (a : Nat) (x y : Nat × SDir), x ∈ wa a ds → y ∈ wa a ds →
    ∀ b, x.1 ≤ b → b < x.1 + x.2.size → y.1 ≤ b → b < y.1 + y.2.size → x = y
  | [], _, _, _, h, _, _, _, _, _, _ => by simp [wa] at h
  | d :: ds, a, x, y, hx, hy, b, h1, h2, h3, h4 => by
    simp only [wa, List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · have := (wa_bounds ds _ y hy).1; simp at h2; omega
    · have := (wa_bounds ds _ x hx).1; simp at h4; omega
    · exact wa_disjoint ds _ x y hx hy b h1 h2 h3 h4

theorem dir_in_piece {p : Piece} {x : Nat × SDir} (h : x ∈ p.withAddrs) :
    p.base ≤ x.1 ∧ x.1 + x.2.size ≤ p.hi := by
  rw [withAddrs_eq] at h
  exact wa_bounds _ _ _ h

theorem dirs_disjoint {p : Piece} {x y : Nat × SDir} (hx : x ∈ p.withAddrs) (hy : y ∈ p.withAddrs) {b : Nat}
    (h1 : x.1 ≤ b) (h2 : b < x.1 + x.2.size) (h3 : y.1 ≤ b) (h4 : b < y.1 + y.2.size) : x = y := by
  rw [withAddrs_eq] at hx hy
  exact wa_disjoint _ _ _ _ hx hy b h1 h2 h3 h4

/-! ## Pieces' extents -/

theorem pairwise_of_chain : ∀ (ps : List Piece), (∀ x ∈ ps.zip ps.tail, x.1.hi ≤ x.2.base) →
    ps.Pairwise (fun p q => p.hi ≤ q.base)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | p :: q :: rest, h => by
    have hpq : p.hi ≤ q.base := h (p, q) (by simp)
    have ih := pairwise_of_chain (q :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine List.Pairwise.cons (fun r hr => ?_) ih
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hpq
    · have := List.rel_of_pairwise_cons ih hr
      have : q.base ≤ q.hi := Nat.le_add_right _ _
      omega

theorem pairwise_mem {R : Piece → Piece → Prop} : ∀ {l : List Piece}, l.Pairwise R → ∀ {p q}, p ∈ l → q ∈ l →
    p = q ∨ R p q ∨ R q p
  | [], _, _, _, hp, _ => by simp at hp
  | x :: t, h, p, q, hp, hq => by
    rw [List.pairwise_cons] at h
    simp only [List.mem_cons] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · exact .inl rfl
    · exact .inr (.inl (h.1 q hq))
    · exact .inr (.inr (h.1 p hp))
    · exact pairwise_mem h.2 hp hq

/-- In a well-formed linked program, two pieces holding the same address
are the same piece. -/
theorem pieces_disjoint {L : Linked} (hwf : L.wfErrors = []) {p q : Piece} (hp : p ∈ L.pieces) (hq : q ∈ L.pieces)
    {b : Nat} (h1 : p.base ≤ b) (h2 : b < p.hi) (h3 : q.base ≤ b) (h4 : b < q.hi) : p = q := by
  rcases pairwise_mem (pairwise_of_chain _ (Bound.wf_order hwf)) hp hq with h | h | h
  · exact h
  · have h' : p.hi ≤ q.base := h; omega
  · have h' : q.hi ≤ p.base := h; omega

/-- Two directives of pieces of a well-formed linked program holding the
same address are the same (with the same address). -/
theorem dirs_disjoint' {L : Linked} (hwf : L.wfErrors = []) {p q : Piece} (hp : p ∈ L.pieces) (hq : q ∈ L.pieces)
    {x y : Nat × SDir} (hx : x ∈ p.withAddrs) (hy : y ∈ q.withAddrs) {b : Nat}
    (h1 : x.1 ≤ b) (h2 : b < x.1 + x.2.size) (h3 : y.1 ≤ b) (h4 : b < y.1 + y.2.size) : x = y := by
  obtain ⟨hx1, hx2⟩ := dir_in_piece hx
  obtain ⟨hy1, hy2⟩ := dir_in_piece hy
  have : p = q := pieces_disjoint hwf hp hq (b := b) (by omega) (by omega) (by omega) (by omega)
  subst this
  exact dirs_disjoint hx hy h1 h2 h3 h4

/-! ## Data words at a bias -/

theorem leBytes_congr {n : Nat} {x y : Int} (h : x % 2 ^ (8 * n) = y % 2 ^ (8 * n)) :
    X86Asm.Encode.leBytes n x = X86Asm.Encode.leBytes n y := by
  unfold X86Asm.Encode.leBytes; rw [h]

theorem leBytes_length (n : Nat) (v : Int) : (X86Asm.Encode.leBytes n v).length = n := by
  unfold X86Asm.Encode.leBytes
  generalize (v % 2 ^ (8 * n)).toNat = x
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [X86Asm.Encode.leBytesNat, ih]

/-- A PC-relative fixup without modifier has the same value when the
symbols and the place move together. -/
theorem value_pcrel (β : Nat) (fx : X86Asm.Encode.Fixup) (hm : fx.kind.modifier? = none) (hp : fx.kind.pcrel = true)
    (sv sv' : Label → Option Int) (hsv : ∀ l, sv' l = (sv l).map (· + (β : Int))) (pc : Int)
    (mv mv' : SymModifier → Label → Option Int) :
    fx.value sv' (pc + β) mv' = fx.value sv pc mv := by
  unfold X86Asm.Encode.Fixup.value
  rw [hm, hp, hsv]
  cases sv fx.symbol with
  | none => rfl
  | some s =>
    have : s + ↑β + fx.addend - (pc + ↑β + ↑fx.offset) = s + fx.addend - (pc + ↑fx.offset) := by omega
    simp only [Option.map_some, ite_true, pure_bind, this]

variable {L : Linked} {β : Nat}

/-- A bias-free data word's bytes do not move. -/
theorem wordBytes_free (hsv : ∀ l, (L.rebase β).symValue l = (L.symValue l).map (· + (β : Int)))
    {n : Nat} {e : ConstExpr} (hf : biasFreeWord n e = true) (a : Nat) :
    (L.rebase β).wordBytes n e (a + β) = L.wordBytes n e a := by
  unfold biasFreeWord at hf
  unfold Linked.wordBytes
  cases hs : X86Asm.X86.wordShape n e with
  | none => simp [hs] at hf
  | some sh =>
    rw [hs] at hf
    cases sh with
    | constant v => rfl
    | diff x y =>
      simp only [hsv]
      cases L.symValue x <;> cases L.symValue y <;> simp
      congr 1; omega
    | pcRel l A =>
      simp only [X86Asm.X86.wordFixup, hs, bind, Option.bind]
      have := value_pcrel β { offset := 0, kind := X86Asm.Encode.RelocKind.ofField n true false, symbol := l, addend := A }
        (by unfold X86Asm.Encode.RelocKind.ofField; split <;> first | rfl | contradiction)
        (by unfold X86Asm.Encode.RelocKind.ofField; split <;> first | rfl | contradiction)
        L.symValue (L.rebase β).symValue hsv a L.modValue (L.rebase β).modValue
      push_cast
      rw [this]
    | _ => simp at hf

/-- An 8-byte address word at a bias: `β` plus its link-time value. -/
theorem wordBytes_abs (hsv : ∀ l, (L.rebase β).symValue l = (L.symValue l).map (· + (β : Int)))
    {e : ConstExpr} {l : Label} {A : Int} (hs : X86Asm.X86.wordShape 8 e = some (.abs l A)) {a : Nat} {v : Int}
    (hv : absWordValue L 8 e a = some v) :
    (L.rebase β).wordBytes 8 e (a + β) = some (X86Asm.Encode.leBytes 8 (β + v)) := by
  unfold absWordValue at hv
  unfold Linked.wordBytes
  simp only [X86Asm.X86.wordFixup, hs, bind, Option.bind] at hv ⊢
  have hk : X86Asm.Encode.RelocKind.ofField 8 false false = .abs64 := rfl
  simp only [hk, X86Asm.Encode.Fixup.value, X86Asm.Encode.RelocKind.modifier?, X86Asm.Encode.RelocKind.pcrel,
    X86Asm.Encode.RelocKind.range, hsv] at hv ⊢
  cases hl : L.symValue l with
  | none => simp [hl, Functor.map, Except.map, throw, throwThe, MonadExceptOf.throw] at hv
  | some s =>
    simp [hl, pure, Except.pure, bind, Except.bind] at hv ⊢
    subst hv
    apply leBytes_congr
    have h1 : ∀ x : Int, (x.bmod (2 ^ 64)).bmod (2 ^ 64) % 2 ^ 64 = x % 2 ^ 64 := fun x => by
      have h := Int.bmod_emod (x := Int.bmod x (2 ^ 64)) (m := 2 ^ 64)
      have h' := Int.bmod_emod (x := x) (m := 2 ^ 64)
      have hc : ((2 ^ 64 : Nat) : Int) = 2 ^ 64 := rfl
      rw [hc] at h h'
      rw [h, h']
    simp only [X86Asm.Encode.signed, show (8 : Nat) * 8 = 64 from rfl]
    try rw [h1]
    rw [Int.add_emod (↑β), h1, ← Int.add_emod]
    congr 1; omega

theorem match_length {n : Nat} {x : Except X86Asm.Encode.ResolveError Int} {bs : List UInt8}
    (h : (match x with | .ok v => some (X86Asm.Encode.leBytes n v) | .error _ => none) = some bs) :
    bs.length = n := by
  cases x with
  | ok v => cases h; exact leBytes_length _ _
  | error _ => cases h

theorem wordBytes_length {n : Nat} {e : ConstExpr} {a : Nat} {bs : List UInt8} (h : L.wordBytes n e a = some bs) :
    bs.length = n := by
  unfold Linked.wordBytes at h
  split at h
  · cases h; exact leBytes_length _ _
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    cases h; exact leBytes_length _ _
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    exact match_length h
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    exact match_length h
  · cases h

theorem toList_loop_length (bs : ByteArray) : ∀ (n i : Nat) (r : List UInt8), bs.size - i = n →
    (ByteArray.toList.loop bs i r).length = r.length + (bs.size - i)
  | 0, i, r, h => by
    rw [ByteArray.toList.loop]; simp [show ¬ i < bs.size by omega]; omega
  | n + 1, i, r, h => by
    rw [ByteArray.toList.loop]; simp [show i < bs.size by omega]
    rw [toList_loop_length bs n (i+1) _ (by omega)]; simp; omega

theorem length_toList (bs : ByteArray) : bs.toList.length = bs.size := by
  simp only [ByteArray.toList]; rw [toList_loop_length bs _ 0 [] rfl]; simp

theorem dirBytes_length {d : SDir} {a : Nat} {bs : List UInt8} (h : L.dirBytes d a = some bs) : bs.length = d.size := by
  unfold Linked.dirBytes at h
  split at h
  · split at h
    · cases h; simp_all
    · cases h
  · split at h
    · cases h; rename_i hs; rw [length_toList, hs]
    · split at h
      · cases h; simp
      · cases h
  · split at h
    · rename_i n _ _ hn; rw [wordBytes_length h, hn]
    · cases h
  · cases h

theorem dirBytes_free (hsv : ∀ l, (L.rebase β).symValue l = (L.symValue l).map (· + (β : Int))) {d : SDir}
    (hf : ∀ n e, d.directive = .word n e → biasFreeWord n e = true) (a : Nat) :
    (L.rebase β).dirBytes d (a + β) = L.dirBytes d a := by
  unfold Linked.dirBytes
  cases hd : d.directive with
  | word n e => simp only [wordBytes_free hsv (hf n e hd)]
  | _ => rfl

/-! ## The loader's memory -/

theorem dba_free {R : RawImage} {rel : List (Nat × Int)} {a : Nat} (hβa : β ≤ a)
    (h : ∀ x ∈ rel, ¬ (x.1 ≤ a - β ∧ a - β < x.1 + 8)) : Elf.dataByteAt R rel β a = R.dataByte (a - β) := by
  unfold Elf.dataByteAt
  simp only [Nat.not_lt.mpr hβa, ↓reduceIte]
  rw [List.find?_eq_none.mpr]
  intro x hx
  obtain ⟨o, v⟩ := x
  have := h _ hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this ⊢
  exact this

theorem dba_word {R : RawImage} {rel : List (Nat × Int)} {a o : Nat} {v : Int} (hβa : β ≤ a) (hmem : (o, v) ∈ rel)
    (hc : o ≤ a - β ∧ a - β < o + 8) (huniq : ∀ x ∈ rel, x.1 ≤ a - β → a - β < x.1 + 8 → x = (o, v)) :
    Elf.dataByteAt R rel β a =
      (R.dataByte (a - β)).map fun _ => ((X86Asm.Encode.leBytes 8 (β + v)).getD (a - β - o) 0).toBitVec := by
  unfold Elf.dataByteAt
  simp only [Nat.not_lt.mpr hβa, ↓reduceIte]
  cases h : rel.find? (fun (o, _) => o ≤ a - β && a - β < o + 8) with
  | none =>
    have := List.find?_eq_none.mp h _ hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact absurd hc this
  | some y =>
    have hy := List.find?_some h
    have hm := List.mem_of_find?_eq_some h
    obtain ⟨o', v'⟩ := y
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
    have := huniq _ hm hy.1 hy.2
    cases this
    rfl

theorem dba_isSome {R : RawImage} {rel : List (Nat × Int)} {a : Nat} (hβa : β ≤ a) (h : (R.dataByte (a - β)).isSome) :
    (Elf.dataByteAt R rel β a).isSome := by
  unfold Elf.dataByteAt
  simp only [Nat.not_lt.mpr hβa, ↓reduceIte]
  split
  · simpa using h
  · exact h

/-! ## Rule 2 -/

theorem wa_mem_dirs : ∀ (ds : List SDir) (a : Nat) (x : Nat × SDir), x ∈ wa a ds → x.2 ∈ ds
  | [], _, _, h => by simp [wa] at h
  | d :: ds, a, x, h => by
    simp only [wa, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (wa_mem_dirs ds _ x h)

theorem mem_dirs {p : Piece} {x : Nat × SDir} (h : x ∈ p.withAddrs) : x.2 ∈ p.dirs := by
  rw [withAddrs_eq] at h; exact wa_mem_dirs _ _ _ h

theorem mem_ourAbsWords {a n : Nat} {e : ConstExpr} :
    (a, n, e) ∈ ourAbsWords L ↔ ∃ p ∈ L.pieces, p.foreign = false ∧ p.kind ≠ .text ∧
      ∃ d, (a, d) ∈ p.withAddrs ∧ d.directive = .word n e ∧ biasFreeWord n e = false := by
  unfold ourAbsWords
  simp only [List.mem_flatMap, List.mem_filter, List.mem_filterMap, Bool.and_eq_true, Bool.not_eq_true',
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨p, ⟨hp, hf, hk⟩, ⟨a', d⟩, hx, hm⟩
    revert hm
    cases hd : d.directive with
    | word n' e' =>
      dsimp only
      cases hb : biasFreeWord n' e'
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
        rintro ⟨rfl, rfl, rfl⟩
        exact ⟨p, hp, hf, hk, d, hx, hd, hb⟩
      · simp
    | _ => simp
  · rintro ⟨p, hp, hf, hk, d, hx, hd, hb⟩
    exact ⟨p, ⟨hp, hf, hk⟩, (a, d), hx, by simp [hd, hb]⟩

/-- Rule 2, first part, for one address word. -/
theorem rule2_word {f : Elf.File} (hrel : relativeProblems f L = []) {a n : Nat} {e : ConstExpr}
    (hw : (a, n, e) ∈ ourAbsWords L) :
    ∃ v, absWordValue L n e a = some v ∧ n = 8 ∧ (∃ l A, X86Asm.X86.wordShape n e = some (.abs l A)) ∧
      (a, v) ∈ f.biasRelocs ∧ ∀ x ∈ f.biasRelocs, x.1 < a + 8 → a < x.1 + 8 → x = (a, v) := by
  unfold relativeProblems at hrel
  simp only [List.append_eq_nil_iff] at hrel
  have h := List.filterMap_eq_nil_iff.mp hrel.1 (a, n, e) hw
  dsimp only at h
  have hF : ∀ x ∈ f.biasRelocs, x.1 < a + 8 → a < x.1 + 8 →
      x ∈ f.biasRelocs.filter (fun x : Nat × Int => decide (x.1 < a + 8) && decide (a < x.1 + 8)) := by
    intro x hx h1 h2
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hx, h1, h2⟩
  have hF' : ∀ x, x ∈ f.biasRelocs.filter (fun x : Nat × Int => decide (x.1 < a + 8) && decide (a < x.1 + 8)) →
      x ∈ f.biasRelocs := fun x hx => (List.mem_filter.mp hx).1
  generalize List.filter (fun x : Nat × Int => decide (x.1 < a + 8) && decide (a < x.1 + 8)) f.biasRelocs = F
    at h hF hF'
  generalize absWordValue L n e a = V at h
  rcases F with _ | ⟨⟨o, add⟩, _ | ⟨y, ys⟩⟩
  · cases h
  · cases V with
    | none => cases h
    | some v =>
      dsimp only at h
      rw [ite_eq_left_iff] at h
      have hc := Classical.byContradiction fun hn => absurd (h hn) (by simp)
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hs, rfl⟩, rfl⟩ := hc
      revert hs
      cases hsh : X86Asm.X86.wordShape n e with
      | none => intro hs; cases hs
      | some sh =>
        cases sh with
        | abs l A =>
          intro hs
          simp only [beq_iff_eq] at hs
          subst hs
          refine ⟨add, rfl, rfl, ⟨l, A, rfl⟩, hF' _ (by simp), fun x hx h1 h2 => ?_⟩
          simpa using hF x hx h1 h2
        | _ => intro hs; cases hs
  · cases h

/-- Rule 2, second part: a bias relocation meeting one of our pieces is
at an address word. -/
theorem rule2_cover {f : Elf.File} (hrel : relativeProblems f L = []) {o : Nat} {v : Int} (hx : (o, v) ∈ f.biasRelocs)
    {p : Piece} (hp : p ∈ L.pieces) (hf : p.foreign = false) (h1 : o < p.hi) (h2 : p.base < o + 8) :
    ∃ n e, (o, n, e) ∈ ourAbsWords L := by
  unfold relativeProblems at hrel
  simp only [List.append_eq_nil_iff] at hrel
  have h := List.filterMap_eq_nil_iff.mp hrel.2 (o, v) hx
  dsimp only at h
  have hours : ((L.pieces.filter (!·.foreign)).any fun p => o < p.hi && p.base < o + 8) = true :=
    List.any_eq_true.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hf]⟩, by simp [h1, h2]⟩
  rw [hours, Bool.true_and] at h
  cases hw : (ourAbsWords L).any (·.1 == o)
  · rw [hw] at h; simp at h
  · obtain ⟨⟨a, n, e⟩, hm, ha⟩ := List.any_eq_true.mp hw
    simp only [beq_iff_eq] at ha
    subst ha
    exact ⟨n, e, hm⟩

/-- No word in `.bss` (`Linked.wfErrors`, its content rule). -/
theorem wf_bss {L : Linked} (hwf : L.wfErrors = []) {p : Piece} (hp : p ∈ L.pieces) (hk : p.kind = .bss)
    {d : SDir} (hd : d ∈ p.dirs) {n : Nat} {e : ConstExpr} (hw : d.directive = .word n e) : False := by
  simp only [Linked.wfErrors, List.append_eq_nil_iff] at hwf
  have := List.filterMap_eq_nil_iff.mp hwf.1.1.1.2 p hp
  revert this
  split
  · rename_i hok
    have := List.all_eq_true.mp hok d hd
    simp [hk, hw] at this
  · intro h; cases h

/-- A bias relocation's field holding a byte of one of our pieces is an
8-byte address word of our `.rodata` or `.data`. -/
theorem cover_absWord {f : Elf.File} {R : RawImage} (hwf : L.wfErrors = []) (hinit : InitMem L R.dataByte)
    (hrel : relativeProblems f L = []) {y : Nat × Int} (hy : y ∈ f.biasRelocs) {p : Piece} (hp : p ∈ L.pieces)
    (hf : p.foreign = false) {b : Nat} (hb1 : p.base ≤ b) (hb2 : b < p.hi) (hc1 : y.1 ≤ b) (hc2 : b < y.1 + 8) :
    ∃ q ∈ L.pieces, q.foreign = false ∧ (q.kind = .rodata ∨ q.kind = .data) ∧
      ∃ d n e, (y.1, d) ∈ q.withAddrs ∧ d.directive = .word n e ∧ biasFreeWord n e = false ∧ d.size = 8 := by
  obtain ⟨o, v⟩ := y
  obtain ⟨n, e, hw⟩ := rule2_cover hrel hy hp hf (by simp at hc1 ⊢; omega) (by simp at hc2 ⊢; omega)
  obtain ⟨v', -, hn, -, -, -⟩ := rule2_word hrel hw
  obtain ⟨q, hq, hqf, hqk, d, hd, hdw, hdb⟩ := mem_ourAbsWords.mp hw
  have hk : q.kind = .rodata ∨ q.kind = .data := by
    cases hqk' : q.kind with
    | text => exact absurd hqk' hqk
    | rodata => exact .inl rfl
    | data => exact .inr rfl
    | bss => exact (wf_bss hwf hq hqk' (mem_dirs hd) hdw).elim
  obtain ⟨bs, hbs, -⟩ := hinit.bytes q hq hqf hk (o, d) hd
  have hsz : n = d.size := by
    unfold Linked.dirBytes at hbs
    rw [hdw] at hbs
    dsimp only at hbs
    split at hbs
    · assumption
    · cases hbs
  exact ⟨q, hq, hqf, hk, d, n, e, hd, hdw, hdb, by omega⟩

end Data

open Data in
/-- **Our initial data at a bias.** The check's `InitMem` at the link
addresses, with rule 2 of the PIE check, gives `InitMem` of the moved
program in the loader's memory at the bias `β`. -/
theorem initMem_at {f : Elf.File} {L : Linked} {R : RawImage} {β : Nat} (hwf : L.wfErrors = [])
    (hβ : Rebase.Fits β L) (hinit : InitMem L R.dataByte) (hrel : relativeProblems f L = []) :
    InitMem (L.rebase β) (Elf.dataByteAt R f.biasRelocs β) := by
  have hsv : ∀ l, (L.rebase β).symValue l = (L.symValue l).map (· + (β : Int)) := Rebase.symValue hwf hβ
  constructor
  · intro p' hp' hk a h1 h2
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    simp only [Rebase.piece_kind, Rebase.piece_base, Rebase.piece_hi] at hk h1 h2
    exact dba_isSome (by omega) (hinit.mapped p hp hk (a - β) (by omega) (by omega))
  · intro p' hp' hf hk x' hx'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    simp only [Rebase.piece_kind, Rebase.piece_foreign] at hf hk
    rw [Rebase.piece_withAddrs] at hx'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
    dsimp only
    obtain ⟨bs, hbs, hb⟩ := hinit.bytes p hp hf hk x hx
    have hlen := dirBytes_length hbs
    by_cases habs : ∃ n e, x.2.directive = .word n e ∧ biasFreeWord n e = false
    · obtain ⟨n, e, hd, hbf⟩ := habs
      have hkt : p.kind ≠ .text := by rcases hk with h | h <;> simp [h]
      have hw : (x.1, n, e) ∈ ourAbsWords L := mem_ourAbsWords.mpr ⟨p, hp, hf, hkt, x.2, hx, hd, hbf⟩
      obtain ⟨v, hv, rfl, ⟨l, A, hs⟩, hmem, huniq⟩ := rule2_word hrel hw
      have hsz : 8 = x.2.size := by
        unfold Linked.dirBytes at hbs
        rw [hd] at hbs
        dsimp only at hbs
        split at hbs
        · assumption
        · cases hbs
      refine ⟨X86Asm.Encode.leBytes 8 (β + v), ?_, ?_⟩
      · unfold Linked.dirBytes
        rw [hd]
        dsimp only
        simp only [show (8 = x.2.size) = True from eq_true hsz, ↓reduceIte]
        exact wordBytes_abs hsv hs hv
      · intro i hi
        rw [leBytes_length] at hi
        rw [dba_word (o := x.1) (v := v) (by omega) hmem (by omega)
          (fun y hy h1 h2 => huniq y hy (by omega) (by omega))]
        rw [show x.1 + β + i - β = x.1 + i by omega, show x.1 + i - x.1 = i by omega, hb i (by omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (X86Asm.Encode.leBytes 8 (β + v)).length by
          rw [leBytes_length]; exact hi)]
    · have hfree : ∀ n e, x.2.directive = .word n e → biasFreeWord n e = true := by
        intro n e hd
        cases h : biasFreeWord n e
        · exact absurd ⟨n, e, hd, h⟩ habs
        · rfl
      refine ⟨bs, by rw [dirBytes_free hsv hfree]; exact hbs, fun i hi => ?_⟩
      have hx2 := (dir_in_piece hx).2
      rw [dba_free (by omega)]
      · rw [show x.1 + β + i - β = x.1 + i by omega]; exact hb i hi
      · intro y hy hc
        rw [show x.1 + β + i - β = x.1 + i by omega] at hc
        obtain ⟨q, hq, -, -, d, n, e, hd, hdw, hdb, hds⟩ :=
          cover_absWord hwf hinit hrel hy hp hf (b := x.1 + i) (by have := (dir_in_piece hx).1; omega)
            (by omega) hc.1 hc.2
        have := dirs_disjoint' hwf hp hq hx hd (b := x.1 + i) (by omega) (by omega) hc.1 (by simp; omega)
        apply habs
        subst this
        exact ⟨n, e, hdw, hdb⟩
  · intro p' hp' hf hk a h1 h2
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    simp only [Rebase.piece_kind, Rebase.piece_foreign, Rebase.piece_base, Rebase.piece_hi] at hf hk h1 h2
    rw [dba_free (by omega)]
    · exact hinit.zero p hp hf hk (a - β) (by omega) (by omega)
    · intro y hy hc
      obtain ⟨q, hq, -, hqk, d, n, e, hd, -, -, hds⟩ :=
        cover_absWord hwf hinit hrel hy hp hf (b := a - β) (by omega) (by omega) hc.1 hc.2
      obtain ⟨hd1, hd2⟩ := dir_in_piece hd
      simp only [hds] at hd2
      have := pieces_disjoint hwf hp hq (b := a - β) (by omega) (by omega) (by omega) (by omega)
      subst this
      rw [hk] at hqk
      simp at hqk

/-- **The code stays unmapped as data at a bias.** -/
theorem codeUnmapped_at {f : Elf.File} {L : Linked} {R : RawImage} {β : Nat}
    (h : ∀ a, (L.hull .text).1 ≤ a → a < (L.hull .text).2 → R.dataByte a = none) :
    ∀ a, ((L.rebase β).hull .text).1 ≤ a → a < ((L.rebase β).hull .text).2 →
      Elf.dataByteAt R f.biasRelocs β a = none := by
  intro a h1 h2
  rw [Rebase.hull] at h1 h2
  by_cases hne : L.ofKind .text = []
  · simp only [hne, ↓reduceIte] at h1 h2; omega
  · simp only [hne, ↓reduceIte] at h1 h2
    have := h (a - β) (by omega) (by omega)
    unfold Elf.dataByteAt
    simp only [Nat.not_lt.mpr (show β ≤ a by omega), ↓reduceIte]
    split <;> simp [this]

end VerifiedCC.Target.PieTransfer
