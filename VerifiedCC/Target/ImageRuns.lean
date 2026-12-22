import VerifiedCCSpec.Target.X64.Link

/-!
# The loaded objects' runs (`Linked.imageErrors`)

What `Link.Linked.imageErrors = []` gives: in the order of `pieces`, the
pieces of each loaded object (`Piece.image`) form one run (`Runs`), so of
two objects all the pieces of one come before all those of the other
(`runs_apart`). That order is address order only when the list is sorted
(`wfErrors`' order check, or a sorted input): `[A@0x1000, A@0x3000,
B@0x2000]` has no run error in list order. A link whose pieces are all of
one object meets it (`imageErrors_of_const`), as today's one-image
construction does (`Link.link` of components of object `0`; `Link.link`
itself accepts components of other objects). Such a link has one range
per section kind it has pieces of, none for the others (`hulls_of_const`), so its read-only-object check is the
one-hull check (`Proof.Emit.readOnlyObjects_of_const`).
-/

namespace VerifiedCC.Target.ImageRuns

/-- Each loaded object's pieces form one run: every piece between a piece
and a later piece of its object is of its object. -/
def Runs : List Link.Piece → Prop
  | [] => True
  | p :: rest => Runs rest ∧
      ∀ l₁ x l₂, rest = l₁ ++ x :: l₂ → x.image = p.image → ∀ b ∈ l₁, b.image = p.image

/-- `runErrors` returns the errors already found, in order, before those
of the rest. -/
theorem runErrors_acc : ∀ (done : List Nat) (acc : List Link.LinkError) (l : List Link.Piece),
    Link.Linked.runErrors done acc l = acc.reverse ++ Link.Linked.runErrors done [] l
  | _, acc, [] => by simp [Link.Linked.runErrors]
  | _, acc, [_] => by simp [Link.Linked.runErrors]
  | done, acc, p :: q :: ps => by
    simp only [Link.Linked.runErrors]
    by_cases hc : p.image ≠ q.image ∧ q.image ∈ done
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc), runErrors_acc _ (_ :: acc),
        runErrors_acc _ [_]]
      simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc), runErrors_acc _ acc]

/-- One step of `runErrors`, from no errors found. -/
theorem runErrors_cons_cons (done : List Nat) (p q : Link.Piece) (ps : List Link.Piece) :
    Link.Linked.runErrors done [] (p :: q :: ps) =
      (if p.image ≠ q.image ∧ q.image ∈ done then [Link.LinkError.layout q.base] else []) ++
        Link.Linked.runErrors (if p.image = q.image then done else p.image :: done) [] (q :: ps) := by
  simp only [Link.Linked.runErrors]
  by_cases hc : p.image ≠ q.image ∧ q.image ∈ done
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), runErrors_acc _ [_]]
    simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    simp

/-- `runErrors` finds nothing in a list of pieces of one object. -/
theorem runErrors_const : ∀ (done : List Nat) (l : List Link.Piece) (n : Nat), (∀ p ∈ l, p.image = n) →
    Link.Linked.runErrors done [] l = []
  | _, [], _, _ => rfl
  | _, [_], _, _ => rfl
  | done, p :: q :: l, n, h => by
    have hp := h p (by simp)
    have hq := h q (by simp)
    rw [runErrors_cons_cons]
    simp only [hp, hq, ne_eq, not_true_eq_false, false_and, ite_false, ite_true,
      List.nil_append]
    exact runErrors_const done (q :: l) n (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- **A link of one loaded object meets `imageErrors`**: in particular a
static link, all of whose pieces are of object `0` (`Piece.image`'s
default). -/
theorem imageErrors_of_const {L : Link.Linked} {n : Nat} (h : ∀ p ∈ L.pieces, p.image = n) :
    L.imageErrors = [] :=
  runErrors_const [] L.pieces n h

/-- `imageErrors_of_const` for object `0`. -/
theorem imageErrors_of_image0 {L : Link.Linked} (h : ∀ p ∈ L.pieces, p.image = 0) : L.imageErrors = [] :=
  imageErrors_of_const h

theorem runs_of : ∀ (done : List Nat) (p : Link.Piece) (l : List Link.Piece),
    Link.Linked.runErrors done [] (p :: l) = [] → p.image ∉ done → (∀ x ∈ l, x.image ∉ done) ∧ Runs (p :: l)
  | done, p, [], _, _ => ⟨by simp, trivial, fun l₁ x l₂ h => by cases l₁ <;> cases h⟩
  | done, p, q :: l', h, hp => by
    rw [runErrors_cons_cons] at h
    simp only [List.append_eq_nil_iff] at h
    obtain ⟨h1, h2⟩ := h
    by_cases he : p.image = q.image
    · rw [ite_eq_left he] at h2
      have hq : q.image ∉ done := he ▸ hp
      obtain ⟨ih1, ih2⟩ := runs_of done q l' h2 hq
      refine ⟨?_, ih2, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hq
        · exact ih1 x hx
      · intro l₁ x l₂ hs hx b hb
        cases l₁ with
        | nil => simp at hb
        | cons c l₁' =>
          simp only [List.cons_append, List.cons.injEq] at hs
          obtain ⟨rfl, hs⟩ := hs
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact he.symm
          · exact (ih2.2 l₁' x l₂ hs (by rw [hx, he]) b hb).trans he.symm
    · rw [ite_eq_right he] at h2
      have hq : q.image ∉ done := by
        intro hm
        simp [he, hm] at h1
      have hq' : q.image ∉ p.image :: done := by
        simp only [List.mem_cons, not_or]
        exact ⟨Ne.symm he, hq⟩
      obtain ⟨ih1, ih2⟩ := runs_of (p.image :: done) q l' h2 hq'
      have hall : ∀ x ∈ q :: l', x.image ∉ p.image :: done := by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hq'
        · exact ih1 x hx
      refine ⟨fun x hx hm => hall x hx (List.mem_cons_of_mem _ hm), ih2, ?_⟩
      intro l₁ x l₂ hs hx
      have hxm : x ∈ q :: l' := by rw [hs]; simp
      exact absurd (by rw [hx]; exact List.mem_cons_self) (hall x hxm)

/-- **`imageErrors = []` implies `Runs`** of the pieces. -/
theorem runs_of_images {L : Link.Linked} (h : L.imageErrors = []) : Runs L.pieces := by
  unfold Link.Linked.imageErrors at h
  revert h
  cases L.pieces with
  | nil => intro _; trivial
  | cons p l => intro h; exact (runs_of [] p l h (by simp)).2

/-- Of a list, all the pieces of object `i` lie in a prefix and all those
of object `j` in the rest. -/
def Before (l : List Link.Piece) (i j : Nat) : Prop :=
  ∃ A B, l = A ++ B ∧ (∀ x ∈ l, x.image = i → x ∈ A) ∧ ∀ y ∈ l, y.image = j → y ∈ B

theorem before_cons_other {p : Link.Piece} {rest : List Link.Piece} {i j : Nat} (hi : p.image ≠ i)
    (hj : p.image ≠ j) : Before rest i j → Before (p :: rest) i j := by
  rintro ⟨A, B, rfl, hA, hB⟩
  refine ⟨p :: A, B, rfl, fun x hx hxi => ?_, fun y hy hyj => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact absurd hxi hi
    · exact List.mem_cons_of_mem _ (hA x hx hxi)
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact absurd hyj hj
    · exact hB y hy hyj

theorem before_cons_head {p : Link.Piece} {rest : List Link.Piece} {i j : Nat} (hp : p.image = i)
    (hij : i ≠ j) (hr : Runs (p :: rest)) (ih : Before rest i j ∨ Before rest j i) :
    Before (p :: rest) i j := by
  rcases ih with ⟨A, B, rfl, hA, hB⟩ | ⟨A, B, rfl, hA, hB⟩
  · refine ⟨p :: A, B, rfl, fun x hx hxi => ?_, fun y hy hyj => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hA x hx hxi)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd (hp.symm.trans hyj) hij
      · exact hB y hy hyj
  · by_cases hX : ∃ x ∈ A ++ B, x.image = i
    · obtain ⟨x, hxm, hxi⟩ := hX
      by_cases hY : ∃ y ∈ A ++ B, y.image = j
      · obtain ⟨y, hym, hyj⟩ := hY
        have hxB := hB x hxm hxi
        have hyA := hA y hym hyj
        obtain ⟨s, t, hst⟩ := List.append_of_mem hxB
        have := hr.2 (A ++ s) x t (by rw [hst, List.append_assoc]) (by rw [hxi, hp]) y
          (List.mem_append_left _ hyA)
        exact absurd (hyj.symm.trans (this.trans hp)) (Ne.symm hij)
      · refine ⟨p :: (A ++ B), [], by simp, fun x hx _ => hx, fun y hy hyj => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd (hp.symm.trans hyj) hij
        · exact absurd ⟨y, hy, hyj⟩ hY
    · refine ⟨[p], A ++ B, rfl, fun x hx hxi => ?_, fun y hy hyj => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_singleton_self _
        · exact absurd ⟨x, hx', hxi⟩ hX
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd (hp.symm.trans hyj) hij
        · exact hy

/-- **Two objects' pieces are apart** in a list whose objects form runs:
all the pieces of one come before all those of the other. -/
theorem runs_apart : ∀ (l : List Link.Piece), Runs l → ∀ {i j : Nat}, i ≠ j → Before l i j ∨ Before l j i
  | [], _, _, _, _ => Or.inl ⟨[], [], rfl, by simp, by simp⟩
  | p :: rest, hr, i, j, hij => by
    have ih := runs_apart rest hr.1 hij
    by_cases hi : p.image = i
    · exact Or.inl (before_cons_head hi hij hr ih)
    · by_cases hj : p.image = j
      · exact Or.inr (before_cons_head hj (Ne.symm hij) hr ih.symm)
      · rcases ih with h | h
        · exact Or.inl (before_cons_other hi hj h)
        · exact Or.inr (before_cons_other hj hi h)

/-- The pieces' order with the section order within one object. -/
def RankLe (p q : Link.Piece) : Prop := p.hi ≤ q.base ∧ (p.image = q.image → p.kind.rank ≤ q.kind.rank)

/-- **Section order within each object**, of every two pieces: from the
order of consecutive ones when the objects form runs. -/
theorem pairwise_ranked : ∀ l : List Link.Piece, Runs l →
    (∀ x ∈ l.zip l.tail, RankLe x.1 x.2) → l.Pairwise RankLe
  | [], _, _ => List.Pairwise.nil
  | [_], _, _ => List.pairwise_singleton _ _
  | p :: q :: rest, hr, h => by
    have hq := pairwise_ranked (q :: rest) hr.1 (fun x hx => h x (by simp at hx ⊢; exact Or.inr hx))
    have hpq : RankLe p q := h (p, q) (by simp)
    refine List.Pairwise.cons ?_ hq
    intro r hr'
    simp only [List.mem_cons] at hr'
    rcases hr' with rfl | hr'
    · exact hpq
    · have hqr := List.rel_of_pairwise_cons hq hr'
      have : q.base ≤ q.hi := Nat.le_add_right _ _
      refine ⟨by have := hpq.1; have := hqr.1; omega, fun he => ?_⟩
      obtain ⟨s, t, hst⟩ := List.append_of_mem hr'
      have hqi : q.image = p.image :=
        hr.2 (q :: s) r t (by rw [hst]; rfl) he.symm q List.mem_cons_self
      exact Nat.le_trans (hpq.2 hqi.symm) (hqr.2 (by rw [hqi, he]))

section OneObject

open VerifiedCC.Target.Link

/-- With one loaded object `n`, its pieces of a kind are all of them. -/
theorem ofKindIn_of_const {L : Linked} {n : Nat} (h : ∀ p ∈ L.pieces, p.image = n) (k : SecKind) :
    L.ofKindIn n k = L.ofKind k := by
  unfold Linked.ofKindIn Linked.ofKind
  apply List.filter_congr
  intro p hp
  simp [h p hp]

/-- With one loaded object `n` and a piece, the loaded objects are `[n]`. -/
theorem images_of_const {L : Linked} {n : Nat} (h : ∀ p ∈ L.pieces, p.image = n) (hne : L.pieces ≠ []) :
    L.images = [n] := by
  unfold Linked.images
  obtain ⟨p, ps, hps⟩ := List.exists_cons_of_ne_nil hne
  rw [hps] at h
  rw [hps, List.map_cons, List.eraseDups_cons, h p List.mem_cons_self]
  have : (ps.map (·.image)).filter (fun b => !b == n) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    simp [h q (List.mem_cons_of_mem _ hq)]
  rw [this]
  rfl

/-- **One loaded object, one range per kind**: the hull of all the
pieces of the kind (`Linked.hull`), or none without pieces of it. -/
theorem hulls_of_const {L : Linked} {n : Nat} (h : ∀ p ∈ L.pieces, p.image = n) (k : SecKind) :
    L.hulls k = if L.ofKind k = [] then [] else [L.hull k] := by
  unfold Linked.hulls
  by_cases hk : L.ofKind k = []
  · simp only [hk, ↓reduceIte]
    rw [List.filterMap_eq_nil_iff]
    intro i hi
    have : i = n := by
      unfold Linked.images at hi
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hi)
      exact h q hq
    subst this
    unfold Linked.hullIn
    rw [ofKindIn_of_const h, hk]
  · have hne : L.pieces ≠ [] := fun hp => hk (by unfold Linked.ofKind; rw [hp]; rfl)
    simp only [hk, ↓reduceIte]
    rw [images_of_const h hne, List.filterMap_cons, List.filterMap_nil]
    unfold Linked.hullIn Linked.hull
    rw [ofKindIn_of_const h]
    cases hc : L.ofKind k with
    | nil => exact absurd hc hk
    | cons p ps => rfl

/-- The read-only-object check against one hull over all the `.rodata`
pieces, as `Link.link` made it before B(iv)a. -/
def readOnlyObjectsOneHull (L : Linked) (cs : List Component) : List LinkError :=
  if L.ofKind .rodata = [] then [] else
    ((cs.filter (!·.foreign)).flatMap Component.writable).filterMap fun (l, n) =>
      match L.addr l with
      | some a =>
        if a.toBitVec.toNat + n ≤ (L.hull .rodata).1 ∨ (L.hull .rodata).2 ≤ a.toBitVec.toNat then none
        else some (LinkError.readOnlyObject l)
      | none => none

end OneObject

end VerifiedCC.Target.ImageRuns
