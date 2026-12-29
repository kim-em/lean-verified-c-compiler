/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.PtrCompound
import VerifiedCCLogic.IncAsg
import TrackerTheorems.VCG.HeapView
import TrackerTheorems.VCG.HeapFwd

/-!
# The read `*I`, `I` a pointer increment

`*p++` read as an integer (naugraph.c:269's `*set1++`): the lvalue
conversion of `*I`, for `I` a prefix or postfix `++`/`--` on a pointer
variable (`PIncA`), reading the integer `c` at the object `I`'s value
points to (the old pointer for a postfix operator, the new for a prefix
one), which is not `I`'s variable. The pointer is a block pointer or an
ambiguity (`malloc`'s result, `PtrTo`); `I`'s arithmetic commits an
ambiguity with no choice yet to its upper block (`Mem.commitAdd`,
`PRd.mC`), and a decrement of one is not covered (`PRd.Src`). `I`'s
store is made at once or deferred (`Red.defer`), the commit made either
way; a deferred store may stay pending inside the read (over the
indirection or the read's node, `Red.pendLift`) or be lifted out of it,
by the node over the read.

The forms, `IRd` (of `I`), `DRd` (of `*I`) and `RRd` (of the read), each
with the status of `I`'s store inside the form (`PSt`): before it is made
or deferred (`pre`), pending inside the form (`inn`), or not inside it
(`out`: made, or lifted out). They do not depend on the memory. The
lemmas take the facts of the memory a step is made in (`PRd.Mf`: the
read's cell always; `I`'s cell a slot while the store is inside the form
(`pre`, `inn`); `I`'s cell holding the old pointer, with the pointer's
facts (`PRd.Src`), while the store is not yet made or deferred (`pre`);
after, memory reading `I`'s value as the object, committing nothing
(`ReadsAs`)), and say how a step moves the status and the memory
(`Adv`: the commit, the store). The work left (`irW`, `drW`, `rrW`) has
a parameter `h`, the cost of a pending store the nodes over the read may
still lift; a store lifted out of the read costs at most `h` there.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The status of a store inside a form: not yet made or deferred,
pending inside it, or not inside it. -/
inductive PSt where
  | pre
  | inn
  | out
  deriving DecidableEq

/-- **How a step moves a store's status**, the memory `M` to `M'`: it
does not touch the store (`same`); it makes the operation's commit (`cm`)
and defers the store (`defer`), or makes the commit and the store
(`made`, `fire ∘ cm`); or it makes a deferred store alone (`fire`). -/
inductive Adv (cm fire : Mem → Mem) : PSt → PSt → Mem → Mem → Prop
  | same {s M} : Adv cm fire s s M M
  | defer {M} : Adv cm fire .pre .inn M (cm M)
  | made {M} : Adv cm fire .pre .out M (fire (cm M))
  | fire {M} : Adv cm fire .inn .out M (fire M)

theorem Adv.out_inv {cm fire : Mem → Mem} {s' : PSt} {M M' : Mem} (h : Adv cm fire .out s' M M') :
    s' = .out ∧ M' = M := by
  cases h with
  | same => exact ⟨rfl, rfl⟩

/-- Every touch of `fp` is to block `b`. -/
def BlkIn (b : BlockId) (fp : Footprint) : Prop := ∀ t ∈ fp, t.blk = b

/-- Every touch of `fp` is to block `bw`, or a read of block `br`. -/
def TIn (bw br : BlockId) (fp : Footprint) : Prop := ∀ t ∈ fp, t.blk = bw ∨ (t.blk = br ∧ t.write = false)

theorem TIn.wat {bw br : BlockId} {fp : Footprint} (h : TIn bw br fp) : WAt bw fp := by
  intro t ht hw
  rcases h t ht with h | ⟨-, h⟩
  · exact h
  · rw [h] at hw; cases hw

theorem BlkIn.tIn {b br : BlockId} {fp : Footprint} (h : BlkIn b fp) : TIn b br fp := fun t ht => .inl (h t ht)

theorem BlkIn.wat {b : BlockId} {fp : Footprint} (h : BlkIn b fp) : WAt b fp := fun t ht _ => h t ht

/-! ### Pointers memory reads as a literal -/

/-- **`p` reads as `t` in `m`, committing nothing**: memory interprets
`p` as `t` (`Mem.norm`), and an access through `p` records no choice
(`Mem.commit p true = m`): a literal, or an ambiguity whose class is
committed. -/
def ReadsAs (m : Mem) (p t : Ptr) : Prop := m.norm p = t ∧ m.commit p true = m

section
variable {m m₁ : Mem} {p t : Ptr}

theorem ReadsAs.blk (m : Mem) (b off : Nat) (s : PtrSub) : ReadsAs m (.blk b off s) (.blk b off s) :=
  ⟨rfl, by simp [Mem.commit]⟩

/-- An ambiguity whose class has a choice records none. -/
theorem commit_of_choice {b₁ b₂ i : Nat} {s : PtrSub} {c : Bool} (h : m.choiceOf i ≠ none) :
    m.commit (.amb b₁ b₂ i s) c = m := by
  simp [Mem.commit, h]

/-- A commit of an ambiguity whose class has no choice yet records one. -/
theorem choiceOf_commit_none {b₁ b₂ i : Nat} {s : PtrSub} {c : Bool} (h : m.choiceOf i = none) :
    (m.commit (.amb b₁ b₂ i s) c).choiceOf i = some c := by
  have h' : m.ambChoice (m.ambRep i) = none := h
  simp [Mem.commit, Mem.choiceOf, h']

/-- An access through `p` records no choice exactly when `p` is no
ambiguity or its class has one. -/
theorem commit_eq_self_iff {c : Bool} :
    m.commit p c = m ↔ ∀ b₁ b₂ i s, p = .amb b₁ b₂ i s → m.choiceOf i ≠ none := by
  constructor
  · intro h b₁ b₂ i s hp hn
    subst hp
    have := congrArg (fun m : Mem => m.choiceOf i) h
    simp only [choiceOf_commit_none hn] at this
    exact absurd this.symm (by simp [hn])
  · intro h
    cases p with
    | amb b₁ b₂ i s => exact commit_of_choice (h _ _ _ _ rfl)
    | _ => rfl

theorem ReadsAs.shape (h : ReadsAs m p t) (hs : Shape m m₁) : ReadsAs m₁ p t := by
  obtain ⟨hn, hc⟩ := h
  have hch : ∀ i, m₁.choiceOf i = m.choiceOf i := hs.choiceOf
  refine ⟨?_, ?_⟩
  · rw [← hn]
    cases p with
    | amb b₁ b₂ i s => simp only [Mem.norm, hch, hs.alive, hs.size]
    | _ => rfl
  · rw [commit_eq_self_iff] at hc ⊢
    intro b₁ b₂ i s hp; rw [hch]; exact hc b₁ b₂ i s hp

/-- **A read through `p` is the read at `t`**, when `p` reads as `t`
(`Mem.Load` takes the pointer only as memory reads it, and commits it). -/
theorem load_readsAs {b off : Nat} {s : PtrSub} (h : ReadsAs m p (.blk b off s)) {c : Chunk} {al : Nat}
    {b' : BlockId} {off' : Nat} {m' : Mem} {v : Val} :
    m.Load c al p b' off' m' v ↔ m.Load c al (.blk b off s) b' off' m' v := by
  obtain ⟨hn, hc⟩ := h
  have hc' : m.commit (.blk b off s) true = m := by simp [Mem.commit]
  constructor
  · rintro ⟨hr, hb, hd⟩; rw [hn] at hr; exact ⟨hr, hb, by rw [hc']; rwa [hc] at hd⟩
  · rintro ⟨hr, hb, hd⟩; exact ⟨by rw [hn]; simpa [Mem.norm] using hr, hb, by rw [hc]; rwa [hc'] at hd⟩

theorem loadV_readsAs {b off : Nat} {s : PtrSub} (h : ReadsAs m p (.blk b off s)) {c : Chunk} {al : Nat}
    {b' : BlockId} {off' : Nat} {m' : Mem} {v : Val} :
    m.LoadV c al p b' off' m' v ↔ m.LoadV c al (.blk b off s) b' off' m' v := by
  have hch : ∀ {s' al' b'' off'' m'' v'}, Mem.LoadChar m s' al' p b'' off'' m'' v' ↔
      Mem.LoadChar m s' al' (.blk b off s) b'' off'' m'' v' := by
    intro s' al' b'' off'' m'' v'
    constructor
    · intro hl; cases hl with
      | load hl hv => exact .load ((load_readsAs h).1 hl) hv
      | regLike hl hb hr => exact .regLike ((load_readsAs h).1 hl) hb hr
      | undef hl hb hu => exact .undef ((load_readsAs h).1 hl) hb hu
      | pick hl hb hr hu => exact .pick ((load_readsAs h).1 hl) hb hr hu
    · intro hl; cases hl with
      | load hl hv => exact .load ((load_readsAs h).2 hl) hv
      | regLike hl hb hr => exact .regLike ((load_readsAs h).2 hl) hb hr
      | undef hl hb hu => exact .undef ((load_readsAs h).2 hl) hb hu
      | pick hl hb hr hu => exact .pick ((load_readsAs h).2 hl) hb hr hu
  constructor
  · intro hl; cases hl with
    | char hl => exact .char (hch.1 hl)
    | wide hw h₁ hx hp h₂ =>
      exact .wide hw ((load_readsAs h).1 h₁) hx hp ((load_readsAs (h.shape (Shape.pickAt hp))).1 h₂)
    | other hc h₁ hi => exact .other hc ((load_readsAs h).1 h₁) hi
  · intro hl; cases hl with
    | char hl => exact .char (hch.2 hl)
    | wide hw h₁ hx hp h₂ =>
      exact .wide hw ((load_readsAs h).2 h₁) hx hp ((load_readsAs (h.shape (Shape.pickAt hp))).2 h₂)
    | other hc h₁ hi => exact .other hc ((load_readsAs h).2 h₁) hi

end

/-- The syntax and numbers of the read `*I`: `I` is
`.ptrIncDec pre inc lv sz` on the pointer variable `lv` whose cell, at
block `bx` with alignment `al`, holds `q`, moved to `q'` (`PRd.Src`); the
object read is at offset `off` of block `bo`, read with chunk `.int n sg`
at alignment `alR`, holding `c`. -/
structure PRd where
  lv : Ast.Expr
  pre : Bool
  inc : Bool
  sz : Nat
  tyI : QualType
  catI : ValueCat
  locI : SrcPos
  sb : Bool
  tL : QualType
  lL : SrcPos
  cst : Bool
  fe : Bool
  rp : List ConvKind
  tC : QualType
  catC : ValueCat
  lC : SrcPos
  bx : BlockId
  al : Nat
  q : Ptr
  q' : Ptr
  bo : BlockId
  off : Nat
  n : Nat
  sg : Bool
  alR : Nat
  c : Int

namespace PRd
variable (S : PRd)

/-- `I`. -/
abbrev I : Ast.Expr := .mk (.ptrIncDec S.pre S.inc S.lv S.sz) S.tyI S.catI S.locI
/-- `*I`. -/
abbrev Lx : Ast.Expr := .mk (.deref S.I S.sb) S.tL .lvalue S.lL
/-- The read's node. -/
abbrev nL : ExprNode := .conv .lvalue S.Lx S.cst S.fe S.rp
/-- `*I`, read. -/
abbrev Lc : Ast.Expr := .mk S.nL S.tC S.catC S.lC
/-- `I`'s value. -/
abbrev vI : Ptr := if S.pre then S.q' else S.q
/-- `I`'s pending store. -/
abbrev iP : PendStore := ptrIncPend S.bx S.q'
/-- The object read. -/
abbrev t : Ptr := .blk S.bo S.off .whole
/-- The memory after `I`'s store. -/
abbrev mS (m : Mem) : Mem := storePtrMem m S.bx 0 S.q'
/-- `I`'s displacement. -/
abbrev k : Int := incBy S.inc S.sz
/-- The memory after `I`'s arithmetic: `q`'s ambiguity class, if any,
committed as the arithmetic commits it (`Mem.commitAdd`, `Red.ptrIncDec`). -/
abbrev mC (m : Mem) : Mem := m.commitAdd S.q S.k
/-- The read's touch in `M`. -/
abbrev touch (M : Mem) : Touch :=
  ⟨false, S.bo, S.off, (Chunk.int S.n S.sg).size, false, false, MemberRepr M S.bo S.off S.Lx,
    touchKindAt M S.bo S.off (.int S.n S.sg) S.Lx⟩

/-- The forms of `I`'s operand, its variable: the source or its cell. -/
abbrev VK (k : RExpr) : Prop := k = .src S.lv ∨ k = .loc (.blk S.bx 0 .whole) []

/-- **The read's pointer in `M`**: `q` points to offset `o` of the live
object `bo` (`PtrTo`: memory reads it as that block pointer, or it is an
ambiguity at the start of `bo` with no choice yet); `I`'s displacement
`k`, nonzero unless `q` is the literal, moves it to the block pointer
`q' = .blk bo (o + k)`, inside the object or one past it; a decrement
commits nothing (`0 < k ∨ mC M = M`); the object read is at `I`'s
value's offset, `o` (postfix) or `o + k` (prefix). -/
def Src (M : Mem) : Prop :=
  ∃ o blk, PtrTo M S.q S.bo o ∧ M.blocks S.bo = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧
    o ≤ blk.size ∧ 0 ≤ (o : Int) + S.k ∧ (o : Int) + S.k ≤ blk.size ∧ (S.k ≠ 0 ∨ S.q = .blk S.bo o .whole) ∧
    (0 < S.k ∨ S.mC M = M) ∧
    S.q' = .blk S.bo ((o : Int) + S.k).toNat .whole ∧ S.off = if S.pre then ((o : Int) + S.k).toNat else o

/-- **The facts of a memory `M` the read is evaluated in**, `I`'s store
of status `s`: the read's object holds `c`; while the store is inside
the form (`pre`, `inn`; `out` is made, or lifted out of the form), `I`'s
cell is a slot; before `I`'s node steps (`pre`), the cell holds `q`, with
the read's pointer facts (`Src`); after (`inn`, `out`), memory reads
`I`'s value as the object's location, committing nothing (`ReadsAs`). -/
structure Mf (M : Mem) (s : PSt) : Prop where
  cell : cellValAt M S.bo S.off S.n S.sg S.alR = some S.c
  slot : s ≠ .out → SlotAt M S.bx 0 8 S.al
  pc : s = .pre → ptrCellAt M S.bx 0 S.al = some S.q
  src : s = .pre → S.Src M
  loc : s ≠ .pre → ReadsAs M S.vI S.t

end PRd

/-- **The syntactic premises of the read**: `I`'s variable is a
non-volatile pointer variable of block `bx`; the object read is not
`I`'s variable; a non-volatile integer lvalue of `n` bytes. -/
structure PRd.OK (L : Linked) (a : Act) (S : PRd) : Prop where
  var : ∃ rr t l, S.lv = .mk (.var rr) t .lvalue l ∧ refBlock ⟨L, a⟩ rr = some S.bx ∧ declVol ⟨L, a⟩ rr = false ∧
    t.quals.volatile = false ∧ accessOf L.target (L.enums a.unit) t = some (.ptr, S.al)
  ne : S.bo ≠ S.bx
  vol : volFree ⟨L, a⟩ S.Lx = true
  tvol : S.tL.quals.volatile = false
  tint : ∃ k, S.tL.ty = .int k
  acc : accessOf L.target (L.enums a.unit) S.tL = some (.int S.n S.sg, S.alR)

/-! ### The forms -/

section
variable (S : PRd)

/-- The forms of `I`. -/
inductive IRd : RExpr → PSt → Prop
  | src : IRd (.src S.I) .pre
  | node {kl} : S.VK kl → IRd (.op (.ptrIncDec S.pre S.inc S.lv S.sz) S.tyI [kl]) .pre
  | pend {fp} : BlkIn S.bx fp → IRd (.pend S.iP (.val (.ptr S.vI) fp)) .inn
  | val {fp} : BlkIn S.bx fp → IRd (.val (.ptr S.vI) fp) .out

/-- The forms of `*I`. -/
inductive DRd : RExpr → PSt → Prop
  | src : DRd (.src S.Lx) .pre
  | node {k s} : IRd S k s → DRd (.op (.deref S.I S.sb) S.tL [k]) s
  | loc {fp} : BlkIn S.bx fp → DRd (.loc S.vI fp) .out
  | pend {k} : DRd k .out → DRd (.pend S.iP k) .inn

/-- The forms of `*I` read. -/
inductive RRd : RExpr → PSt → Prop
  | src : RRd (.src S.Lc) .pre
  | node {k s} : DRd S k s → RRd (.op S.nL S.tC [k]) s
  | val {fp} : TIn S.bx S.bo fp → RRd (.val (.int S.c) fp) .out
  | pend {k} : RRd k .out → RRd (.pend S.iP k) .inn

end

/-! ### The work left -/

/-- In `I`. -/
def irW (h : Nat) (lv : Ast.Expr) : RExpr → Nat
  | .src _ => ew lv + h + 5
  | .op _ _ [k] => W k + h + 4
  | .pend _ _ => h + 3
  | _ => 0

/-- In `*I`. -/
def drW (h : Nat) (lv : Ast.Expr) : RExpr → Nat
  | .src _ => ew lv + h + 7
  | .op _ _ [k] => irW h lv k + 1
  | .pend _ k => drW h lv k + h + 2
  | _ => 0

/-- In `*I` read. -/
def rrW (h : Nat) (lv : Ast.Expr) : RExpr → Nat
  | .src _ => ew lv + h + 9
  | .op _ _ [k] => drW h lv k + 1
  | .pend _ k => rrW h lv k + h + 1
  | _ => 0

/-! ### Facts of the memory -/

section
variable {m m₁ : Mem}

theorem blocks_commitAdd (m : Mem) (q : Ptr) (k : Int) : (m.commitAdd q k).blocks = m.blocks := by
  unfold Mem.commitAdd; split
  · rfl
  · exact PtrTo.commit_blocks _ _ _

theorem commitAdd_eta (m : Mem) (q : Ptr) (k : Int) :
    m.commitAdd q k = { m with ambChoice := (m.commitAdd q k).ambChoice } := by
  unfold Mem.commitAdd; split
  · rfl
  · exact commit_eq _ _ _

theorem cellValAt_commitAdd (q : Ptr) (k : Int) (x : BlockId) (o n : Nat) (s : Bool) (al : Nat) :
    cellValAt (m.commitAdd q k) x o n s al = cellValAt m x o n s al := by
  simp only [cellValAt, blocks_commitAdd]

theorem ptrCellAt_commitAdd (q : Ptr) (k : Int) (x : BlockId) (o al : Nat) :
    ptrCellAt (m.commitAdd q k) x o al = ptrCellAt m x o al := by
  simp only [ptrCellAt, blocks_commitAdd]

theorem slotAt_commitAdd {q : Ptr} {k : Int} {b off n al : Nat} :
    SlotAt (m.commitAdd q k) b off n al ↔ SlotAt m b off n al := by
  rw [commitAdd_eta]; rfl

theorem slotAt_commit' {q : Ptr} {c : Bool} {b off n al : Nat} :
    SlotAt (m.commit q c) b off n al ↔ SlotAt m b off n al := by
  rw [commit_eq]; rfl

theorem cellAt_commit {q : Ptr} {c : Bool} {b n al : Nat} : CellAt (m.commit q c) b n al ↔ CellAt m b n al := by
  rw [commit_eq]; rfl

theorem cellAt_commitAdd {q : Ptr} {k : Int} {b n al : Nat} : CellAt (m.commitAdd q k) b n al ↔ CellAt m b n al := by
  rw [commitAdd_eta]; rfl

/-- A store and a commit are made in either order. -/
theorem commit_setMem (p : Ptr) (c : Bool) (b : BlockId) (off : Nat) (bs : List AByte) :
    (setMem m b off bs).commit p c = setMem (m.commit p c) b off bs := by
  unfold VerifiedCC.Logic.setMem
  rw [PtrTo.commit_blocks]
  cases m.blocks b with
  | none => rfl
  | some blk =>
    cases p with
    | amb b₁ b₂ i s =>
      simp only [Mem.commit, Mem.update, Mem.choiceOf]
      by_cases hc : m.ambChoice (m.ambRep i) = none <;> simp [hc] <;> rfl
    | _ => rfl

theorem commitAdd_setMem (q : Ptr) (k : Int) (b : BlockId) (off : Nat) (bs : List AByte) :
    (setMem m b off bs).commitAdd q k = setMem (m.commitAdd q k) b off bs := by
  unfold Mem.commitAdd; split
  · rfl
  · exact commit_setMem _ _ _ _ _

/-- A class with a choice keeps it through a commit. -/
theorem choiceOf_commit_of_ne_none {p : Ptr} {c : Bool} {i : Nat} (h : m.choiceOf i ≠ none) :
    (m.commit p c).choiceOf i = m.choiceOf i := by
  cases p with
  | amb b₁ b₂ j s =>
    simp only [Mem.commit]; split
    · rename_i hj
      simp only [Mem.choiceOf] at hj h ⊢
      split
      · rename_i he; rw [he] at h; exact absurd hj h
      · rfl
    · rfl
  | _ => rfl

/-- A commit to the second block leaves a class as it was or commits it to
its second block. -/
theorem choiceOf_commit_true (p : Ptr) (i : Nat) :
    (m.commit p true).choiceOf i = m.choiceOf i ∨ (m.commit p true).choiceOf i = some true := by
  cases p with
  | amb b₁ b₂ j s =>
    simp only [Mem.commit]; split
    · simp only [Mem.choiceOf]; split
      · exact .inr rfl
      · exact .inl rfl
    · exact .inl rfl
  | _ => exact .inl rfl

theorem commit_amb_none {b₁ b₂ i : Nat} {s : PtrSub} {c : Bool} (h : m.ambChoice (m.ambRep i) = none) :
    m.commit (.amb b₁ b₂ i s) c = { m with ambChoice := fun x => if x = m.ambRep i then some c else m.ambChoice x } := by
  simp [Mem.commit, Mem.choiceOf, h]

theorem commit_true_comm_none {b₁ b₂ b₁' b₂' i j : Nat} {s s' : PtrSub} (hi : m.choiceOf i = none)
    (hj : m.choiceOf j = none) :
    (m.commit (.amb b₁ b₂ i s) true).commit (.amb b₁' b₂' j s') true =
      (m.commit (.amb b₁' b₂' j s') true).commit (.amb b₁ b₂ i s) true := by
  have hi' : m.ambChoice (m.ambRep i) = none := hi
  have hj' : m.ambChoice (m.ambRep j) = none := hj
  rw [commit_amb_none hi', commit_amb_none hj']
  by_cases hij : m.ambRep j = m.ambRep i
  · rw [commit_of_choice (by simp [Mem.choiceOf, hij]), commit_of_choice (by simp [Mem.choiceOf, hij])]
    simp only [hij]
  · rw [commit_amb_none (by simp [hij, hj']), commit_amb_none (by simp [Ne.symm hij, hi'])]
    congr 1; funext x
    by_cases h1 : x = m.ambRep i <;> by_cases h2 : x = m.ambRep j <;> simp_all

/-- **Two commits to the second block are made in either order.** -/
theorem commit_true_comm (p q : Ptr) : (m.commit p true).commit q true = (m.commit q true).commit p true := by
  cases p with
  | amb b₁ b₂ i s =>
    cases q with
    | amb b₁' b₂' j s' =>
      by_cases hi : m.choiceOf i ≠ none
      · have e1 : m.commit (.amb b₁ b₂ i s) true = m := commit_of_choice hi
        have e2 : (m.commit (.amb b₁' b₂' j s') true).commit (.amb b₁ b₂ i s) true =
            m.commit (.amb b₁' b₂' j s') true := commit_of_choice (by rw [choiceOf_commit_of_ne_none hi]; exact hi)
        rw [e1, e2]
      by_cases hj : m.choiceOf j ≠ none
      · have e1 : m.commit (.amb b₁' b₂' j s') true = m := commit_of_choice hj
        have e2 : (m.commit (.amb b₁ b₂ i s) true).commit (.amb b₁' b₂' j s') true =
            m.commit (.amb b₁ b₂ i s) true := commit_of_choice (by rw [choiceOf_commit_of_ne_none hj]; exact hj)
        rw [e2, e1]
      simp only [ne_eq, Decidable.not_not] at hi hj
      exact commit_true_comm_none hi hj
    | _ => simp only [Mem.commit] <;> rfl
  | _ => simp only [Mem.commit] <;> rfl

theorem Shape.setMem (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) : Shape m (setMem m b off bs) := by
  unfold VerifiedCC.Logic.setMem; split
  · exact Shape.update ‹_› (by simp [Mem.setBytes]) (by simp [Mem.setBytes])
  · exact .refl _

theorem ReadsAs.setMem {p t : Ptr} (h : ReadsAs m p t) (b : BlockId) (off : Nat) (bs : List AByte) :
    ReadsAs (setMem m b off bs) p t := h.shape (Shape.setMem _ _ _ _)

/-- **A pointer memory reads as a literal still does after a commit.** -/
theorem ReadsAs.commit {p t : Ptr} (h : ReadsAs m p t) (p' : Ptr) (c : Bool) : ReadsAs (m.commit p' c) p t := by
  obtain ⟨hn, hc⟩ := h
  have hc' := (commit_eq_self_iff (c := true)).1 hc
  refine ⟨?_, ?_⟩
  · rw [← hn]
    cases p with
    | amb b₁ b₂ i s =>
      simp only [Mem.norm, choiceOf_commit_of_ne_none (hc' _ _ _ _ rfl), PtrTo.commit_aliveB, PtrTo.commit_blockSize]
    | _ => rfl
  · rw [commit_eq_self_iff]
    intro b₁ b₂ i s hp
    rw [choiceOf_commit_of_ne_none (hc' _ _ _ _ hp)]; exact hc' _ _ _ _ hp

theorem ReadsAs.commitAdd {p t : Ptr} (h : ReadsAs m p t) (q : Ptr) (k : Int) : ReadsAs (m.commitAdd q k) p t := by
  unfold Mem.commitAdd; split
  · exact h
  · exact h.commit _ _

end

namespace PRd
variable {S : PRd} {m m₁ : Mem}

/-- **A committing increment moves up** (lemma (b) of the rule's
documentation): `I`'s arithmetic changes nothing, or `k > 0` and it
commits `q`'s class to the second block. -/
theorem Src.mC_cases (h : S.Src m) : S.mC m = m ∨ (0 < S.k ∧ S.mC m = m.commit S.q true) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hkc, -⟩ := h
  rcases hkc with hk | e
  · exact .inr ⟨hk, by simp [PRd.mC, Mem.commitAdd, show S.k ≠ 0 by omega, hk]⟩
  · exact .inl e

/-- An ambiguity with no choice in `Src` is at the start of its second
block, the object read, with `.whole` provenance, and moves up. -/
theorem Src.amb_none (h : S.Src m) {b₁ b₂ i : Nat} {s : PtrSub} (hq : S.q = .amb b₁ b₂ i s)
    (hc : m.choiceOf i = none) :
    S.bo = b₂ ∧ s = .whole ∧ 0 < S.k ∧ m.aliveB b₂ = true ∧ S.q' = .blk b₂ S.k.toNat .whole ∧
      S.off = if S.pre then S.k.toNat else 0 := by
  obtain ⟨o, blk, hto, hb, hal, -, -, h0, hle, hkq, hkc, hq', hoff⟩ := h
  have hk0 : S.k ≠ 0 := by rcases hkq with hk | hk; exact hk; rw [hq] at hk; cases hk
  have hk : 0 < S.k := by
    rcases hkc with hk | e
    · exact hk
    · exfalso
      have := (commit_eq_self_iff (m := m) (c := decide (0 < S.k))).1
        (by simpa [PRd.mC, Mem.commitAdd, hk0] using e) b₁ b₂ i s hq
      exact this hc
  have hlive : m.aliveB S.bo = true := by simp [Mem.aliveB, hb, hal]
  have hsz : blk.size = m.blockSize S.bo := by simp [Mem.blockSize, hb]
  rw [hq] at hto
  rcases hto with hn | ⟨rfl, b₁', i', -, he, -⟩
  · simp only [Mem.norm, hc] at hn
    split at hn
    · split at hn
      · cases hn
      · obtain ⟨rfl, rfl, rfl⟩ : b₂ = S.bo ∧ 0 = o ∧ s = .whole := by simpa using hn
        refine ⟨rfl, rfl, hk, hlive, by rw [hq']; simp, by rw [hoff]; simp⟩
    · obtain ⟨rfl, rfl⟩ : b₁ = S.bo ∧ m.blockSize b₁ = o := by simpa using hn
      exfalso; rw [hsz] at hle; omega
  · simp only [Ptr.amb.injEq] at he
    obtain ⟨-, rfl, -, rfl⟩ := he
    exact ⟨rfl, rfl, hk, hlive, by rw [hq']; simp, by rw [hoff]; simp⟩

/-- **The arithmetic's step**: `Mem.PtrAdd` on `q` as memory reads it
makes `q'`, and only `q'`. -/
theorem Src.ptrAdd_eq (h : S.Src m) {r : Ptr} (hr : m.PtrAdd (m.norm S.q) S.k r) : r = S.q' := by
  obtain ⟨o, blk, hto, hb, hal, -, -, h0, hle, hk, -, hq', -⟩ := h
  rcases (hto.ptrAdd hb hal h0 hle hr).1 with rfl | ⟨hk0, rfl⟩
  · exact hq'.symm
  · rcases hk with hk | hq
    · exact absurd hk0 hk
    · rw [hq', hk0, hq]; simp

theorem Src.ptrAdd (h : S.Src m) : m.PtrAdd (m.norm S.q) S.k S.q' := by
  have h' := h
  obtain ⟨o, blk, hto, hb, hal, hob, ho, h0, hle, -⟩ := h
  obtain ⟨r, hr⟩ := hto.ptrAdd_exists hb hal hob ho h0 hle
  rw [← h'.ptrAdd_eq hr]; exact hr

/-- **After `I`'s arithmetic, memory reads `I`'s value as the object's
location**, committing nothing. -/
theorem Src.readsAs (h : S.Src m) : ReadsAs (S.mC m) S.vI S.t := by
  have h' := h
  obtain ⟨o, blk, hto, hb, hal, -, -, h0, hle, hkq, hkc, hq', hoff⟩ := h'
  by_cases hp : S.pre
  · simp only [PRd.vI, PRd.t, hp, ↓reduceIte] at hoff ⊢
    rw [hq', hoff]; exact ReadsAs.blk _ _ _ _
  · simp only [PRd.vI, PRd.t, hp, ↓reduceIte, Bool.false_eq_true] at hoff ⊢
    rw [hoff]
    cases hq : S.q with
    | blk b off s =>
      rw [hq] at hto
      rcases hto with hn | ⟨-, _, _, _, he, -⟩
      · simp only [Mem.norm] at hn; rw [hn]
        have : S.mC m = m := by simp [PRd.mC, hq, Mem.commitAdd, Mem.commit]
        rw [this]; exact ReadsAs.blk _ _ _ _
      · cases he
    | addr a => rw [hq] at hto; rcases hto with hn | ⟨-, _, _, _, he, -⟩ <;> simp_all [Mem.norm]
    | amb b₁ b₂ i s =>
      by_cases hc : m.choiceOf i = none
      · obtain ⟨rfl, rfl, hk, -, -, hoff'⟩ := h.amb_none hq hc
        have hmc : S.mC m = m.commit (.amb b₁ S.bo i .whole) true := by
          rw [← hq]; simp [PRd.mC, Mem.commitAdd, show S.k ≠ 0 by omega, hk]
        simp only [hp, ↓reduceIte, Bool.false_eq_true] at hoff'
        rw [hoff'] at hoff
        rw [hmc, ← hoff]
        have hc' := choiceOf_commit_none (m := m) (b₁ := b₁) (b₂ := S.bo) (s := .whole) (c := true) hc
        exact ⟨by simp [Mem.norm, hc'], commit_of_choice (by rw [hc']; simp)⟩
      · have hmc : S.mC m = m := by
          show m.commitAdd S.q S.k = m
          rw [hq]; unfold Mem.commitAdd; split
          · rfl
          · exact commit_of_choice hc
        rw [hmc]
        rw [hq] at hto
        rcases hto with hn | ⟨-, _, _, _, he, hc'⟩
        · exact ⟨hn, commit_of_choice hc⟩
        · simp only [Ptr.amb.injEq] at he; obtain ⟨-, -, rfl, -⟩ := he; exact absurd hc' hc

/-- **The read's pointer facts survive a commit to the second block**
(the other read's, `Src.mC_cases`). -/
theorem Src.commit_true (h : S.Src m) (p : Ptr) : S.Src (m.commit p true) := by
  have h' := h
  obtain ⟨o, blk, hto, hb, hal, hob, ho, h0, hle, hkq, hkc, hq', hoff⟩ := h'
  have hkc' : 0 < S.k ∨ S.mC (m.commit p true) = m.commit p true := by
    rcases hkc with hk | e
    · exact .inl hk
    · right
      show (m.commit p true).commitAdd S.q S.k = m.commit p true
      have e' : m.commitAdd S.q S.k = m := e
      unfold Mem.commitAdd at e' ⊢
      by_cases hk0 : S.k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte] at e' ⊢
        rw [commit_eq_self_iff] at e' ⊢
        intro b₁ b₂ i s hq
        rw [choiceOf_commit_of_ne_none (e' _ _ _ _ hq)]; exact e' _ _ _ _ hq
  refine ⟨o, blk, ?_, by rw [PtrTo.commit_blocks]; exact hb, hal, hob, ho, h0, hle, hkq, hkc', hq', hoff⟩
  cases hq : S.q with
  | amb b₁ b₂ i s =>
    rw [hq] at hto
    by_cases hc : m.choiceOf i = none
    · obtain ⟨rfl, rfl, -, hlive, -⟩ := h.amb_none hq hc
      have ho0 : o = 0 := by
        rcases hto with hn | ⟨e, -⟩
        · simp only [Mem.norm, hc] at hn
          split at hn
          · split at hn
            · cases hn
            · simp at hn; omega
          · rename_i h2; simp [hlive] at h2
        · exact e
      subst ho0
      rcases choiceOf_commit_true (m := m) p i with e | e
      · exact hto.mono (fun _ _ _ _ he => by cases he; exact e) (by rw [PtrTo.commit_aliveB]; exact id)
          (PtrTo.commit_blockSize _ _ _ _) (fun _ _ _ _ _ => ⟨fun h => by rw [PtrTo.commit_aliveB]; exact h,
            fun h => by rw [PtrTo.commit_aliveB]; exact h⟩)
      · exact .inl (by simp [Mem.norm, e])
    · exact hto.mono (fun _ _ _ _ he => by cases he; exact choiceOf_commit_of_ne_none hc)
        (by rw [PtrTo.commit_aliveB]; exact id) (PtrTo.commit_blockSize _ _ _ _)
        (fun _ _ _ _ _ => ⟨fun h => by rw [PtrTo.commit_aliveB]; exact h, fun h => by rw [PtrTo.commit_aliveB]; exact h⟩)
  | _ =>
    rw [hq] at hto
    exact hto.mono (fun _ _ _ _ he => by cases he) (by rw [PtrTo.commit_aliveB]; exact id)
      (PtrTo.commit_blockSize _ _ _ _) (fun _ _ _ _ he => by cases he)

theorem Src.commitAdd_true (h : S.Src m) {q : Ptr} {k : Int} (hk : m.commitAdd q k = m ∨ m.commitAdd q k = m.commit q true) :
    S.Src (m.commitAdd q k) := by
  rcases hk with e | e <;> rw [e]
  · exact h
  · exact h.commit_true q

/-- The read's pointer facts survive a store to a block other than the
object's. -/
theorem Src.setMem (h : S.Src m) {b : BlockId} (hb : S.bo ≠ b) (off : Nat) (bs : List AByte) :
    S.Src (setMem m b off bs) := by
  obtain ⟨o, blk, hto, hbk, hal, hob, ho, h0, hle, hkq, hkc, hq', hoff⟩ := h
  refine ⟨o, blk, hto.shape (Shape.setMem _ _ _ _), by rw [setMem_blocks_ne hb]; exact hbk, hal, hob, ho, h0, hle,
    hkq, ?_, hq', hoff⟩
  rcases hkc with hk | e
  · exact .inl hk
  · right; simp only [PRd.mC] at e ⊢; rw [commitAdd_setMem, e]

/-- The read's pointer facts survive revealing addresses. -/
theorem Src.revealMore (h : S.Src m) (hr : Mem.RevealMore m m₁) : S.Src m₁ := by
  obtain ⟨o, blk, hto, hbk, hal, hob, ho, h0, hle, hkq, hkc, hq', hoff⟩ := h
  have hs := Shape.revealMore hr
  rcases (shapeLE_revealMore hr S.bo).core with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, e1, e2, e3, e4, -, -⟩
  · rw [hbk] at h₂; cases h₂
  · rw [hbk] at h₂; cases h₂
    refine ⟨o, blk₁, hto.shape hs, h₁, by rw [e3]; exact hal, by simpa [Block.isObject, e4] using hob,
      by rw [e1]; exact ho, h0, by rw [e1]; exact hle, hkq, ?_, hq', hoff⟩
    rcases hkc with hk | e
    · exact .inl hk
    · right
      show m₁.commitAdd S.q S.k = m₁
      have e' : m.commitAdd S.q S.k = m := e
      unfold Mem.commitAdd at e' ⊢
      by_cases hk0 : S.k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte] at e' ⊢
        rw [commit_eq_self_iff] at e' ⊢
        intro b₁ b₂ i s hq; rw [hs.choiceOf]; exact e' _ _ _ _ hq

/-- **The literal case**: a block pointer `addPtr` moves. -/
theorem Src.of_addPtr {b o : Nat} (hq : S.q = .blk b o .whole) (h : addPtr m S.q S.k = some S.q') (hbo : S.bo = b)
    (hoff : S.off = if S.pre then ((o : Int) + S.k).toNat else o) : S.Src m := by
  rw [hq] at h
  obtain ⟨b', off', _, blk, he, hb, hal, hob, hoff', h0, h1, e⟩ := addPtr_some h
  cases he
  subst hbo
  refine ⟨o, blk, by rw [hq]; exact PtrTo.blk _ _, hb, hal, hob, hoff', h0, h1, .inr hq,
    .inr (by simp [PRd.mC, hq, Mem.commitAdd, Mem.commit]), e, hoff⟩

end PRd

section
variable {L : Linked} {a : Act} {S : PRd}

theorem PRd.Mf.out {M : Mem} {s : PSt} (h : S.Mf M s) (hs : s ≠ .pre) : S.Mf M .out :=
  ⟨h.cell, fun h => absurd rfl h, fun h => (by cases h), fun h => (by cases h), fun _ => h.loc hs⟩

/-- **The facts after `I`'s arithmetic**, its store deferred (`inn`) or made later. -/
theorem PRd.Mf.commit {M : Mem} (h : S.Mf M .pre) {s : PSt} (hs : s ≠ .pre) : S.Mf (S.mC M) s where
  cell := by rw [cellValAt_commitAdd]; exact h.cell
  slot := fun _ => slotAt_commitAdd.2 (h.slot (by decide))
  pc := fun e => absurd e hs
  src := fun e => absurd e hs
  loc := fun _ => (h.src rfl).readsAs

/-- The facts survive a commit to the second block. -/
theorem PRd.Mf.commit_true {M : Mem} {s : PSt} (h : S.Mf M s) (p : Ptr) : S.Mf (M.commit p true) s where
  cell := by rw [cellValAt_commit]; exact h.cell
  slot := fun e => slotAt_commit'.2 (h.slot e)
  pc := fun e => by rw [ptrCellAt_commit]; exact h.pc e
  src := fun e => (h.src e).commit_true p
  loc := fun e => (h.loc e).commit p true

/-- `I`'s operand, in any memory. -/
theorem PRd.OK.pe (hS : S.OK L a) {M : Mem} {k : RExpr} (hk : S.VK k) : PE ⟨L, a⟩ M S.lv k := by
  obtain ⟨rr, t, l, he, hb, -⟩ := hS.var
  rcases hk with rfl | rfl
  · rw [he]; exact .src (.inr (.inl ⟨rr, t, l, rfl, by simp [hb]⟩))
  · rw [he]; exact .loc hb

theorem PRd.OK.vk (hS : S.OK L a) {M : Mem} {k : RExpr} (hk : PE ⟨L, a⟩ M S.lv k) : S.VK k := by
  obtain ⟨rr, t, l, he, hb, -⟩ := hS.var
  rw [he] at hk
  rcases hk.var_cases with h | ⟨b, hb', h⟩
  · exact .inl (by rw [h, he])
  · rw [hb] at hb'; cases hb'; exact .inr h

end

/-! ### `I` -/

section
variable {L : Linked} {a : Act} {S : PRd}

/-- **`I`'s node in `m`**, its pointer possibly an ambiguity: `lhs` is a
non-volatile pointer variable whose cell `b`, a slot, holds `q`; in `m`
and every memory with more addresses revealed, the arithmetic
(`Mem.PtrAdd` on `q` as memory reads it) makes `q'`, and in `m` only `q'`. -/
structure PIncA (X : Ctx) (m : Mem) (lhs : Ast.Expr) (inc : Bool) (sz b al : Nat) (q q' : Ptr) : Prop where
  var : ∃ rr t l, lhs = .mk (.var rr) t .lvalue l ∧ refBlock X rr = some b ∧ declVol X rr = false ∧
    t.quals.volatile = false ∧ accessOf X.L.target (X.L.enums X.act.unit) t = some (.ptr, al)
  cell : ptrCellAt m b 0 al = some q
  slot : SlotAt m b 0 8 al
  addR : ∀ m₁, Mem.RevealMore m m₁ → m₁.PtrAdd (m₁.norm q) (incBy inc sz) q'
  uniq : ∀ r, m.PtrAdd (m.norm q) (incBy inc sz) r → r = q'

section
variable {X : Ctx} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {sz b al : Nat} {q q' : Ptr}

/-- **The step of the node that makes a value**: the read, the arithmetic
with its commit, and the store. -/
theorem PIncA.red_val (h : PIncA X m lhs inc sz b al q q') {pre : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.ptrIncDec pre inc lhs sz) ty [kk]) m (.val v' fp') m') :
    v' = .ptr (if pre then q' else q) ∧ m' = storePtrMem (m.commitAdd q (incBy inc sz)) b 0 q' ∧
      fp'.getLast? = some (ptrIncTouch lhs b) ∧ BlkIn b fp' := by
  have hcell := h.cell
  have hslot := h.slot
  have huniq := h.uniq
  obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
  cases hred
  case ptrIncDec =>
    have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) (Expr.mk _ t _ _).ty = some _›
    have hload := ‹m.LoadV _ _ _ _ _ _ _›
    have hpa := ‹Mem.PtrAdd _ _ _ _›
    have hst := ‹Mem.Store _ _ _ _ _ _ _ _›
    simp only [Ast.Expr.ty] at hacc
    rw [ha] at hacc; cases hacc
    obtain ⟨b'', hb'', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb''; cases hb''; cases hkk
    obtain ⟨rfl, rfl, rfl, hx⟩ := loadV_ptrCellAt_inv (.inl rfl) hcell hload
    cases hx
    obtain rfl := huniq _ hpa
    obtain ⟨-, -, rfl⟩ := store_ptrCell_inv (slotAt_commitAdd.2 hslot) hst
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [ptrIncTouch, MemberRepr, memberPath, touchKindAt, rootedLv, touchKind, isPartLv, lvThrough, Chunk.isCplx]
    · intro t ht
      simp at ht
      rcases ht with rfl | rfl <;> rfl
  all_goals first
    | (cases hl; done)
    | (rename_i h; have := getElem_singleton_pend h; subst this; exact hl.not_pend.elim)

/-- The node with its operand evaluated has a step, in any memory where
the cell holds `q`, is a slot, and the arithmetic makes `q'`. -/
theorem PIncA.red_exists (h : PIncA X m lhs inc sz b al q q') {pre : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) (hd : kk.done.isSome) {m₁ : Mem} (hc : ptrCellAt m₁ b 0 al = some q)
    (hs : SlotAt m₁ b 0 8 al) (hpa : m₁.PtrAdd (m₁.norm q) (incBy inc sz) q') :
    ∃ r' m', Red X (.op (.ptrIncDec pre inc lhs sz) ty [kk]) m₁ r' m' := by
  obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
  obtain ⟨b', hb', rfl⟩ := hl.var_done hd
  rw [hb] at hb'; cases hb'
  exact ⟨_, _, .ptrIncDec (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha)
    (loadV_ptrCellAt (.inl rfl) hc) hpa (store_ptrCell (slotAt_commitAdd.2 hs) _)
    (not_writeClash_reads reads_nil _)⟩

/-- **The node is not undefined.** -/
theorem PIncA.not_redUB (h : PIncA X m lhs inc sz b al q q') {pre : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) : ¬ RedUB X (.op (.ptrIncDec pre inc lhs sz) ty [kk]) m := by
  have hcell := h.cell
  have hslot := h.slot
  have hadd := h.addR
  obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
  intro hu
  cases hu with
  | placed hrm hs hn =>
    exact hn (h.red_exists hl (hs.1 _ (by simp)) (ptrCellAt_revealMore hrm hcell)
      (slotAt_revealMore hrm hslot) (hadd _ hrm))
  | picked hrm hrc hpk =>
    obtain ⟨t', p, c', al', hrt, ha', -, hsz, hres⟩ := hrc
    rcases hl.var_cases with rfl | ⟨b'', hb'', rfl⟩
    · simp [readTarget] at hrt
    rw [hb] at hb''; cases hb''
    simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
    obtain ⟨rfl, rfl⟩ := hrt
    simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    have hc := hcell
    replace hc := ptrCellAt_revealMore hrm hc
    obtain ⟨blk, hblk, -, hw⟩ := ptrCellAt_some hc
    cases hpk with
    | mk hb₀ _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      rw [hblk] at hb₀; cases hb₀
      exact wholePtr_getBytes_ne_undef hw (i := i) (by simp only [Chunk.size] at hsz; omega) (by simpa using hu)
  | volObj hacc htv' hen hva hres hb₁ hvt hs =>
    rcases hl.var_cases with rfl | ⟨b', hb', rfl⟩
    · simp [accessed] at hacc
    rw [hb] at hb'; cases hb'
    simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    obtain ⟨blk, hbk, hok, -⟩ := hslot
    rw [hbk] at hb₁; cases hb₁
    exact not_volTouch (by simpa using namedObj_var hdv) hok.2.2.2.2.2.2.2 hvt
  | nullptrAccess hn =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [NullptrRedex] at hn
  | bitField _ hbf => cases hbf <;> cases hl
  | volBitField hba => rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [bfAccessed] at hba
  | volAgg hacc _ _ htc =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩
    · simp [accessed] at hacc
    simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [Ast.Expr.ty, accessOf] at htc ha
    revert ha htc; cases t.ty <;> simp [chunkOf]
  | volVa hva => simp [vaAccessed] at hva

/-- **The steps of `I`'s node**: the arithmetic's commit, and the store made
or deferred; the value's touches are to its variable's block. -/
theorem PIncA.red_node (h : PIncA X m lhs inc sz b al q q') {pre : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) {r' : RExpr} {m' : Mem} (hred : Red X (.op (.ptrIncDec pre inc lhs sz) ty [kk]) m r' m') :
    (∃ fp, BlkIn b fp ∧ r' = .val (.ptr (if pre then q' else q)) fp ∧
        m' = storePtrMem (m.commitAdd q (incBy inc sz)) b 0 q') ∨
      (∃ fp, BlkIn b fp ∧ r' = .pend (ptrIncPend b q') (.val (.ptr (if pre then q' else q)) fp) ∧
        m' = m.commitAdd q (incBy inc sz)) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -, hf⟩ := h.red_val hl hred
    exact .inl ⟨fp', hf, rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl', hf⟩ := h.red_val hl hin
      rw [hl'] at hlast
      cases hlast
      obtain ⟨blk, hb, -, -⟩ := h.slot
      have hb' : (m.commitAdd q (incBy inc sz)).blocks b = some blk := by rw [blocks_commitAdd]; exact hb
      simp only [ptrIncTouch] at hb₁ hb₂ ⊢
      rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
      rw [setMem_blocks_self hb'] at hb₂
      have hbe := Option.some.inj hb₂; subst hbe
      refine .inr ⟨fp₀, hf, ?_, setMem_revert hb' (ptrFrags_length _)⟩
      have := getBytes_setBytes_at blk 0 (ptrFrags q')
      rw [ptrFrags_length] at this
      simp [ptrIncPend, this, rmwNode]
    | pendLift _ hk => exact absurd (getElem_singleton_pend hk) (fun he => by subst he; exact hl.not_pend)
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

end

theorem PIncA.inert_node {L : Linked} {a : Act} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {sz b al : Nat} {q q' : Ptr}
    (h : PIncA ⟨L, a⟩ m lhs inc sz b al q q') {pre : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kk) : Inert L a m (.op (.ptrIncDec pre inc lhs sz) ty [kk]) := by
  have hcell := h.cell
  have hslot := h.slot
  have hadd := h.addR
  have hub := h.not_redUB (pre := pre) (ty := ty) hl
  obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by
      rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h <;> simp_all [Ast.Expr.ty]
    notVolRMWRedex := by
      rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [VolRMWRedex, Ast.Expr.ty, htv]
    notUB := hub
    slice := fun hs => h.red_exists hl (hs.1 _ (by simp)) hcell hslot (hadd _ .refl) }

/-- `I`'s node, before it steps. -/
theorem PRd.OK.pincA (hS : S.OK L a) {M : Mem} (hM : S.Mf M .pre) :
    PIncA ⟨L, a⟩ M S.lv S.inc S.sz S.bx S.al S.q S.q' where
  var := hS.var
  cell := hM.pc rfl
  slot := hM.slot (by decide)
  addR := fun _ hr => ((hM.src rfl).revealMore hr).ptrAdd
  uniq := fun _ hr => (hM.src rfl).ptrAdd_eq hr

theorem IRd.touched {k : RExpr} {s : PSt} (h : IRd S k s) : BlkIn S.bx k.touched := by
  cases h with
  | src => intro t ht; cases ht
  | node hk =>
    rcases hk with rfl | rfl <;> (intro t ht; simp [RExpr.touched, touchedList] at ht)
  | pend hf => simpa [RExpr.touched] using hf
  | val hf => simpa [RExpr.touched] using hf

theorem IRd.done {k : RExpr} {s : PSt} (h : IRd S k s) (hd : k.done.isSome) :
    s = .out ∧ ∃ fp, k = .val (.ptr S.vI) fp ∧ BlkIn S.bx fp := by
  cases h with
  | val hf => exact ⟨rfl, _, rfl, hf⟩
  | _ => simp [RExpr.done] at hd

theorem IRd.pend_inv {st : PendStore} {e : RExpr} {s : PSt} (h : IRd S (.pend st e) s) :
    st = S.iP ∧ s = .inn ∧ ∃ fp, e = .val (.ptr S.vI) fp ∧ BlkIn S.bx fp := by
  cases h with
  | pend hf => exact ⟨rfl, rfl, _, rfl, hf⟩

theorem IRd.nc {k : RExpr} {s : PSt} (h : IRd S k s) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hk =>
    rcases hk with rfl | rfl
    · exact not_exprConflict_one not_exprConflict_src
    · exact not_exprConflict_one not_exprConflict_loc
  | pend => exact not_exprConflict_pend
  | val => exact not_exprConflict_val

variable (hS : S.OK L a)
include hS

theorem IRd.inert {k r₀ x k' : RExpr} {s : PSt} {M : Mem} (h : IRd S k s) (hM : S.Mf M s)
    (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact (hS.pincA hM).inert_node (hS.pe hk)
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' (hS.pe (M := M) hk); exact he₀.inert
  | pend =>
    cases hp with
    | here => exact inert_ptrPend (hM.slot (by decide))
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem IRd.inertRet {k r₀ x k' : RExpr} {s : PSt} {M : Mem} (h : IRd S k s) (hM : S.Mf M s)
    (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact (hS.pincA hM).inert_node (hS.pe hk)
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' (hS.pe (M := M) hk); exact he₀.inert
  | pend =>
    cases hp with
    | here => exact inert_ptrPend (hM.slot (by decide))
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

/-- **The steps of `I`.** -/
theorem IRd.step (hh : Nat) {k r₀ x k' : RExpr} {s : PSt} {M M' : Mem} (h : IRd S k s) (hM : S.Mf M s)
    (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    ∃ s', IRd S k' s' ∧ Adv S.mC S.mS s s' M M' ∧ irW hh S.lv k' < irW hh S.lv k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.pre, .node (.inl rfl), .same, by simp [irW, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kk hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨kk', hp'', rfl⟩
    · rcases (hS.pincA hM).red_node (hS.pe hk) hred with ⟨fp, hf, rfl, rfl⟩ | ⟨fp, hf, rfl, rfl⟩
      · exact ⟨.out, .val hf, .made, by simp [irW] <;> omega⟩
      · exact ⟨.inn, .pend hf, .defer, by simp [irW] <;> omega⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp'' (hS.pe (M := M) hk)
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp'' hw
      exact ⟨.pre, .node (hS.vk (back hx)), .same, by simp [irW]; omega⟩
  | @pend fp hf =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_ptrPend (hM.slot (by decide)) hred
      exact ⟨.out, .val hf, .fire, by simp [irW] <;> omega⟩
    | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; cases hred
  | val => obtain ⟨rfl, -⟩ := plug_val hp; cases hred

/-- `I` not done has a step. -/
theorem IRd.exists {k : RExpr} {s : PSt} {M : Mem} (h : IRd S k s) (hM : S.Mf M s) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kk hk =>
    cases hdl : kk.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red (hS.pe (M := M) hk) hdl
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
    | some _ =>
      have hpi := hS.pincA hM
      obtain ⟨r', m'', hred⟩ := hpi.red_exists (pre := S.pre) (ty := S.tyI) (hS.pe hk) (by simp [hdl])
        hpi.cell hpi.slot (hpi.addR _ .refl)
      exact ⟨_, _, _, _, .here, hred, rfl⟩
  | pend =>
    obtain ⟨blk, hb, hok, -⟩ := hM.slot (by decide)
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [ptrIncPend] using hb) hok.2.1, rfl⟩
  | val => simp [RExpr.done] at hd

end

/-! ### `*I` -/

section
variable {L : Linked} {a : Act} {S : PRd}

/-- **The indirection is inert** when its operand, once a value, is `I`'s
value. -/
theorem inert_derefRd {M : Mem} {k : RExpr} (hk : k.done.isSome → ∃ fp, k = .val (.ptr S.vI) fp) :
    Inert L a M (.op (.deref S.I S.sb) S.tL [k]) := by
  have hex : ∀ M₁, (∀ k' ∈ [k], k'.done.isSome) → ∃ r' m', Red ⟨L, a⟩ (.op (.deref S.I S.sb) S.tL [k]) M₁ r' m' := by
    intro M₁ hd
    obtain ⟨fp, rfl⟩ := hk (hd k (by simp))
    exact ⟨_, _, .deref⟩
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intro _ _ _ he hagg; cases he; simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn => exact hn (hex _ hs.1)
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun hs => hex _ hs.1 }

theorem DRd.touched {k : RExpr} {s : PSt} (h : DRd S k s) : BlkIn S.bx k.touched := by
  induction h with
  | src => intro t ht; cases ht
  | node hk => simpa [RExpr.touched, touchedList] using hk.touched
  | loc hf => simpa [RExpr.touched] using hf
  | pend _ ih => simpa [RExpr.touched] using ih

theorem DRd.done {k : RExpr} {s : PSt} (h : DRd S k s) (hd : k.done.isSome) :
    s = .out ∧ ∃ fp, k = .loc S.vI fp ∧ BlkIn S.bx fp := by
  cases h with
  | loc hf => exact ⟨rfl, _, rfl, hf⟩
  | _ => simp [RExpr.done] at hd

theorem DRd.pend_inv {st : PendStore} {e : RExpr} {s : PSt} (h : DRd S (.pend st e) s) :
    st = S.iP ∧ s = .inn ∧ DRd S e .out := by
  cases h with
  | pend hk => exact ⟨rfl, rfl, hk⟩

theorem DRd.not_bitField {k : RExpr} {s : PSt} (h : DRd S k s) : ∀ x c i t ks, k ≠ .op (.bitField x c i) t ks := by
  intro x c i t ks he
  cases h <;> cases he

theorem DRd.nc {k : RExpr} {s : PSt} (h : DRd S k s) : ¬ ExprConflict k := by
  induction h with
  | src => exact not_exprConflict_src
  | node hk => exact not_exprConflict_one hk.nc
  | loc => exact not_exprConflict_loc
  | pend _ ih => exact not_exprConflict_pend' ih

variable (hS : S.OK L a)
include hS

theorem DRd.inert {k r₀ x k' : RExpr} {s : PSt} {M : Mem} (h : DRd S k s) (hM : S.Mf M s)
    (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  induction h generalizing r₀ x k' with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_derefRd fun hd => by obtain ⟨-, fp, rfl, -⟩ := hk.done hd; exact ⟨fp, rfl⟩
    · exact hk.inert hS hM hp'
  | loc => obtain ⟨rfl, -⟩ := plug_loc hp; exact inert_loc
  | pend _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.slot (by decide))
    | pend hp' => exact ih (hM.out (by decide)) hp'

theorem DRd.inertRet {k r₀ x k' : RExpr} {s : PSt} {M : Mem} (h : DRd S k s) (hM : S.Mf M s)
    (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  induction h generalizing r₀ x k' with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact inert_derefRd fun hd => by obtain ⟨-, fp, rfl, -⟩ := hk.done hd; exact ⟨fp, rfl⟩
    · exact hk.inertRet hS hM hp'
  | loc => obtain ⟨rfl, -⟩ := plugRet_loc hp; exact inert_loc
  | pend _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.slot (by decide))
    | pend hp' => exact ih (hM.out (by decide)) hp'

/-- **The steps of `*I`.** -/
theorem DRd.step (hh : Nat) {k r₀ x k' : RExpr} {s : PSt} {M M' : Mem} (h : DRd S k s) (hM : S.Mf M s)
    (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    ∃ s', DRd S k' s' ∧ Adv S.mC S.mS s s' M M' ∧ drW hh S.lv k' < drW hh S.lv k := by
  induction h generalizing r₀ x k' M' with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.pre, .node .src, .same, by simp [drW, irW] <;> omega⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node k₁ s₁ hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₂, hp', rfl⟩
    · cases hred
      case deref =>
        obtain ⟨rfl, fp, he, hf⟩ := hk.done (by simp [RExpr.done])
        cases he
        exact ⟨.out, .loc hf, .same, by simp [drW, irW] <;> omega⟩
      case pendLift i _ _ _ hk' =>
        match i, hk' with
        | 0, hk' =>
          simp at hk'; obtain ⟨rfl, rfl⟩ := hk'
          obtain ⟨rfl, rfl, fp, rfl, hf⟩ := hk.pend_inv
          exact ⟨.inn, by simpa using DRd.pend (.node (.val hf)), .same, by simp [drW, irW] <;> omega⟩
      all_goals first
        | (simp_all [storeLhs]; done)
        | (cases hk; done)
    · obtain ⟨s', hk', hadv, hw⟩ := hk.step hS hh hM hp' hred
      exact ⟨s', .node hk', hadv, by simp [drW]; omega⟩
  | loc => obtain ⟨rfl, -⟩ := plug_loc hp; cases hred
  | @pend k₁ hk ih =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_ptrPend (hM.slot (by decide)) hred
      exact ⟨.out, hk, .fire, by simp [drW]; omega⟩
    | pend hp' =>
      obtain ⟨s', hk', hadv, hw⟩ := ih (hM.out (by decide)) hp' hred
      obtain ⟨rfl, rfl⟩ := hadv.out_inv
      exact ⟨.inn, .pend hk', .same, by simp [drW]; omega⟩

/-- `*I` not done has a step. -/
theorem DRd.exists {k : RExpr} {s : PSt} {M : Mem} (h : DRd S k s) (hM : S.Mf M s) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node k₁ s₁ hk =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hk.exists hS hM hd₁
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨-, fp, rfl, -⟩ := hk.done (by simp [hd₁])
      exact ⟨_, _, _, _, .here, .deref, rfl⟩
  | loc => simp [RExpr.done] at hd
  | pend =>
    obtain ⟨blk, hb, hok, -⟩ := hM.slot (by decide)
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [ptrIncPend] using hb) hok.2.1, rfl⟩

end

/-! ### The read's node -/

section
variable {L : Linked} {a : Act} {S : PRd}

theorem tIn_touch {fp : Footprint} (hf : BlkIn S.bx fp) (M : Mem) : TIn S.bx S.bo (fp ++ [S.touch M]) := by
  intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · exact .inl (hf t ht)
  · simp at ht; subst ht; exact .inr ⟨rfl, rfl⟩

variable (hS : S.OK L a)
include hS

/-- **The read is inert** in `M`, the object at `bo`, `off` holding `c`
in `M` (`hc`, kept by every `Mem.RevealMore` of `M`): its operand, once
done, is the object's location with a footprint whose writes are all to
`I`'s cell's block, and memory reads `I`'s value as the object (`hk`),
and is not a bit-field node (`hkb`). -/
theorem inert_readRd {M : Mem} (hc : cellValAt M S.bo S.off S.n S.sg S.alR = some S.c) {k : RExpr}
    (hk : k.done.isSome → ∃ fp, k = .loc S.vI fp ∧ WAt S.bx fp ∧ ReadsAs M S.vI S.t)
    (hkb : ∀ x c i t ks, k ≠ .op (.bitField x c i) t ks) :
    Inert L a M (.op S.nL S.tC [k]) := by
  have hvl := hS.tvol
  obtain ⟨kt, htl⟩ := hS.tint
  have hex : ∀ M₁, cellValAt M₁ S.bo S.off S.n S.sg S.alR = some S.c → Shape M M₁ → (∀ k' ∈ [k], k'.done.isSome) →
      ∃ r' m', Red ⟨L, a⟩ (.op S.nL S.tC [k]) M₁ r' m' := by
    intro M₁ hc₁ hsh hd
    obtain ⟨fp, rfl, hf, hr⟩ := hk (hd k (by simp))
    exact ⟨_, _, .load hS.tvol hS.acc ((loadV_readsAs (hr.shape hsh)).2 (loadV_cellAt hc₁))
      (not_writeClash_wat hf hS.ne)⟩
  have hrv : ∀ {M₁}, Mem.RevealMore M M₁ → cellValAt M₁ S.bo S.off S.n S.sg S.alR = some S.c := fun hrm => by
    exact cellValAt_le (shapeLE_revealMore hrm _) hc
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv <;> simp_all [Ast.Expr.ty]
    notVolRedex := by cases k <;> simp [VolRedex, Ast.Expr.ty, hvl]
    notAtomic := by intro _ _ _ _ _ h; cases h <;> simp_all [Ast.Expr.ty]
    notAtomicVol := by intro _ _ _ _ _ h; cases h <;> simp_all [Ast.Expr.ty]
    notAtomicRedex := by cases k <;> simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h <;> simp_all [Ast.Expr.ty]
    notAgg := by intro _ _ _ he hagg; cases he; simp [AggNodeIn, Ast.Expr.ty, htl] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn => exact hn (hex _ (hrv hrm) (Shape.revealMore hrm) hs.1)
      | picked hrm hrc hpk hs hn =>
        obtain ⟨t, p, c', al', hrt, ha, -, hsz, hres⟩ := hrc
        cases k with
        | loc p' fp =>
          obtain ⟨fp', he, -, hrA⟩ := hk rfl; cases he
          simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
          obtain ⟨rfl, rfl⟩ := hrt
          have hacc := hS.acc
          simp only [Ast.Expr.ty] at ha
          rw [hacc] at ha
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ha)
          rw [(hrA.shape (Shape.revealMore hrm)).1] at hres
          obtain ⟨rfl, rfl⟩ := resolve_at_inv hres
          have hc₀ := hrv hrm
          obtain ⟨blk, ints, hblk, hok, -, -⟩ := cellValAt_some hc₀
          cases hpk with
          | mk hb₀ _ _ hex =>
            obtain ⟨i, hi, hu⟩ := hex
            rw [hblk] at hb₀; cases hb₀
            obtain ⟨x', hx'⟩ := cellValAt_byte hc₀ hblk (i := i) (by simp only [Chunk.size] at hsz; omega)
            rw [hx'] at hu; cases hu
        | _ => simp [readTarget] at hrt
      | volObj hacc htv hen hva hres hb hvt hs =>
        cases k with
        | loc p' fp =>
          obtain ⟨fp', he, -, hrA⟩ := hk rfl; cases he
          simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
          obtain ⟨rfl, rfl, rfl⟩ := hacc
          rw [hrA.1] at hres
          obtain ⟨rfl, rfl⟩ := resolve_at_inv hres
          exact not_volTouch (by simpa using namedObj_volFree hS.vol) (cellValAt_nonvol hc hb) hvt
        | _ => simp [accessed] at hacc
      | volCplxLoad hv => simp [Ast.Expr.ty, hS.tvol] at hv
      | nullptrAccess hn => cases k <;> simp [NullptrRedex, Ast.Expr.ty, htl] at hn
      | bitField _ hb _ =>
        cases hb
        exact hkb _ _ _ _ _ rfl
      | volBitField =>
        have hba := ‹bfAccessed _ = some _›
        cases k <;> simp [bfAccessed] at hba
        rename_i nd _ ks
        cases nd <;> first | exact hkb _ _ _ _ _ rfl | simp_all
      | volAgg =>
        have hacc := ‹accessed _ = some _›
        have htc : _ = CType.composite _ := ‹_ = CType.composite _›
        cases k <;> simp [accessed] at hacc
        obtain ⟨-, rfl, -⟩ := hacc
        simp [Ast.Expr.ty, htl] at htc
      | volVa =>
        have hva := ‹_ ∈ vaAccessed _›
        cases k <;> simp [vaAccessed] at hva
      | _ => simp_all
    slice := fun hs => hex _ hc (.refl _) hs.1 }

/-- **The read's steps**, its operand not pending: the load of `c`. -/
theorem red_readRd {M M' : Mem} (hc : cellValAt M S.bo S.off S.n S.sg S.alR = some S.c)
    {k r' : RExpr} (hk : ∀ st e, k ≠ .pend st e)
    (hq : k.done.isSome → ∃ fp, k = .loc S.vI fp ∧ BlkIn S.bx fp ∧ ReadsAs M S.vI S.t)
    (hkb : ∀ x c i t ks, k ≠ .op (.bitField x c i) t ks) (hred : Red ⟨L, a⟩ (.op S.nL S.tC [k]) M r' M') :
    M' = M ∧ ∃ fp, k = .loc S.vI fp ∧ r' = .val (.int S.c) (fp ++ [S.touch M]) ∧ BlkIn S.bx fp := by
  have hvl := hS.tvol
  obtain ⟨kt, htl⟩ := hS.tint
  cases hred
  case load hacc _ hld =>
    obtain ⟨_, he, hf, hr⟩ := hq rfl; cases he
    rw [show S.Lx.ty = S.tL from rfl, hS.acc] at hacc; cases hacc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_cellAt_inv hc ((loadV_readsAs hr).1 hld)
    exact ⟨rfl, _, rfl, rfl, hf⟩
  case pendLift i _ _ _ hk' =>
    match i, hk' with
    | 0, hk' => simp at hk'; exact (hk _ _ hk').elim
  case bfLoad => exact (hkb _ _ _ _ _ rfl).elim
  all_goals simp_all [storeLhs, Ast.Expr.ty, RExpr.done]

/-- The read's steps, its operand pending: the store lifted. -/
theorem red_readRd_pend {M M' : Mem} {st : PendStore} {e r' : RExpr}
    (hred : Red ⟨L, a⟩ (.op S.nL S.tC [.pend st e]) M r' M') : r' = .pend st (.op S.nL S.tC [e]) ∧ M' = M := by
  have hvl := hS.tvol
  obtain ⟨kt, htl⟩ := hS.tint
  cases hred
  case pendLift i _ _ _ hk' =>
    match i, hk' with
    | 0, hk' => simp at hk'; obtain ⟨rfl, rfl⟩ := hk'; exact ⟨rfl, rfl⟩
  all_goals simp_all [storeLhs, Ast.Expr.ty, RExpr.done]

end

/-! ### `*I` read -/

section
variable {L : Linked} {a : Act} {S : PRd}

theorem RRd.touched {k : RExpr} {s : PSt} (h : RRd S k s) : TIn S.bx S.bo k.touched := by
  induction h with
  | src => intro t ht; cases ht
  | node hk => simpa [RExpr.touched, touchedList] using hk.touched.tIn
  | val hf => simpa [RExpr.touched] using hf
  | pend _ ih => simpa [RExpr.touched] using ih

theorem RRd.done {k : RExpr} {s : PSt} (h : RRd S k s) (hd : k.done.isSome) :
    s = .out ∧ ∃ fp, k = .val (.int S.c) fp ∧ TIn S.bx S.bo fp := by
  cases h with
  | val hf => exact ⟨rfl, _, rfl, hf⟩
  | _ => simp [RExpr.done] at hd

theorem RRd.pend_inv {st : PendStore} {e : RExpr} {s : PSt} (h : RRd S (.pend st e) s) :
    st = S.iP ∧ s = .inn ∧ RRd S e .out := by
  cases h with
  | pend hk => exact ⟨rfl, rfl, hk⟩

theorem RRd.not_loc {k : RExpr} {s : PSt} (h : RRd S k s) : ∀ p fp, k ≠ .loc p fp := by
  intro p fp he; cases h <;> cases he

/-- A form whose status is `out` is not pending. -/
theorem RRd.not_pend_out {k : RExpr} (h : RRd S k .out) : ∀ st e, k ≠ .pend st e := by
  intro st e he; subst he; cases h

theorem RRd.nc {k : RExpr} {s : PSt} (h : RRd S k s) : ¬ ExprConflict k := by
  induction h with
  | src => exact not_exprConflict_src
  | node hk => exact not_exprConflict_one hk.nc
  | val => exact not_exprConflict_val
  | pend _ ih => exact not_exprConflict_pend' ih

variable (hS : S.OK L a)
include hS

theorem RRd.inert {k r₀ x k' : RExpr} {s : PSt} {M : Mem} (h : RRd S k s) (hM : S.Mf M s)
    (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  induction h generalizing r₀ x k' with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_readRd hS hM.cell (fun hd => by
        obtain ⟨rfl, fp, rfl, hf⟩ := hk.done hd; exact ⟨fp, rfl, hf.wat, hM.loc (by decide)⟩)
        hk.not_bitField
    · exact hk.inert hS hM hp'
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val
  | pend _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.slot (by decide))
    | pend hp' => exact ih (hM.out (by decide)) hp'

theorem RRd.inertRet {k r₀ x k' : RExpr} {s : PSt} {M : Mem} (h : RRd S k s) (hM : S.Mf M s)
    (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  induction h generalizing r₀ x k' with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact inert_readRd hS hM.cell (fun hd => by
        obtain ⟨rfl, fp, rfl, hf⟩ := hk.done hd; exact ⟨fp, rfl, hf.wat, hM.loc (by decide)⟩)
        hk.not_bitField
    · exact hk.inertRet hS hM hp'
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val
  | pend _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.slot (by decide))
    | pend hp' => exact ih (hM.out (by decide)) hp'

/-- **The steps of the read.** -/
theorem RRd.step (hh : Nat) {k r₀ x k' : RExpr} {s : PSt} {M M' : Mem} (h : RRd S k s) (hM : S.Mf M s)
    (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    ∃ s', RRd S k' s' ∧ Adv S.mC S.mS s s' M M' ∧ rrW hh S.lv k' < rrW hh S.lv k := by
  induction h generalizing r₀ x k' M' with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.pre, .node .src, .same, by simp [rrW, drW] <;> omega⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node k₁ s₁ hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₂, hp', rfl⟩
    · by_cases hpd : ∃ st e, k₁ = .pend st e
      · obtain ⟨st, e, rfl⟩ := hpd
        obtain ⟨rfl, rfl, he⟩ := hk.pend_inv
        obtain ⟨rfl, rfl⟩ := red_readRd_pend hS hred
        exact ⟨.inn, .pend (.node he), .same, by simp [rrW, drW] <;> omega⟩
      · have hnp : ∀ st e, k₁ ≠ .pend st e := fun st e he => hpd ⟨st, e, he⟩
        obtain ⟨rfl, fp, rfl, rfl, hf⟩ := red_readRd hS hM.cell hnp
          (fun hd => by obtain ⟨rfl, fp, he, hf⟩ := hk.done hd; exact ⟨fp, he, hf, hM.loc (by decide)⟩) hk.not_bitField hred
        obtain ⟨rfl, -⟩ := hk.done (by simp [RExpr.done])
        exact ⟨.out, .val (tIn_touch hf _), .same, by simp [rrW, drW] <;> omega⟩
    · obtain ⟨s', hk', hadv, hw⟩ := hk.step hS hh hM hp' hred
      exact ⟨s', .node hk', hadv, by simp [rrW]; omega⟩
  | val => obtain ⟨rfl, -⟩ := plug_val hp; cases hred
  | @pend k₁ hk ih =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_ptrPend (hM.slot (by decide)) hred
      exact ⟨.out, hk, .fire, by simp [rrW]; omega⟩
    | pend hp' =>
      obtain ⟨s', hk', hadv, hw⟩ := ih (hM.out (by decide)) hp' hred
      obtain ⟨rfl, rfl⟩ := hadv.out_inv
      exact ⟨.inn, .pend hk', .same, by simp [rrW]; omega⟩

/-- The read not done has a step. -/
theorem RRd.exists {k : RExpr} {s : PSt} {M : Mem} (h : RRd S k s) (hM : S.Mf M s) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node k₁ s₁ hk =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hk.exists hS hM hd₁
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨rfl, fp, rfl, hf⟩ := hk.done (by simp [hd₁])
      exact ⟨_, _, _, _, .here, .load hS.tvol hS.acc ((loadV_readsAs (hM.loc (by decide))).2 (loadV_cellAt hM.cell))
        (not_writeClash_wat hf.wat hS.ne), rfl⟩
  | val => simp [RExpr.done] at hd
  | pend =>
    obtain ⟨blk, hb, hok, -⟩ := hM.slot (by decide)
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [ptrIncPend] using hb) hok.2.1, rfl⟩

end

end VerifiedCC.Logic.VCG
