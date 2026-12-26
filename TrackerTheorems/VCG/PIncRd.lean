/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.PtrCompound
import VerifiedCCLogic.IncAsg

/-!
# The read `*I`, `I` a pointer increment

`*p++` read as an integer (naugraph.c:269's `*set1++`): the lvalue
conversion of `*I`, for `I` a prefix or postfix `++`/`--` on a pointer
variable (`PInc`), reading the integer `c` at the object `I`'s value
points to (the old pointer for a postfix operator, the new for a prefix
one), which is not `I`'s variable. `I`'s store is made at once or
deferred (`Red.defer`); a deferred one may stay pending inside the read
(over the indirection or the read's node, `Red.pendLift`) or be lifted
out of it, by the node over the read.

The forms, `IRd` (of `I`), `DRd` (of `*I`) and `RRd` (of the read), each
with the status of `I`'s store inside the form (`PSt`): before it is made
or deferred (`pre`), pending inside the form (`inn`), or not inside it
(`out`: made, or lifted out). They do not depend on the memory. The
lemmas take the facts of the memory a step is made in (`PRd.Mf`: the
read's cell always; `I`'s cell a slot while the store is inside the form
(`pre`, `inn`); `I`'s cell holding the old pointer, and its increment,
while the store is not yet made or deferred (`pre`)), and say how
a step moves the status (`Adv`). The work left (`irW`, `drW`, `rrW`) has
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
does not touch the store, defers it, or makes it (`fire`). -/
inductive Adv (fire : Mem → Mem) : PSt → PSt → Mem → Mem → Prop
  | same {s M} : Adv fire s s M M
  | defer {M} : Adv fire .pre .inn M M
  | made {s M} : s ≠ .out → Adv fire s .out M (fire M)

theorem Adv.out_inv {fire : Mem → Mem} {s' : PSt} {M M' : Mem} (h : Adv fire .out s' M M') : s' = .out ∧ M' = M := by
  cases h with
  | same => exact ⟨rfl, rfl⟩
  | made hs => exact absurd rfl hs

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

/-- The syntax and numbers of the read `*I`: `I` is
`.ptrIncDec pre inc lv sz` on the pointer variable `lv` whose cell, at
block `bx` with alignment `al`, holds `q`, moved to `q'` (`PInc`); the
object read is at offset `off` of block `bo`, `I`'s value, read with chunk
`.int n sg` at alignment `alR`, holding `c`. -/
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
/-- The read's touch in `M`. -/
abbrev touch (M : Mem) : Touch :=
  ⟨false, S.bo, S.off, (Chunk.int S.n S.sg).size, false, false, MemberRepr M S.bo S.off S.Lx,
    touchKindAt M S.bo S.off (.int S.n S.sg) S.Lx⟩

/-- The forms of `I`'s operand, its variable: the source or its cell. -/
abbrev VK (k : RExpr) : Prop := k = .src S.lv ∨ k = .loc (.blk S.bx 0 .whole) []

/-- **The facts of a memory `M` the read is evaluated in**, `I`'s store
of status `s`: the read's object holds `c`; while the store is inside
the form (`pre`, `inn`; `out` is made, or lifted out of the form), `I`'s
cell is a slot; before it is made or deferred (`pre`), the cell holds `q`,
which moves to `q'`. -/
structure Mf (M : Mem) (s : PSt) : Prop where
  cell : cellValAt M S.bo S.off S.n S.sg S.alR = some S.c
  slot : s ≠ .out → SlotAt M S.bx 0 8 S.al
  pc : s = .pre → ptrCellAt M S.bx 0 S.al = some S.q
  add : s = .pre → addPtr M S.q (incBy S.inc S.sz) = some S.q'

end PRd

/-- **The syntactic premises of the read**: `I`'s variable is a
non-volatile pointer variable of block `bx`; the object is `I`'s value,
not `I`'s variable; a non-volatile integer lvalue of `n` bytes. -/
structure PRd.OK (L : Linked) (a : Act) (S : PRd) : Prop where
  var : ∃ rr t l, S.lv = .mk (.var rr) t .lvalue l ∧ refBlock ⟨L, a⟩ rr = some S.bx ∧ declVol ⟨L, a⟩ rr = false ∧
    t.quals.volatile = false ∧ accessOf L.target (L.enums a.unit) t = some (.ptr, S.al)
  tgt : S.vI = S.t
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
  | loc {fp} : BlkIn S.bx fp → DRd (.loc S.t fp) .out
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
variable {L : Linked} {a : Act} {S : PRd}

theorem PRd.Mf.out {M : Mem} {s : PSt} (h : S.Mf M s) : S.Mf M .out :=
  ⟨h.cell, fun h => absurd rfl h, fun h => (by cases h), fun h => (by cases h)⟩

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

/-- `I`'s premises (`PInc`) in a memory before its store. -/
theorem PRd.OK.pinc (hS : S.OK L a) {M : Mem} (hM : S.Mf M .pre) :
    PInc ⟨L, a⟩ M S.lv S.inc S.sz S.bx S.al S.q S.q' where
  var := hS.var
  cell := hM.pc rfl
  slot := hM.slot (by decide)
  add := hM.add rfl

end

/-! ### `I` -/

section
variable {L : Linked} {a : Act} {S : PRd}

/-- The steps of `I`'s node that make a value touch only its variable's
block. -/
theorem _root_.VerifiedCC.Logic.PInc.red_val_blk {X : Ctx} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {sz b al : Nat} {q q' : Ptr}
    (h : PInc X m lhs inc sz b al q q') {pre : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.ptrIncDec pre inc lhs sz) ty [kk]) m (.val v' fp') m') : BlkIn b fp' := by
  obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
  cases hred
  case ptrIncDec =>
    have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) (Expr.mk _ t _ _).ty = some _›
    have hload := ‹m.LoadV _ _ _ _ _ _ _›
    simp only [Ast.Expr.ty] at hacc
    rw [ha] at hacc; cases hacc
    obtain ⟨b'', hb'', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb''; cases hb''; cases hkk
    obtain ⟨rfl, rfl, -, -⟩ := loadV_ptrCellAt_inv (.inl rfl) h.cell hload
    intro t ht
    simp at ht
    rcases ht with rfl | rfl <;> rfl
  all_goals first
    | (cases hl; done)
    | (rename_i h; have := getElem_singleton_pend h; subst this; exact hl.not_pend.elim)

/-- **The steps of `I`'s node**, with the touches of its value. -/
theorem _root_.VerifiedCC.Logic.PInc.red_node_blk {X : Ctx} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {sz b al : Nat} {q q' : Ptr}
    (h : PInc X m lhs inc sz b al q q') {pre : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) {r' : RExpr} {m' : Mem} (hred : Red X (.op (.ptrIncDec pre inc lhs sz) ty [kk]) m r' m') :
    (∃ fp, BlkIn b fp ∧ r' = .val (.ptr (if pre then q' else q)) fp ∧ m' = storePtrMem m b 0 q') ∨
      (∃ fp, BlkIn b fp ∧ r' = .pend (ptrIncPend b q') (.val (.ptr (if pre then q' else q)) fp) ∧ m' = m) := by
  have hwp : ∀ st v fp, r' = .pend st (.val v fp) → BlkIn b fp := by
    intro st v fp he
    subst he
    generalize hr' : RExpr.pend st (.val v fp) = r'' at hred
    cases hred
    all_goals first | (cases hr'; done) | skip
    case defer =>
      simp only [RExpr.pend.injEq, RExpr.val.injEq] at hr'
      obtain ⟨-, -, rfl⟩ := hr'
      exact h.red_val_blk hl ‹Red _ _ _ (.val _ _) _›
    all_goals exact absurd (getElem_singleton_pend ‹_›) (fun he => by subst he; exact hl.not_pend)
  rcases h.red_node hl hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
  · exact .inl ⟨fp, h.red_val_blk hl hred, rfl, rfl⟩
  · exact .inr ⟨fp, hwp _ _ _ rfl, rfl, rfl⟩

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
    · exact (hS.pinc hM).inert_node (hS.pe hk)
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
    · exact (hS.pinc hM).inert_node (hS.pe hk)
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' (hS.pe (M := M) hk); exact he₀.inert
  | pend =>
    cases hp with
    | here => exact inert_ptrPend (hM.slot (by decide))
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

/-- **The steps of `I`.** -/
theorem IRd.step (hh : Nat) {k r₀ x k' : RExpr} {s : PSt} {M M' : Mem} (h : IRd S k s) (hM : S.Mf M s)
    (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    ∃ s', IRd S k' s' ∧ Adv S.mS s s' M M' ∧ irW hh S.lv k' < irW hh S.lv k := by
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
    · rcases (hS.pinc hM).red_node_blk (hS.pe hk) hred with ⟨fp, hf, rfl, rfl⟩ | ⟨fp, hf, rfl, rfl⟩
      · exact ⟨.out, .val hf, .made (by decide), by simp [irW] <;> omega⟩
      · exact ⟨.inn, .pend hf, .defer, by simp [irW] <;> omega⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp'' (hS.pe (M := M) hk)
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp'' hw
      exact ⟨.pre, .node (hS.vk (back hx)), .same, by simp [irW]; omega⟩
  | @pend fp hf =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_ptrPend (hM.slot (by decide)) hred
      exact ⟨.out, .val hf, .made (by decide), by simp [irW] <;> omega⟩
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
      have hpi := hS.pinc hM
      obtain ⟨r', m'', hred⟩ := hpi.red_exists (pre := S.pre) (ty := S.tyI) (hS.pe hk) (by simp [hdl])
        hpi.cell hpi.slot hpi.add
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
    s = .out ∧ ∃ fp, k = .loc S.t fp ∧ BlkIn S.bx fp := by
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
    | pend hp' => exact ih hM.out hp'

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
    | pend hp' => exact ih hM.out hp'

/-- **The steps of `*I`.** -/
theorem DRd.step (hh : Nat) {k r₀ x k' : RExpr} {s : PSt} {M M' : Mem} (h : DRd S k s) (hM : S.Mf M s)
    (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    ∃ s', DRd S k' s' ∧ Adv S.mS s s' M M' ∧ drW hh S.lv k' < drW hh S.lv k := by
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
        exact ⟨.out, by rw [hS.tgt]; exact .loc hf, .same, by simp [drW, irW] <;> omega⟩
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
      exact ⟨.out, hk, .made (by decide), by simp [drW]; omega⟩
    | pend hp' =>
      obtain ⟨s', hk', hadv, hw⟩ := ih hM.out hp' hred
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
`I`'s cell's block (`hk`), and is not a bit-field node (`hkb`). -/
theorem inert_readRd {M : Mem} (hc : cellValAt M S.bo S.off S.n S.sg S.alR = some S.c) {k : RExpr}
    (hk : k.done.isSome → ∃ fp, k = .loc S.t fp ∧ WAt S.bx fp)
    (hkb : ∀ x c i t ks, k ≠ .op (.bitField x c i) t ks) :
    Inert L a M (.op S.nL S.tC [k]) := by
  have hvl := hS.tvol
  obtain ⟨kt, htl⟩ := hS.tint
  have hex : ∀ M₁, cellValAt M₁ S.bo S.off S.n S.sg S.alR = some S.c → (∀ k' ∈ [k], k'.done.isSome) →
      ∃ r' m', Red ⟨L, a⟩ (.op S.nL S.tC [k]) M₁ r' m' := by
    intro M₁ hc₁ hd
    obtain ⟨fp, rfl, hf⟩ := hk (hd k (by simp))
    exact ⟨_, _, .load hS.tvol hS.acc (loadV_cellAt hc₁) (not_writeClash_wat hf hS.ne)⟩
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
      | placed hrm hs hn => exact hn (hex _ (hrv hrm) hs.1)
      | picked hrm hrc hpk hs hn =>
        obtain ⟨t, p, c', al', hrt, ha, -, hsz, hres⟩ := hrc
        cases k with
        | loc p' fp =>
          obtain ⟨fp', he, -⟩ := hk rfl; cases he
          simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
          obtain ⟨rfl, rfl⟩ := hrt
          have hacc := hS.acc
          simp only [Ast.Expr.ty] at ha
          rw [hacc] at ha
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ha)
          obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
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
          obtain ⟨fp', he, -⟩ := hk rfl; cases he
          simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
          obtain ⟨rfl, rfl, rfl⟩ := hacc
          obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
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
    slice := fun hs => hex _ hc hs.1 }

/-- **The read's steps**, its operand not pending: the load of `c`. -/
theorem red_readRd {M M' : Mem} (hc : cellValAt M S.bo S.off S.n S.sg S.alR = some S.c)
    {k r' : RExpr} (hk : ∀ st e, k ≠ .pend st e) (hq : k.done.isSome → ∃ fp, k = .loc S.t fp ∧ BlkIn S.bx fp)
    (hkb : ∀ x c i t ks, k ≠ .op (.bitField x c i) t ks) (hred : Red ⟨L, a⟩ (.op S.nL S.tC [k]) M r' M') :
    M' = M ∧ ∃ fp, k = .loc S.t fp ∧ r' = .val (.int S.c) (fp ++ [S.touch M]) ∧ BlkIn S.bx fp := by
  have hvl := hS.tvol
  obtain ⟨kt, htl⟩ := hS.tint
  cases hred
  case load hacc _ hld =>
    obtain ⟨_, he, hf⟩ := hq rfl; cases he
    rw [show S.Lx.ty = S.tL from rfl, hS.acc] at hacc; cases hacc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_cellAt_inv hc hld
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
    · exact inert_readRd hS hM.cell (fun hd => by obtain ⟨-, fp, rfl, hf⟩ := hk.done hd; exact ⟨fp, rfl, hf.wat⟩)
        hk.not_bitField
    · exact hk.inert hS hM hp'
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val
  | pend _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.slot (by decide))
    | pend hp' => exact ih hM.out hp'

theorem RRd.inertRet {k r₀ x k' : RExpr} {s : PSt} {M : Mem} (h : RRd S k s) (hM : S.Mf M s)
    (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  induction h generalizing r₀ x k' with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact inert_readRd hS hM.cell (fun hd => by obtain ⟨-, fp, rfl, hf⟩ := hk.done hd; exact ⟨fp, rfl, hf.wat⟩)
        hk.not_bitField
    · exact hk.inertRet hS hM hp'
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val
  | pend _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.slot (by decide))
    | pend hp' => exact ih hM.out hp'

/-- **The steps of the read.** -/
theorem RRd.step (hh : Nat) {k r₀ x k' : RExpr} {s : PSt} {M M' : Mem} (h : RRd S k s) (hM : S.Mf M s)
    (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    ∃ s', RRd S k' s' ∧ Adv S.mS s s' M M' ∧ rrW hh S.lv k' < rrW hh S.lv k := by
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
          (fun hd => by obtain ⟨-, fp, he, hf⟩ := hk.done hd; exact ⟨fp, he, hf⟩) hk.not_bitField hred
        obtain ⟨rfl, -⟩ := hk.done (by simp [RExpr.done])
        exact ⟨.out, .val (tIn_touch hf _), .same, by simp [rrW, drW] <;> omega⟩
    · obtain ⟨s', hk', hadv, hw⟩ := hk.step hS hh hM hp' hred
      exact ⟨s', .node hk', hadv, by simp [rrW]; omega⟩
  | val => obtain ⟨rfl, -⟩ := plug_val hp; cases hred
  | @pend k₁ hk ih =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_ptrPend (hM.slot (by decide)) hred
      exact ⟨.out, hk, .made (by decide), by simp [rrW]; omega⟩
    | pend hp' =>
      obtain ⟨s', hk', hadv, hw⟩ := ih hM.out hp' hred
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
      obtain ⟨-, fp, rfl, hf⟩ := hk.done (by simp [hd₁])
      exact ⟨_, _, _, _, .here, .load hS.tvol hS.acc (loadV_cellAt hM.cell) (not_writeClash_wat hf.wat hS.ne), rfl⟩
  | val => simp [RExpr.done] at hd
  | pend =>
    obtain ⟨blk, hb, hok, -⟩ := hM.slot (by decide)
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [ptrIncPend] using hb) hok.2.1, rfl⟩

end

end VerifiedCC.Logic.VCG
