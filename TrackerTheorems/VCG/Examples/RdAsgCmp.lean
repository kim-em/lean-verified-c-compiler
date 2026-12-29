/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.RdAsgCmp
import TrackerTheorems.VCG.ReachStore

/-!
`reach_vcg_iteRdAsgCmp` at naugraph.c:269 (and :280),
`if ((x = ((*set1++) & (*set2++))) != 0)`: `set1`, `set2` `set *`
locals, `x` a `setword` local. `set2` points into a row of the graph `g`,
the caller's; `set1` into `refine`'s scratch `workset` (`hb₁`). A
`workset` reused from an earlier call (DYNALLOC1's reuse case) is a heap
block below the entry memory's `next`, so it meets both disjuncts of `hb₁`;
one allocated in this call (line 198, the growth case) is a heap block at
or past it, meeting only `HeapBlock M b₁`, under the heap frame `FrB true`.
Either way its clearing and the bits set in it before the test (lines
255-257) are kept by `FrB.setMem_heap` with `StoreOK.ints` (or, when
reused, `FrB.setMemS_lt` with the same). The frame is either mode's
(`FrB heap`), and the continuation keeps every block below `M.next` but
the three slots' (`KeptOut`).

The tree reconstructs the operator and conversion structure of lean-cc's
AST record of naugraph.c for that test (the post-increments of element
size 8, the reads converted from lvalues, the `unsigned long` `&`, the
comparison with `0` converted by the usual arithmetic conversions), each
node with its own position (`Pos`), so the records of lines 269 and 280
are instances. The cells read, the increments and the side facts are
hypotheses; `R`'s agreement in the memories the stores make is proved.
The point is that the rule's conclusion matches the recorded trees, both
pointers move one word on, and the branch taken is the `then` branch
exactly when the word stored in `x` is nonzero.

The pointers may also be `malloc`'s ambiguities, the frame facts of
their blocks hypotheses. These are fixtures for the recorded condition
with hypothesised operands, not traces of `refine`: there, line 255's
`workset + m` already commits `workset`'s class before line 269. With
both operands uncommitted (`reach_setCondAmb`), the increments commit
both classes to the upper blocks, and every export of the rule is passed
on, `HInv` kept by `RAC.hInv`; a synthetic variant gives both one class;
with `set1` a block pointer and `set2` a committed ambiguity
(`reach_setCondMixed`, a standalone mixed-input fixture), the `else`
branch, nothing committed.

The last check is the agreement premise for an `R` that reads a
variable, of a block none of the stores writes: its value computations
agree in every memory the stores make (that a value exists is `hR`'s,
separately).
-/

namespace VerifiedCC.Logic.VCG.Examples.RdAsgCmpEx

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) {} none
/-- `set` (`unsigned long`, as written). -/
abbrev tSet : QualType := .mk (.int .ulong) {} (some "set")

/-- The positions of a read `*p++`: the variable's, the increment's,
the indirection's, the conversion's. -/
structure RPos where
  v : SrcPos
  i : SrcPos
  d : SrcPos
  c : SrcPos

/-- The positions of the test's nodes (line 269: the comparison at
column 55, the assignment at 28, `x` at 26, the `&` at 41, the reads'
increments at 37 and 49, ...). -/
structure Pos where
  e : SrcPos
  a : SrcPos
  x : SrcPos
  b : SrcPos
  r₁ : RPos
  r₂ : RPos
  z : SrcPos
  k : SrcPos

/-- `*p++`, read, `p` a `set *` local. -/
abbrev rdInc (p : String) (tP : QualType) (l : RPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.deref (.mk (.ptrIncDec false true (.mk (.var (.local p)) tP .lvalue l.v) 8) tP .rvalue l.i)
    false) tSet .lvalue l.d) false false []) tSet .rvalue l.c

/-- `0`, converted to `unsigned long`. -/
abbrev zero (lz lk : SrcPos) : Ast.Expr :=
  .mk (.conv .usualArith (.mk (.intConst 0) tI .rvalue lk) false false []) tUL .rvalue lz

/-- `(x = ((*set1++) & (*set2++))) != 0`. -/
abbrev cond (tP tX : QualType) (l : Pos) : Ast.Expr :=
  .mk (.cmp .ne (.unsigned 64) (.mk (.assign (.mk (.var (.local "x")) tX .lvalue l.x)
      (.mk (.arith .bitAnd (.unsigned 64) (rdInc "set1" tP l.r₁) (rdInc "set2" tP l.r₂) false) tUL .rvalue l.b))
      tUL .rvalue l.a)
    (zero l.z l.k) false) tI .rvalue l.e

/-- The read `*p++` of the word at `off` of block `bo`, `p` at slot `s`. -/
abbrev rd (p : String) (tP : QualType) (l : RPos) (s : Slot) (bo off : Nat) (c : Int) : PRd where
  lv := .mk (.var (.local p)) tP .lvalue l.v
  pre := false
  inc := true
  sz := 8
  tyI := tP
  catI := .rvalue
  locI := l.i
  sb := false
  tL := tSet
  lL := l.d
  cst := false
  fe := false
  rp := []
  tC := tSet
  catC := .rvalue
  lC := l.c
  bx := s.b
  al := 8
  q := .blk bo off .whole
  q' := .blk bo (off + 8) .whole
  bo := bo
  off := off
  n := 8
  sg := false
  alR := 8
  c := c

/-- The rule at the test's tree, every position, the pointers' type `tP`
and `x`'s type `tX` given (`NautyConds.reach_refine` instantiates it at the recorded trees). -/
theorem reach_setCond {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    (hIK : IKeep I K) {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
    {heap : Bool} {l : Pos} {tP tX : QualType} (hF : FrB heap L m₀ A Sc M) {s₁ s₂ sx : Slot}
    (hl₁ : look Sc "set1" = some s₁) (hl₂ : look Sc "set2" = some s₂) (hlx : look Sc "x" = some sx)
    (hlay₁ : s₁.lay = .ptr) (hlay₂ : s₂.lay = .ptr) (hlayx : sx.lay = .int 8 false 8)
    (hlo₁ : LayOK L A tP .ptr) (hvt : tP.quals.volatile = false) (hlox : LayOK L A tX (.int 8 false 8))
    {b₁ o₁ b₂ o₂ : Nat} (hv₁ : s₁.v = .ptr (.blk b₁ o₁ .whole)) (hv₂ : s₂.v = .ptr (.blk b₂ o₂ .whole))
    (hb₁ : b₁ < m₀.next ∨ HeapBlock M b₁) (hb₂ : b₂ < m₀.next) {c₁ c₂ : Int}
    (hc₁ : cellValAt M b₁ o₁ 8 false 8 = some c₁) (hc₂ : cellValAt M b₂ o₂ 8 false 8 = some c₂)
    (hadd₁ : addPtr M (.blk b₁ o₁ .whole) (incBy true 8) = some (.blk b₁ (o₁ + 8) .whole))
    (hadd₂ : addPtr M (.blk b₂ o₂ .whole) (incBy true 8) = some (.blk b₂ (o₂ + 8) .whole))
    (hvf₁ : volFree ⟨L, A⟩ (rd "set1" tP l.r₁ s₁ b₁ o₁ c₁).Lx = true)
    (hvf₂ : volFree ⟨L, A⟩ (rd "set2" tP l.r₂ s₂ b₂ o₂ c₂).Lx = true)
    (hacc : accessOf L.target (L.enums A.unit) tSet = some (.int 8 false, 8))
    {v : Int} (har : intArith .bitAnd false 64 c₁ c₂ = some v) (hwv : wrapInt false 8 v = v)
    (hR : pureVal ⟨L, A⟩ M (zero l.z l.k) = some 0)
    (hav₁ : LoadsAvoid ⟨L, A⟩ M s₁.b (zero l.z l.k)) (hav₂ : LoadsAvoid ⟨L, A⟩ M s₂.b (zero l.z l.k))
    (havx : LoadsAvoid ⟨L, A⟩ M sx.b (zero l.z l.k)) (hK : ∀ b, K b → b < m₀.next) {tS eS : Stmt}
    (hI : I (.stmt (.ite (cond tP tX l) tS eS) k A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd (upd (upd Sc "set1" (.ptr (.blk b₁ (o₁ + 8) .whole))) "set2"
        (.ptr (.blk b₂ (o₂ + 8) .whole))) "x" (.int v)) M' →
      KeptOut [s₁.b, s₂.b, sx.b] M M' →
      I (.stmt (if v ≠ 0 then tS else eS) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if v ≠ 0 then tS else eS) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (cond tP tX l) tS eS) k A stk M, log) := by
  let R₁ := rd "set1" tP l.r₁ s₁ b₁ o₁ c₁
  let R₂ := rd "set2" tP l.r₂ s₂ b₂ o₂ c₂
  have hne : ∀ {x : String} {s : Slot} {b : Nat}, look Sc x = some s → b < m₀.next ∨ HeapBlock M b → b ≠ s.b := by
    intro x s b hl hb
    rcases hb with hb | hh
    · have g := hF.slot_ge (lookL_mem hl).1; bomega
    · exact (hF.heap_ne hh s (lookL_mem hl).1).symm
  have hok : ∀ {x : String} {s : Slot} {b o : Nat} {c : Int} {lr : RPos}, look Sc x = some s →
      b < m₀.next ∨ HeapBlock M b →
      volFree ⟨L, A⟩ (rd x tP lr s b o c).Lx = true → (rd x tP lr s b o c).OK L A := by
    intro x s b o c lr hl hb hvf
    exact {
      var := hF.prdVar hl hlo₁ hvt lr.v
      ne := hne hl hb
      vol := hvf
      tvol := rfl
      tint := ⟨_, rfl⟩
      acc := hacc }
  let J : RAC := {
    S₁ := R₁, S₂ := R₂, ob := .bitAnd, kb := .unsigned 64, feB := false, tyB := tUL
    catB := .rvalue, locB := l.b, lhs := .mk (.var (.local "x")) tX .lvalue l.x, tyA := tUL, catA := .rvalue
    locA := l.a, o := .ne, kc := .unsigned 64, R := zero l.z l.k, ty := tI, cat := .rvalue, loc := l.e
    bx := sx.b, nx := 8, sx := false, alx := 8, v := v, y := 0
    fe' := false }
  have e₁ : (cmpRes .ne v 0 ≠ 0) = (v ≠ 0) := by
    by_cases hz : v = 0 <;> simp [cmpRes, cmpNum, hz]
  refine reach_vcg_iteRdAsgCmp (S := J) hIK hF hl₁ hl₂ hlx (by decide) (by decide) (by decide) hlay₁ hlay₂ hlayx
    hlox rfl rfl rfl rfl rfl (hok hl₁ hb₁ hvf₁) (hok hl₂ (.inl hb₂) hvf₂) rfl rfl rfl rfl hv₁ hv₂ hc₁ hc₂
    (PRd.Src.of_addPtr rfl hadd₁ rfl rfl) (PRd.Src.of_addPtr rfl hadd₂ rfl rfl)
    (hne hl₂ hb₁) (hne hl₁ (.inl hb₂)) (hne hlx hb₁) (hne hlx (.inl hb₂)) ⟨false, 64, rfl, har⟩ hwv rfl hR
    (fun _ _ _ => allSub_conv (by simp [ValsAgree, pureVal, ptrVal, locVal]) (allSub_const va_const))
    hav₁ hav₂ havx hK hI fun M' hF' hko _ _ hI' => ?_
  rw [RAC.mC_blk rfl rfl] at hF' hko
  simp only [J, e₁] at hI' hF' ⊢
  exact h M' hF' hko hI'

/-- `*p++`, read, as `rd` with `p` holding the given `q` (a block pointer
or an ambiguity), the word read at `off` of `bo`. Any commit of `q`'s
class, in a valid instance, is made at the increment's arithmetic step. -/
abbrev rdA (p : String) (tP : QualType) (l : RPos) (s : Slot) (q : Ptr) (bo off : Nat) (c : Int) : PRd :=
  { rd p tP l s bo off c with q := q }

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {heap : Bool} {l : Pos}
  {tP tX : QualType} {s₁ s₂ sx : Slot}

/-- A block below the entry `next` or of the heap is no slot's. -/
theorem blk_ne_slot (hF : FrB heap L m₀ A Sc M) {x : String} {s : Slot} {b : BlockId} (hl : look Sc x = some s)
    (hb : b < m₀.next ∨ HeapBlock M b) : b ≠ s.b := by
  rcases hb with hb | hh
  · have g := hF.slot_ge (lookL_mem hl).1; bomega
  · exact (hF.heap_ne hh s (lookL_mem hl).1).symm

/-- The reads' premises, `set1` and `set2` locals of pointer type `tP`. -/
theorem rdA_ok (hF : FrB heap L m₀ A Sc M) (hlo₁ : LayOK L A tP .ptr) (hvt : tP.quals.volatile = false)
    (hacc : accessOf L.target (L.enums A.unit) tSet = some (.int 8 false, 8)) {x : String} {s : Slot} {q : Ptr}
    {b o : Nat} {c : Int} {lr : RPos} (hl : look Sc x = some s) (hb : b < m₀.next ∨ HeapBlock M b)
    (hvf : volFree ⟨L, A⟩ (rdA x tP lr s q b o c).Lx = true) : (rdA x tP lr s q b o c).OK L A := by
  exact {
    var := hF.prdVar hl hlo₁ hvt lr.v
    ne := blk_ne_slot hF hl hb
    vol := hvf
    tvol := rfl
    tint := ⟨_, rfl⟩
    acc := hacc }

/-- **The recorded condition, both pointers uncommitted ambiguities**
(hypothesised operands; in `refine`, line 255 has already committed
`workset`'s class): `set1` at `.amb a₁ b₁ j₁`, `set2` at
`.amb a₂ b₂ j₂`, both reading the first word of their upper block, 3 and
5, so `x = 3 & 5 = 1` and the `then` branch. Each increment commits its
class to the upper block; every
export of the rule is passed on, at the memories with both commits: the
frame, `KeptOut`, the commits as one change of choices, both classes
committed in the memory after, and `HInv` kept (`RAC.hInv`, the classes
being `E`'s). The frame facts of `workset` and `g` are hypotheses. -/
theorem reach_setCondAmb (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M)
    (hl₁ : look Sc "set1" = some s₁) (hl₂ : look Sc "set2" = some s₂) (hlx : look Sc "x" = some sx)
    (hlay₁ : s₁.lay = .ptr) (hlay₂ : s₂.lay = .ptr) (hlayx : sx.lay = .int 8 false 8)
    (hlo₁ : LayOK L A tP .ptr) (hvt : tP.quals.volatile = false) (hlox : LayOK L A tX (.int 8 false 8))
    {a₁ b₁ a₂ b₂ : BlockId} {j₁ j₂ : Nat}
    (hv₁ : s₁.v = .ptr (.amb a₁ b₁ j₁ .whole)) (hv₂ : s₂.v = .ptr (.amb a₂ b₂ j₂ .whole))
    (hn₁ : a₁ ≠ b₁) (hn₂ : a₂ ≠ b₂) (hj₁ : M.choiceOf j₁ = none) (hj₂ : M.choiceOf j₂ = none)
    {blk₁ blk₂ : Block} (hbk₁ : M.blocks b₁ = some blk₁) (hal₁ : blk₁.alive = true) (hob₁ : blk₁.isObject = true)
    (hsz₁ : 8 ≤ blk₁.size) (hbk₂ : M.blocks b₂ = some blk₂) (hal₂ : blk₂.alive = true)
    (hob₂ : blk₂.isObject = true) (hsz₂ : 8 ≤ blk₂.size)
    (hb₁ : b₁ < m₀.next ∨ HeapBlock M b₁) (hb₂ : b₂ < m₀.next)
    (hc₁ : cellValAt M b₁ 0 8 false 8 = some 3) (hc₂ : cellValAt M b₂ 0 8 false 8 = some 5)
    (hvf₁ : volFree ⟨L, A⟩ (rdA "set1" tP l.r₁ s₁ (.amb a₁ b₁ j₁ .whole) b₁ 0 3).Lx = true)
    (hvf₂ : volFree ⟨L, A⟩ (rdA "set2" tP l.r₂ s₂ (.amb a₂ b₂ j₂ .whole) b₂ 0 5).Lx = true)
    (hacc : accessOf L.target (L.enums A.unit) tSet = some (.int 8 false, 8))
    (hR : pureVal ⟨L, A⟩ M (zero l.z l.k) = some 0)
    (hav₁ : LoadsAvoid ⟨L, A⟩ M s₁.b (zero l.z l.k)) (hav₂ : LoadsAvoid ⟨L, A⟩ M s₂.b (zero l.z l.k))
    (havx : LoadsAvoid ⟨L, A⟩ M sx.b (zero l.z l.k)) (hK : ∀ b, K b → b < m₀.next)
    {mH : Mem} {EH : List HCell} (hH : HInv mH EH M) (hE₁ : ∃ c ∈ EH, c.q = .amb a₁ b₁ j₁ .whole)
    (hE₂ : ∃ c ∈ EH, c.q = .amb a₂ b₂ j₂ .whole) {tS eS : Stmt}
    (hI : I (.stmt (.ite (cond tP tX l) tS eS) k A stk M, log))
    (h : ∀ M', FrB heap L ((m₀.commit (.amb a₁ b₁ j₁ .whole) true).commit (.amb a₂ b₂ j₂ .whole) true) A
        (upd (upd (upd Sc "set1" (.ptr (.blk b₁ 8 .whole))) "set2" (.ptr (.blk b₂ 8 .whole))) "x" (.int 1)) M' →
      KeptOut [s₁.b, s₂.b, sx.b] ((M.commit (.amb a₁ b₁ j₁ .whole) true).commit (.amb a₂ b₂ j₂ .whole) true) M' →
      (∃ f, (M.commit (.amb a₁ b₁ j₁ .whole) true).commit (.amb a₂ b₂ j₂ .whole) true = { M with ambChoice := f } ∧
        (m₀.commit (.amb a₁ b₁ j₁ .whole) true).commit (.amb a₂ b₂ j₂ .whole) true = { m₀ with ambChoice := f } ∧
        ∀ i v, M.ambChoice i = some v → f i = some v) →
      M'.choiceOf j₁ = some true → M'.choiceOf j₂ = some true →
      HInv mH EH ((M.commit (.amb a₁ b₁ j₁ .whole) true).commit (.amb a₂ b₂ j₂ .whole) true) →
      I (.stmt tS k A stk M', log) → Reach (openLTS L E) I W Q (.stmt tS k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (cond tP tX l) tS eS) k A stk M, log) := by
  let R₁ := rdA "set1" tP l.r₁ s₁ (.amb a₁ b₁ j₁ .whole) b₁ 0 3
  let R₂ := rdA "set2" tP l.r₂ s₂ (.amb a₂ b₂ j₂ .whole) b₂ 0 5
  have hp₁ : R₁.Src M := ⟨0, blk₁, .inr ⟨rfl, a₁, j₁, hn₁, rfl, hj₁⟩, hbk₁, hal₁, hob₁, Nat.zero_le _,
    show (0 : Int) ≤ 0 + 8 by decide, show ((0 : Nat) : Int) + 8 ≤ blk₁.size by omega,
    .inl (show (8 : Int) ≠ 0 by decide), .inl (show (0 : Int) < 8 by decide), rfl, rfl⟩
  have hp₂ : R₂.Src M := ⟨0, blk₂, .inr ⟨rfl, a₂, j₂, hn₂, rfl, hj₂⟩, hbk₂, hal₂, hob₂, Nat.zero_le _,
    show (0 : Int) ≤ 0 + 8 by decide, show ((0 : Nat) : Int) + 8 ≤ blk₂.size by omega,
    .inl (show (8 : Int) ≠ 0 by decide), .inl (show (0 : Int) < 8 by decide), rfl, rfl⟩
  let J : RAC := {
    S₁ := R₁, S₂ := R₂, ob := .bitAnd, kb := .unsigned 64, feB := false, tyB := tUL
    catB := .rvalue, locB := l.b, lhs := .mk (.var (.local "x")) tX .lvalue l.x, tyA := tUL, catA := .rvalue
    locA := l.a, o := .ne, kc := .unsigned 64, R := zero l.z l.k, ty := tI, cat := .rvalue, loc := l.e
    bx := sx.b, nx := 8, sx := false, alx := 8, v := 1, y := 0
    fe' := false }
  have e : (if cmpRes .ne 1 0 ≠ 0 then tS else eS) = tS := by simp [cmpRes, cmpNum]
  have hH' := RAC.hInv (S := J) hH (fun _ _ _ _ he => by cases he; exact hE₁) (fun _ _ _ _ he => by cases he; exact hE₂)
    hp₁ hp₂
  refine reach_vcg_iteRdAsgCmp (S := J) hIK hF hl₁ hl₂ hlx (by decide) (by decide) (by decide) hlay₁ hlay₂ hlayx
    hlox rfl rfl rfl rfl rfl (rdA_ok hF hlo₁ hvt hacc hl₁ hb₁ hvf₁) (rdA_ok hF hlo₁ hvt hacc hl₂ (.inl hb₂) hvf₂)
    rfl rfl rfl rfl hv₁ hv₂ hc₁ hc₂ hp₁ hp₂
    (blk_ne_slot hF hl₂ hb₁) (blk_ne_slot hF hl₁ (.inl hb₂)) (blk_ne_slot hF hlx hb₁)
    (blk_ne_slot hF hlx (.inl hb₂)) ⟨false, 64, rfl, show intArith .bitAnd false 64 3 5 = some 1 by decide⟩
    (show wrapInt false 8 1 = 1 by decide) rfl hR
    (fun _ _ _ => allSub_conv (by simp [ValsAgree, pureVal, ptrVal, locVal]) (allSub_const va_const))
    hav₁ hav₂ havx hK hI fun M' hF' hko hf hch hI' => ?_
  rw [RAC.mC_up (S := J) (show (0 : Int) < 8 by decide) (show (0 : Int) < 8 by decide)] at hF' hko hf hH'
  simp only [J, RAC.z, e] at hI' hF' ⊢
  exact h M' hF' hko hf (hch _ _ _ _ (.inl rfl) hj₁) (hch _ _ _ _ (.inr rfl) hj₂) hH' hI'

/-- **Synthetic: `set1` and `set2` of one class** (`j₁` both, the
candidate pairs and words hypothesised; a real shared class shares one
candidate pair, so one cell could not supply both 3 and 5): the second
increment's commit is the first's, so the bases of the frame, `KeptOut`
and `HInv` are `M` and `m₀` with the one commit (the memory after also
has the three stores). -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M)
    (hl₁ : look Sc "set1" = some s₁) (hl₂ : look Sc "set2" = some s₂) (hlx : look Sc "x" = some sx)
    (hlay₁ : s₁.lay = .ptr) (hlay₂ : s₂.lay = .ptr) (hlayx : sx.lay = .int 8 false 8)
    (hlo₁ : LayOK L A tP .ptr) (hvt : tP.quals.volatile = false) (hlox : LayOK L A tX (.int 8 false 8))
    {a₁ b₁ a₂ b₂ : BlockId} {j₁ : Nat}
    (hv₁ : s₁.v = .ptr (.amb a₁ b₁ j₁ .whole)) (hv₂ : s₂.v = .ptr (.amb a₂ b₂ j₁ .whole))
    (hn₁ : a₁ ≠ b₁) (hn₂ : a₂ ≠ b₂) (hj₁ : M.choiceOf j₁ = none)
    {blk₁ blk₂ : Block} (hbk₁ : M.blocks b₁ = some blk₁) (hal₁ : blk₁.alive = true) (hob₁ : blk₁.isObject = true)
    (hsz₁ : 8 ≤ blk₁.size) (hbk₂ : M.blocks b₂ = some blk₂) (hal₂ : blk₂.alive = true)
    (hob₂ : blk₂.isObject = true) (hsz₂ : 8 ≤ blk₂.size)
    (hb₁ : b₁ < m₀.next ∨ HeapBlock M b₁) (hb₂ : b₂ < m₀.next)
    (hc₁ : cellValAt M b₁ 0 8 false 8 = some 3) (hc₂ : cellValAt M b₂ 0 8 false 8 = some 5)
    (hvf₁ : volFree ⟨L, A⟩ (rdA "set1" tP l.r₁ s₁ (.amb a₁ b₁ j₁ .whole) b₁ 0 3).Lx = true)
    (hvf₂ : volFree ⟨L, A⟩ (rdA "set2" tP l.r₂ s₂ (.amb a₂ b₂ j₁ .whole) b₂ 0 5).Lx = true)
    (hacc : accessOf L.target (L.enums A.unit) tSet = some (.int 8 false, 8))
    (hR : pureVal ⟨L, A⟩ M (zero l.z l.k) = some 0)
    (hav₁ : LoadsAvoid ⟨L, A⟩ M s₁.b (zero l.z l.k)) (hav₂ : LoadsAvoid ⟨L, A⟩ M s₂.b (zero l.z l.k))
    (havx : LoadsAvoid ⟨L, A⟩ M sx.b (zero l.z l.k)) (hK : ∀ b, K b → b < m₀.next)
    {mH : Mem} {EH : List HCell} (hH : HInv mH EH M) (hE₁ : ∃ c ∈ EH, c.q = .amb a₁ b₁ j₁ .whole)
    (hE₂ : ∃ c ∈ EH, c.q = .amb a₂ b₂ j₁ .whole) {tS eS : Stmt}
    (hI : I (.stmt (.ite (cond tP tX l) tS eS) k A stk M, log))
    (h : ∀ M', FrB heap L (m₀.commit (.amb a₁ b₁ j₁ .whole) true) A
        (upd (upd (upd Sc "set1" (.ptr (.blk b₁ 8 .whole))) "set2" (.ptr (.blk b₂ 8 .whole))) "x" (.int 1)) M' →
      KeptOut [s₁.b, s₂.b, sx.b] (M.commit (.amb a₁ b₁ j₁ .whole) true) M' →
      M'.choiceOf j₁ = some true → HInv mH EH (M.commit (.amb a₁ b₁ j₁ .whole) true) →
      I (.stmt tS k A stk M', log) → Reach (openLTS L E) I W Q (.stmt tS k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (cond tP tX l) tS eS) k A stk M, log) := by
  have hcc : ∀ X : Mem, X.choiceOf j₁ = none →
      (X.commit (.amb a₁ b₁ j₁ .whole) true).commit (.amb a₂ b₂ j₁ .whole) true = X.commit (.amb a₁ b₁ j₁ .whole) true :=
    fun X hX => commit_of_choice (by rw [choiceOf_commit_none hX]; simp)
  have hj₀ : m₀.choiceOf j₁ = none := by
    have e : M.choiceOf j₁ = m₀.choiceOf j₁ := by
      show M.ambChoice (M.ambRep j₁) = m₀.ambChoice (m₀.ambRep j₁); rw [hF.choice.1, hF.choice.2]
    rw [← e]; exact hj₁
  exact reach_setCondAmb hIK hF hl₁ hl₂ hlx hlay₁ hlay₂ hlayx hlo₁ hvt hlox hv₁ hv₂ hn₁ hn₂ hj₁ hj₁ hbk₁ hal₁ hob₁
    hsz₁ hbk₂ hal₂ hob₂ hsz₂ hb₁ hb₂ hc₁ hc₂ hvf₁ hvf₂ hacc hR hav₁ hav₂ havx hK hH hE₁ hE₂ hI
    fun M' hF' hko _ hc _ hH' hI' => by
      rw [hcc _ hj₀] at hF'
      rw [hcc _ hj₁] at hko hH'
      exact h M' hF' hko hc hH' hI'

/-- **Mixed inputs**, a standalone fixture (not the scan's next
iteration, which advances from block pointers): `set1` a block pointer
(its second word, 2), `set2` an ambiguity whose class is committed to
the upper block (its first word, 5), so
`x = 2 & 5 = 0` and the `else` branch. Neither read commits anything:
the frame and `KeptOut` are at `m₀` and `M` themselves. -/
theorem reach_setCondMixed (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M)
    (hl₁ : look Sc "set1" = some s₁) (hl₂ : look Sc "set2" = some s₂) (hlx : look Sc "x" = some sx)
    (hlay₁ : s₁.lay = .ptr) (hlay₂ : s₂.lay = .ptr) (hlayx : sx.lay = .int 8 false 8)
    (hlo₁ : LayOK L A tP .ptr) (hvt : tP.quals.volatile = false) (hlox : LayOK L A tX (.int 8 false 8))
    {w a₂ b₂ : BlockId} {j₂ : Nat}
    (hv₁ : s₁.v = .ptr (.blk w 8 .whole)) (hv₂ : s₂.v = .ptr (.amb a₂ b₂ j₂ .whole))
    (hj₂ : M.choiceOf j₂ = some true)
    {blk₂ : Block} (hbk₂ : M.blocks b₂ = some blk₂) (hal₂ : blk₂.alive = true)
    (hob₂ : blk₂.isObject = true) (hsz₂ : 8 ≤ blk₂.size)
    (hb₁ : w < m₀.next ∨ HeapBlock M w) (hb₂ : b₂ < m₀.next)
    (hc₁ : cellValAt M w 8 8 false 8 = some 2) (hc₂ : cellValAt M b₂ 0 8 false 8 = some 5)
    (hadd₁ : addPtr M (.blk w 8 .whole) (incBy true 8) = some (.blk w (8 + 8) .whole))
    (hvf₁ : volFree ⟨L, A⟩ (rd "set1" tP l.r₁ s₁ w 8 2).Lx = true)
    (hvf₂ : volFree ⟨L, A⟩ (rdA "set2" tP l.r₂ s₂ (.amb a₂ b₂ j₂ .whole) b₂ 0 5).Lx = true)
    (hacc : accessOf L.target (L.enums A.unit) tSet = some (.int 8 false, 8))
    (hR : pureVal ⟨L, A⟩ M (zero l.z l.k) = some 0)
    (hav₁ : LoadsAvoid ⟨L, A⟩ M s₁.b (zero l.z l.k)) (hav₂ : LoadsAvoid ⟨L, A⟩ M s₂.b (zero l.z l.k))
    (havx : LoadsAvoid ⟨L, A⟩ M sx.b (zero l.z l.k)) (hK : ∀ b, K b → b < m₀.next) {tS eS : Stmt}
    (hI : I (.stmt (.ite (cond tP tX l) tS eS) k A stk M, log))
    (h : ∀ M', FrB heap L m₀ A
        (upd (upd (upd Sc "set1" (.ptr (.blk w 16 .whole))) "set2" (.ptr (.blk b₂ 8 .whole))) "x" (.int 0)) M' →
      KeptOut [s₁.b, s₂.b, sx.b] M M' →
      I (.stmt eS k A stk M', log) → Reach (openLTS L E) I W Q (.stmt eS k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (cond tP tX l) tS eS) k A stk M, log) := by
  let R₁ := rdA "set1" tP l.r₁ s₁ (.blk w 8 .whole) w 8 2
  let R₂ := rdA "set2" tP l.r₂ s₂ (.amb a₂ b₂ j₂ .whole) b₂ 0 5
  have hp₁ : R₁.Src M := PRd.Src.of_addPtr rfl hadd₁ rfl rfl
  have hp₂ : R₂.Src M := ⟨0, blk₂, .inl (show M.norm (.amb a₂ b₂ j₂ .whole) = _ by simp [Mem.norm, hj₂]; rfl), hbk₂, hal₂, hob₂, Nat.zero_le _,
    show (0 : Int) ≤ 0 + 8 by decide, show ((0 : Nat) : Int) + 8 ≤ blk₂.size by omega,
    .inl (show (8 : Int) ≠ 0 by decide), .inl (show (0 : Int) < 8 by decide), rfl, rfl⟩
  let J : RAC := {
    S₁ := R₁, S₂ := R₂, ob := .bitAnd, kb := .unsigned 64, feB := false, tyB := tUL
    catB := .rvalue, locB := l.b, lhs := .mk (.var (.local "x")) tX .lvalue l.x, tyA := tUL, catA := .rvalue
    locA := l.a, o := .ne, kc := .unsigned 64, R := zero l.z l.k, ty := tI, cat := .rvalue, loc := l.e
    bx := sx.b, nx := 8, sx := false, alx := 8, v := 0, y := 0
    fe' := false }
  have e : (if cmpRes .ne 0 0 ≠ 0 then tS else eS) = eS := by simp [cmpRes, cmpNum]
  have hmc : ∀ X : Mem, X.choiceOf j₂ ≠ none → J.mC X = X := fun X hX => by
    show J.S₂.mC (J.S₁.mC X) = X
    rw [PRd.mC_blk (R₀ := J.S₁) rfl]
    show X.commitAdd (.amb a₂ b₂ j₂ .whole) (incBy true 8) = X
    unfold Mem.commitAdd; split
    · rfl
    · exact commit_of_choice hX
  have hj₀ : m₀.choiceOf j₂ ≠ none := by
    have e : M.choiceOf j₂ = m₀.choiceOf j₂ := by
      show M.ambChoice (M.ambRep j₂) = m₀.ambChoice (m₀.ambRep j₂); rw [hF.choice.1, hF.choice.2]
    rw [← e, hj₂]; simp
  refine reach_vcg_iteRdAsgCmp (S := J) hIK hF hl₁ hl₂ hlx (by decide) (by decide) (by decide) hlay₁ hlay₂ hlayx
    hlox rfl rfl rfl rfl rfl (rdA_ok hF hlo₁ hvt hacc hl₁ hb₁ hvf₁) (rdA_ok hF hlo₁ hvt hacc hl₂ (.inl hb₂) hvf₂)
    rfl rfl rfl rfl hv₁ hv₂ hc₁ hc₂ hp₁ hp₂
    (blk_ne_slot hF hl₂ hb₁) (blk_ne_slot hF hl₁ (.inl hb₂)) (blk_ne_slot hF hlx hb₁)
    (blk_ne_slot hF hlx (.inl hb₂)) ⟨false, 64, rfl, show intArith .bitAnd false 64 2 5 = some 0 by decide⟩
    (show wrapInt false 8 0 = 0 by decide) rfl hR
    (fun _ _ _ => allSub_conv (by simp [ValsAgree, pureVal, ptrVal, locVal]) (allSub_const va_const))
    hav₁ hav₂ havx hK hI fun M' hF' hko _ _ hI' => ?_
  rw [hmc _ hj₀] at hF'
  rw [hmc _ (by rw [hj₂]; simp)] at hko
  simp only [J, RAC.z, e] at hI' hF' ⊢
  exact h M' hF' hko hI'

end

/-- `limit`, read, a local of type `tL` at block `bl`. -/
abbrev lim (tL : QualType) (l l' : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "limit")) tL .lvalue l) false false []) tL .rvalue l'

/-- **The agreement premise for an `R` that reads**: in `(x = (*set1++ &
*set2++)) != limit`, `limit` a local of a block none of the three stores
writes, `limit`'s value computations agree in every memory some of the
stores make (whether it has a value is a separate premise). -/
example {L : Linked} {A : Act} {M : Mem} {S : RAC} {tL : QualType} {l l' : SrcPos} {bl : BlockId}
    (hbl : VerifiedCC.Logic.refBlock ⟨L, A⟩ (.local "limit") = some bl)
    (h₁ : bl ≠ S.S₁.bx) (h₂ : bl ≠ S.S₂.bx) (hx : bl ≠ S.bx) :
    ∀ t₁ t₂ ta e₀, Sub e₀ (lim tL l l') → ValsAgree ⟨L, A⟩ (S.ap M t₁ t₂ ta) M e₀ :=
  fun _ _ _ => allSub_conv (va_rdVar hbl (RAC.ap_blocks_ne h₁ h₂ hx)) (allSub_var va_var)

end VerifiedCC.Logic.VCG.Examples.RdAsgCmpEx
