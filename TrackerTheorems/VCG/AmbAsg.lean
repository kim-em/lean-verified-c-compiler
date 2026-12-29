/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.PtrCompoundAmbUp
import TrackerTheorems.VCG.AsgPtrVar

/-!
# `p = pa + i` through an uncommitted ambiguity, the offset at least 0

`x = pa + i;` for a pointer variable `x`, `pa`'s value an uncommitted ambiguity
`.amb b₁ b₂ j ps` whose upper block `b₂` is a live object, and `i`'s value times the element
size `y * sz` with `0 ≤ y * sz ≤ b₂`'s size. A positive offset is `AsgUp`'s (`AmbUp.lean`): the
class is committed to `b₂`. The offset 0 is `AddZ`'s (`ps` the whole object): adding 0 leaves
the memory as it is (`Mem.commitAdd`) and makes the ambiguity's `Mem.norm` (`AddZ.red_add`), the
ambiguity itself when both its blocks are alive, else the start of `b₂`. The pure layer refuses
that addition (`addPtr` takes an ambiguity only once committed up), so `AsgL` does not describe
the assignment; its node after the addition is `AsgPVar`'s (`AsgPtrVar.lean`), the right operand
a done pointer (`RhsP`). Nothing commits: the store writes the pointer's fragments into `x`'s
slot. updatecan's `ph = (set*)canong + M*(size_t)samerows` at naugraph.c:154 (the dynamic
build's `GRAPHROW0` expansion of `GRAPHROW(canong,samerows,M)`) has the offset `8 m samerows`:
with `m > 0` and `samerows ≥ 0`, as in the tracked configuration, it is 0 at `samerows = 0` and
positive otherwise.

* `AsgZ`, `AZF`, `AsgZ.forms`, `reach_assignAmbZeroStmt`: the evaluation at the offset 0.
* `ambUpMem`, `ambUpPtr`: the memory and the pointer the assignment leaves, for an offset at
  least 0 under the rules' premises (0 or positive).
* `reach_vcg_assignAmbUp`: over the frame at `ambUpMem m₀ q (y * sz)`, `x` holding
  `ambUpPtr M b₁ b₂ j ps (y * sz)` after it, every block below `M.next` other than `x`'s slot and
  every choice as in `ambUpMem M q (y * sz)`. Its positive-offset instance is stated as an
  `example` after it.
* `reach_asgAsgZStmt`, `reach_asgAsgUpStmt`: `x = e₁, p = pa + i;`, the first half an `AsgL`
  store, the second half `AsgZ`'s or `AsgUp`'s in the memory that store leaves.
* `reach_vcg_asgIntPtrAmb`: `i = e₁, p = pa + i₂;` over the frame, `i` an `int` slot, the
  same two cases by the offset `y * sz` of `i₂`'s value `y` (not by the value `i` gets). In
  updatecan's for-init `i = samerows, ph = GRAPHROW(canong,samerows,M)` (naugraph.c:154), with
  `m > 0` and `samerows ≥ 0`, these are `samerows = 0` and `samerows > 0`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- **`lhs = pa + i`, `pa` an uncommitted ambiguity, the offset 0**: `lhs` a pointer variable
whose object is the slot `bx` (`AsgPVar`), the addition's facts `AddZ` (upper block `b`). -/
structure AsgZ (X : Ctx) (m : Mem) (lhs pa i : Ast.Expr) (sz : Nat) (bx : BlockId) (q : Ptr) (y : Int)
    (b : BlockId) : Prop where
  lv : AsgPVar X m lhs bx 8
  add : AddZ X m pa i sz q y b

section
variable (X : Ctx) (m : Mem) (lhs pa i : Ast.Expr) (sz : Nat) (rty : QualType) (rcat : ValueCat) (rloc : SrcPos)
  (ty : QualType) (cat : ValueCat) (loc : SrcPos) (bx : BlockId) (qz : Ptr)

/-- **The forms of the evaluation**, all in `m` but the last: the source; the node before the
addition fires; the node with the right operand the pointer `qz` the addition makes; the
deferred store; the value, stored. -/
inductive AZF : RExpr → Mem → Prop
  | src : AZF (.src (.mk (.assign lhs (upR pa i sz rty rcat rloc)) ty cat loc)) m
  | pre {kl kr} : PE X m lhs kl → UPre X m pa i sz rty rcat rloc kr →
      AZF (.op (.assign lhs (upR pa i sz rty rcat rloc)) ty [kl, kr]) m
  | val {kl fp} : PE X m lhs kl → Reads fp →
      AZF (.op (.assign lhs (upR pa i sz rty rcat rloc)) ty [kl, .val (.ptr qz) fp]) m
  | pend {fp} : AZF (.pend (asgPPend bx qz) (.val (.ptr qz) fp)) m
  | done {fp} : AZF (.val (.ptr qz) fp) (storePtrMem m bx 0 qz)

end

section
variable {L : Linked} {a : Act} {m : Mem} {lhs pa i : Ast.Expr} {sz : Nat} {bx b : BlockId} {q : Ptr} {y : Int}
  {rty : QualType} {rcat : ValueCat} {rloc : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}

theorem rhsP_valZ {qz : Ptr} {fp : Footprint} (hf : Reads fp) : RhsP qz (.val (.ptr qz) fp) := by
  unfold RhsP
  exact ⟨fun _ _ h => (by cases h), fun f' hf' => by simp [RExpr.done] at hf'; subst hf'; exact ⟨rfl, hf⟩⟩

theorem rhsP_upre {qz : Ptr} {kr : RExpr} (hu : UPre ⟨L, a⟩ m pa i sz rty rcat rloc kr) : RhsP qz kr := by
  unfold RhsP
  exact ⟨hu.not_pend, fun f hf => by simp [hu.not_done] at hf⟩

/-- **The forms of the evaluation** (`AZF`). -/
theorem AsgZ.forms (h : AsgZ ⟨L, a⟩ m lhs pa i sz bx q y b) :
    Forms L a (AZF ⟨L, a⟩ m lhs pa i sz rty rcat rloc ty cat loc bx (m.norm q))
      (asgLW lhs (upR pa i sz rty rcat rloc)) where
  nc := by
    intro e M hF hd
    cases hF with
    | src => exact not_exprConflict_src
    | pre hl hu => exact not_exprConflict_node (hl.liveLE (liveLE_commit m q true)) (h.add.pe₁ hu)
    | val hl hf =>
      exact not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hl.reads hf)
    | pend => exact not_exprConflict_pend
    | done => simp [RExpr.done] at hd
  inert := by
    intro e M hF hd r₀ x' r' hp
    cases hF with
    | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
    | pre hl hu =>
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact h.lv.inert_node hl (rhsP_upre (qz := m.norm q) hu)
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
      · cases hu with
        | src => obtain ⟨rfl, -⟩ := plug_src hp'; exact inert_src (by intros; simp)
        | node ha hi =>
          rcases plug_pair hp' with ⟨rfl, -⟩ | ⟨_, hp'', -⟩ | ⟨_, hp'', -⟩
          · exact h.add.inert_add ha hi
          · obtain ⟨_, he₀, -⟩ := plug_PE hp'' ha; exact he₀.inert
          · obtain ⟨_, he₀, -⟩ := plug_PE hp'' hi; exact he₀.inert
    | val hl hf =>
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact h.lv.inert_node hl (rhsP_valZ hf)
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
      · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    | pend =>
      cases hp with
      | here => exact h.lv.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    | done => simp [RExpr.done] at hd
  inertRet := by
    intro e M hF hd r₀ x' r' hp
    cases hF with
    | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
    | pre hl hu =>
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact h.lv.inert_node hl (rhsP_upre (qz := m.norm q) hu)
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
      · cases hu with
        | src => obtain ⟨rfl, -⟩ := plugRet_src hp'; exact inert_src (by intros; simp)
        | node ha hi =>
          rcases plugRet_pair hp' with rfl | ⟨_, hp''⟩ | ⟨_, hp''⟩
          · exact h.add.inert_add ha hi
          · obtain ⟨_, he₀⟩ := plugRet_PE hp'' ha; exact he₀.inert
          · obtain ⟨_, he₀⟩ := plugRet_PE hp'' hi; exact he₀.inert
    | val hl hf =>
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact h.lv.inert_node hl (rhsP_valZ hf)
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
      · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    | pend =>
      cases hp with
      | here => exact h.lv.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    | done => simp [RExpr.done] at hd
  step := by
    intro e M hF hd r₀ x r' M' hp hred
    cases hF with
    | src =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      cases hred with
      | unfold hk =>
        simp [kidsOf] at hk; subst hk
        obtain ⟨r, t, l, rfl, hb, -, -, -⟩ := h.lv.var
        exact ⟨.pre (.src (.inr (.inl ⟨r, t, l, rfl, by simp [hb]⟩))) .src, by simp [asgLW, Wl, W]⟩
      | vmUnfold hk => simp [vmKids] at hk
    | @pre kl kr hl hu =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
      · exact absurd (red_assign_rdone (fun st e he => by subst he; exact hl.not_pend) hu.not_pend hred)
          (by simp [hu.not_done])
      · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
        obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
        have := plug_W hp' hw
        exact ⟨.pre (back hx) hu, by simp [asgLW, Wl]; omega⟩
      · cases hu with
        | src =>
          obtain ⟨rfl, rfl⟩ := plug_src hp'
          cases hred with
          | unfold hk =>
            simp [kidsOf] at hk; subst hk
            exact ⟨.pre hl (.node (.src (.inr (.inr (.inl (by simp [h.add.pv]))))) (.src (.inl (by simp [h.add.iv])))),
              by simp [asgLW, Wl, W, ew]⟩
          | vmUnfold hk => simp [vmKids] at hk
        | @node ka ki ha hi =>
          rcases plug_pair hp' with ⟨rfl, rfl⟩ | ⟨ka', hp'', rfl⟩ | ⟨ki', hp'', rfl⟩
          · obtain ⟨rfl, fp, rfl, hfp⟩ := h.add.red_add ha hi hred
            exact ⟨.val hl hfp, by simp [asgLW, Wl, W]⟩
          · obtain ⟨e₀, he₀, back⟩ := plug_PE hp'' ha
            obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
            have := plug_W hp'' hw
            exact ⟨.pre hl (.node (back hx) hi), by simp [asgLW, Wl, W]; omega⟩
          · obtain ⟨e₀, he₀, back⟩ := plug_PE hp'' hi
            obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
            have := plug_W hp'' hw
            exact ⟨.pre hl (.node ha (back hx)), by simp [asgLW, Wl, W]; omega⟩
    | @val kl fp hl hf =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
      · rcases h.lv.red_node hl (rhsP_valZ hf) hred with ⟨fp', rfl, rfl⟩ | ⟨fp', rfl, rfl⟩
        · exact ⟨.done, by simp [asgLW]⟩
        · exact ⟨.pend, by simp [asgLW]⟩
      · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
        obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
        have := plug_W hp' hw
        exact ⟨.val (back hx) hf, by simp [asgLW, Wl]; omega⟩
      · obtain ⟨rfl, -⟩ := plug_val hp'; exact (not_red_val hred).elim
    | pend =>
      cases hp with
      | here =>
        obtain ⟨rfl, rfl⟩ := h.lv.red_pend hred
        exact ⟨.done, by simp [asgLW]⟩
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact (not_red_val hred).elim
    | done => simp [RExpr.done] at hd
  ex := by
    intro e M hF hd
    cases hF with
    | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
    | @pre kl kr hl hu =>
      cases hdl : kl.done with
      | none =>
        obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
        exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
      | some _ =>
        cases hu with
        | src => exact ⟨_, _, _, _, .kid (i := 1) rfl .here, .unfold rfl, rfl⟩
        | @node ka ki ha hi =>
          cases hda : ka.done with
          | none =>
            obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red ha hda
            exact ⟨_, _, _, _, .kid (i := 1) rfl (.kid (i := 0) rfl hp), hred, he₀.not_builtin⟩
          | some _ =>
            cases hdi : ki.done with
            | none =>
              obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hi hdi
              exact ⟨_, _, _, _, .kid (i := 1) rfl (.kid (i := 1) rfl hp), hred, he₀.not_builtin⟩
            | some _ =>
              obtain ⟨r', m', hred⟩ := h.add.red_add_exists (rty := rty) ha hi (by simp [hda]) (by simp [hdi])
                (fun _ => .refl _ _) ⟨rfl, rfl⟩
              exact ⟨_, _, _, _, .kid (i := 1) rfl .here, hred, rfl⟩
    | @val kl fp hl hf =>
      cases hdl : kl.done with
      | none =>
        obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
        exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
      | some _ =>
        obtain ⟨r', m'', hred⟩ := h.lv.red_exists (ty := ty) (rhs := upR pa i sz rty rcat rloc) hl (rhsP_valZ hf)
          (by simp [hdl]) (by simp [RExpr.done]) h.lv.slot
        exact ⟨_, _, _, _, .here, hred, rfl⟩
    | pend =>
      obtain ⟨blk, hb, hok, -⟩ := h.lv.slot
      exact ⟨_, _, _, _, .here, .pendFire (by simpa [asgPPend] using hb) hok.2.1, rfl⟩
    | done => simp [RExpr.done] at hd

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {a : Act} {m : Mem} {lhs pa i : Ast.Expr} {sz : Nat} {bx b : BlockId} {q : Ptr} {y : Int}
  {rty : QualType} {rcat : ValueCat} {rloc : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
  {k : Cont} {stk : List Frame}

/-- **`lhs = pa + i;` with `pa` an uncommitted ambiguity, the offset 0** (`AsgZ`), evaluates
silently, the memory left as it is but for the store of `m.norm q` into `lhs`'s slot, not
protected. -/
theorem reach_assignAmbZeroStmt (hIK : IKeep I K) (h : AsgZ ⟨L, a⟩ m lhs pa i sz bx q y b) (hK : ¬ K bx)
    (hI : I (.stmt (.expr (.mk (.assign lhs (upR pa i sz rty rcat rloc)) ty cat loc)) k a stk m, log))
    (hk : I (.stmt .null k a stk (storePtrMem m bx 0 (m.norm q)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (storePtrMem m bx 0 (m.norm q)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs (upR pa i sz rty rcat rloc)) ty cat loc)) k a stk m, log) :=
  reach_formsStmt hIK h.forms .src
    (fun _ _ hF hd => by
      cases hF with
      | done => exact ⟨_, _, rfl⟩
      | _ => simp [RExpr.done] at hd)
    (fun _ _ hF => by
      cases hF with
      | done => exact Kept.setMem hK _ _
      | _ => exact Kept.refl _)
    hI (fun _ _ hF hd hI' => by
      cases hF with
      | done => exact hk hI'
      | _ => simp [RExpr.done] at hd)

end

/-- A byte write keeps what `Mem.norm` reads: the choices, and every block's liveness and size. -/
theorem norm_setMem (m : Mem) (b off : Nat) (bs : List AByte) (p : Ptr) :
    (VerifiedCC.Logic.setMem m b off bs).norm p = m.norm p := by
  have ha : ∀ c, (VerifiedCC.Logic.setMem m b off bs).aliveB c = m.aliveB c := by
    intro c
    by_cases e : c = b
    · subst e
      cases hb : m.blocks c with
      | none => simp [Mem.aliveB, setMem_none hb, hb]
      | some blk => simp [Mem.aliveB, setMem_blocks_self hb, hb, Mem.setBytes]
    · simp [Mem.aliveB, setMem_blocks_ne e]
  have hs : ∀ c, (VerifiedCC.Logic.setMem m b off bs).blockSize c = m.blockSize c := by
    intro c
    by_cases e : c = b
    · subst e
      cases hb : m.blocks c with
      | none => simp [Mem.blockSize, setMem_none hb, hb]
      | some blk => simp [Mem.blockSize, setMem_blocks_self hb, hb, Mem.setBytes]
    · simp [Mem.blockSize, setMem_blocks_ne e]
  cases p <;> simp [Mem.norm, setMem_choiceOf, ha, hs]

/-! ### The memory and the pointer `p = pa + i` leaves -/

/-- The memory after `pa + i` on the uncommitted ambiguity `q` at the byte offset `off`, for
`off ≥ 0` (the rules' premise; a negative `off` is not described): `q`'s class committed up when
`off` is positive, `m` itself at the offset 0 (nothing commits). -/
def ambUpMem (m : Mem) (q : Ptr) (off : Int) : Mem := if 0 < off then m.commit q true else m

/-- The pointer `pa + i` makes from the uncommitted ambiguity `.amb b₁ b₂ j ps` at the byte offset
`off`, in `M`, for `off ≥ 0` (the rules' premise; a negative `off` is not described): `off` bytes
into `b₂` when `off` is positive; at the offset 0 the ambiguity's `M.norm` (with `b₂` live, as
the rules require: the ambiguity itself when `b₁` is live too, else the start of `b₂`). -/
def ambUpPtr (M : Mem) (b₁ b₂ : BlockId) (j : Nat) (ps : PtrSub) (off : Int) : Ptr :=
  if 0 < off then .blk b₂ off.toNat ps else M.norm (.amb b₁ b₂ j ps)

section
variable {m : Mem} {q : Ptr} {off : Int} {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub}

theorem ambUpMem_pos (h : 0 < off) : ambUpMem m q off = m.commit q true := by
  simp [ambUpMem, h]

theorem ambUpMem_zero (h : off = 0) : ambUpMem m q off = m := by
  simp [ambUpMem, h]

theorem ambUpPtr_pos (h : 0 < off) : ambUpPtr m b₁ b₂ j ps off = .blk b₂ off.toNat ps := by
  simp [ambUpPtr, h]

theorem ambUpPtr_zero (h : off = 0) : ambUpPtr m b₁ b₂ j ps off = m.norm (.amb b₁ b₂ j ps) := by
  simp [ambUpPtr, h]

end

/-! ### Over the frame -/

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`p = pa + i;`** for a pointer slot `p`, `pa`'s value an uncommitted ambiguity
`.amb b₁ b₂ j ps` and `i`'s value `y`, the offset `y * sz` at least 0 and at most one past the
end of the live object `b₂`, `ps` the whole object at the offset 0 (EMPTYSET's
`es_ = (setword*)active + m`, the first upward arithmetic on a `malloc` result's uncommitted
class; updatecan's `ph = (set*)canong + M*(size_t)samerows` at naugraph.c:154, `samerows` 0 or
positive). After it, over the frame at `ambUpMem m₀ q (y * sz)`, `p` holds
`ambUpPtr M b₁ b₂ j ps (y * sz)`; every block below `M.next` other than `p`'s slot is as in
`ambUpMem M q (y * sz)` (`KeptOut`), and so is every choice. A positive offset commits the class
to `b₂` (`ambUpMem_pos`, `ambUpPtr_pos`: `p` holds `.blk b₂ (y * sz) ps`); the offset 0 commits
nothing (`ambUpMem_zero`, `ambUpPtr_zero`: `p` holds `M.norm q`). -/
theorem reach_vcg_assignAmbUp (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) (hlay : s.lay = .ptr) {t : QualType} {l : SrcPos} (hlo : LayOK L A t .ptr)
    {pa i : Ast.Expr} {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub}
    (hq : ptrVal ⟨L, A⟩ M pa = some (.amb b₁ b₂ j ps)) (hj : M.choiceOf j = none) {y : Int}
    (hy : pureVal ⟨L, A⟩ M i = some y) {sz : Nat} {blk : Block} (hb : M.blocks b₂ = some blk)
    (hal : blk.alive = true) (hob : blk.isObject = true) (hk0 : 0 ≤ y * sz) (hks : y * sz ≤ blk.size)
    (hps : y * sz = 0 → ps = .whole)
    {rty : QualType} {rcat : ValueCat} {rloc : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l) (upR pa i sz rty rcat rloc)) ty cat loc))
      k A stk M, log))
    (h : ∀ M', FrB heap L (ambUpMem m₀ (.amb b₁ b₂ j ps) (y * sz)) A
        (upd S x (.ptr (ambUpPtr M b₁ b₂ j ps (y * sz)))) M' →
      KeptOut [s.b] (ambUpMem M (.amb b₁ b₂ j ps) (y * sz)) M' →
      (∀ b, K b → b < (ambUpMem m₀ (.amb b₁ b₂ j ps) (y * sz)).next) →
      (∀ j', M'.choiceOf j' = (ambUpMem M (.amb b₁ b₂ j ps) (y * sz)).choiceOf j') →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l) (upR pa i sz rty rcat rloc)) ty cat loc)) k A
        stk M, log) := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay] at hva
  rcases Int.lt_or_eq_of_le hk0 with hp | hz
  · simp only [ambUpMem_pos hp, ambUpPtr_pos hp] at h
    have hA : AsgUp ⟨L, A⟩ M (.mk (.var (.local s.x)) t .lvalue l) pa i sz s.b (.amb b₁ b₂ j ps) y
        (.blk b₂ (y * sz).toNat ps) :=
      ⟨locVal_var hok.loc, volFree_local hok.vol, hlo.1, hlo.2, hva.slotAt, hq, hy,
        ⟨b₁, b₂, j, ps, blk, rfl, hj, hb, hal, hob, hp, hks, rfl⟩⟩
    exact reach_assignAmbUp hIK hA (hF.notK hK hl) hI fun hI' =>
      h _ (((hF.commit (.amb b₁ b₂ j ps) true)).storePtr hl hlay _) (keptOut_setMem _ _ _ _)
        (by simpa [commit_next] using hK) (fun _ => by rw [setMem_choiceOf]) hI'
  · obtain rfl := hps hz.symm
    simp only [ambUpMem_zero hz.symm, ambUpPtr_zero hz.symm] at h
    have hA : AsgZ ⟨L, A⟩ M (.mk (.var (.local s.x)) t .lvalue l) pa i sz s.b (.amb b₁ b₂ j .whole) y b₂ :=
      ⟨⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2⟩, hva.slotAt⟩,
        ⟨hq, hy, hz.symm, b₁, j, blk, rfl, hj, hb, hal, hob⟩⟩
    have hheld : PtrHeld M (M.norm (.amb b₁ b₂ j .whole)) := by
      have hh := ptrVal_held _ hq
      intro c₁ c₂ c s' he
      by_cases h2 : M.aliveB b₂ <;> by_cases h1 : M.aliveB b₁ <;>
        simp [Mem.norm, hj, h1, h2] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact hh _ _ _ _ rfl
    exact reach_assignAmbZeroStmt hIK hA (hF.notK hK hl) hI fun hI' =>
      h _ (hF.storePtr hl hlay _ (hF.base.ok.ambJoin_ptr hheld)) (keptOut_setMem _ _ _ _) hK
        (fun _ => by simp [storePtrMem]) hI'

/-- **The positive-offset statement is an instance** (`ambUpMem_pos`, `ambUpPtr_pos`): with
`0 < y * sz`, `p` holds `.blk b₂ (y * sz) ps` over the frame after the commit, every block below
`M.next` other than `p`'s slot is as in the committed memory, and the class is committed to `b₂`. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) (hlay : s.lay = .ptr) {t : QualType} {l : SrcPos} (hlo : LayOK L A t .ptr)
    {pa i : Ast.Expr} {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub}
    (hq : ptrVal ⟨L, A⟩ M pa = some (.amb b₁ b₂ j ps)) (hj : M.choiceOf j = none) {y : Int}
    (hy : pureVal ⟨L, A⟩ M i = some y) {sz : Nat} {blk : Block} (hb : M.blocks b₂ = some blk)
    (hal : blk.alive = true) (hob : blk.isObject = true) (hk0 : 0 < y * sz) (hks : y * sz ≤ blk.size)
    {rty : QualType} {rcat : ValueCat} {rloc : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l) (upR pa i sz rty rcat rloc)) ty cat loc))
      k A stk M, log))
    (h : ∀ M', FrB heap L (m₀.commit (.amb b₁ b₂ j ps) true) A (upd S x (.ptr (.blk b₂ (y * sz).toNat ps))) M' →
      KeptOut [s.b] (M.commit (.amb b₁ b₂ j ps) true) M' →
      (∀ b, K b → b < (m₀.commit (.amb b₁ b₂ j ps) true).next) → M'.choiceOf j = some true →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l) (upR pa i sz rty rcat rloc)) ty cat loc)) k A
        stk M, log) :=
  reach_vcg_assignAmbUp hIK hF hl hlay hlo hq hj hy hb hal hob (Int.le_of_lt hk0) hks (fun hz => absurd hz (Int.ne_of_gt hk0)) hK hI
    fun M' hF' hko hK' hc hI' => by
      rw [ambUpMem_pos hk0, ambUpPtr_pos hk0] at hF'
      rw [ambUpMem_pos hk0] at hko hK' hc
      exact h M' hF' hko hK' ((hc j).trans (PtrTo.choiceOf_commit_self hj)) hI'

end

/-! ### `i = e₁, p = pa + i₂;` -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {a : Act} {m : Mem}

theorem AZF.done_inv {X : Ctx} {m : Mem} {lhs pa i : Ast.Expr} {sz : Nat} {rty : QualType} {rcat : ValueCat}
    {rloc : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {bx : BlockId} {qz : Ptr} {e : RExpr} {M : Mem}
    (h : AZF X m lhs pa i sz rty rcat rloc ty cat loc bx qz e M) (hd : e.done.isSome) :
    ∃ fp, e = .val (.ptr qz) fp ∧ M = storePtrMem m bx 0 qz := by
  cases h with
  | done => exact ⟨_, rfl, rfl⟩
  | _ => simp [RExpr.done] at hd

/-- **The statement `x = e₁, y = pa + i;`**, the first an assignment through an lvalue (`AsgL`), the
second `AsgZ` in the memory the first leaves: the first's bytes written into `b₁`, then the
pointer adding 0 makes stored into `y`'s slot `bx`, both blocks not protected. -/
theorem reach_asgAsgZStmt (hIK : IKeep I K) {lhs₁ rhs₁ : Ast.Expr} {b₁ off₁ : Nat} {c₁ : Chunk} {al₁ : Nat}
    {w₁ : Val} {bs₁ : List AByte} (ha₁ : AsgL ⟨L, a⟩ m lhs₁ rhs₁ b₁ off₁ c₁ al₁ w₁ bs₁)
    {lhs₂ pa i : Ast.Expr} {sz : Nat} {bx b : BlockId} {q : Ptr} {y : Int}
    (ha₂ : AsgZ ⟨L, a⟩ (setMem m b₁ off₁ bs₁) lhs₂ pa i sz bx q y b)
    {rty : QualType} {rcat : ValueCat} {rloc : SrcPos}
    {ty₁ ty₂ ty : QualType} {cat₁ cat₂ cat : ValueCat} {loc₁ loc₂ loc : SrcPos} {k : Cont} {stk : List Frame}
    (hK₁ : ¬ K b₁) (hK₂ : ¬ K bx)
    (hI : I (.stmt (.expr (.mk (.comma (.mk (.assign lhs₁ rhs₁) ty₁ cat₁ loc₁)
      (.mk (.assign lhs₂ (upR pa i sz rty rcat rloc)) ty₂ cat₂ loc₂)) ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk (storePtrMem (setMem m b₁ off₁ bs₁) bx 0 ((setMem m b₁ off₁ bs₁).norm q)), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k a stk (storePtrMem (setMem m b₁ off₁ bs₁) bx 0 ((setMem m b₁ off₁ bs₁).norm q)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.comma (.mk (.assign lhs₁ rhs₁) ty₁ cat₁ loc₁)
      (.mk (.assign lhs₂ (upR pa i sz rty rcat rloc)) ty₂ cat₂ loc₂)) ty cat loc)) k a stk m, log) := by
  have hF := commaForms (A := .mk (.assign lhs₁ rhs₁) ty₁ cat₁ loc₁)
    (B := .mk (.assign lhs₂ (upR pa i sz rty rcat rloc)) ty₂ cat₂ loc₂)
    (ty := ty) (cat := cat) (loc := loc) (ha₁.forms (ty := ty₁) (cat := cat₁) (loc := loc₁))
    (ha₂.forms (ty := ty₂) (cat := cat₂) (loc := loc₂))
    (fun h hd => by obtain ⟨fp, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (fun h hd => by obtain ⟨fp, rfl, rfl⟩ := h.done_inv hd; exact .src)
    (fun h hd => by obtain ⟨fp, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (fun h => by cases h; exact ⟨_, _, rfl⟩)
  refine reach_formsStmt hIK hF (.src .src)
    (fun _ _ h hd => by obtain ⟨v, fp, fp', g, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (CmF.kept (fun _ _ h => h.kept hK₁) fun _ _ h => (Kept.setMem hK₁ _ _).trans (by
      cases h with
      | done => exact Kept.setMem hK₂ _ _
      | _ => exact Kept.refl _)) hI
    fun _ _ hf hd hI' => ?_
  obtain ⟨v, fp, fp', g, rfl, hB⟩ := hf.done_inv hd
  obtain ⟨fp'', -, rfl⟩ := hB.done_inv rfl
  exact h hI'

/-- **The statement `x = e₁, y = pa + i;`**, the second `AsgUp` (the offset positive, the class
committed up) in the memory the first leaves. -/
theorem reach_asgAsgUpStmt (hIK : IKeep I K) {lhs₁ rhs₁ : Ast.Expr} {b₁ off₁ : Nat} {c₁ : Chunk} {al₁ : Nat}
    {w₁ : Val} {bs₁ : List AByte} (ha₁ : AsgL ⟨L, a⟩ m lhs₁ rhs₁ b₁ off₁ c₁ al₁ w₁ bs₁)
    {lhs₂ pa i : Ast.Expr} {sz : Nat} {bx : BlockId} {q : Ptr} {y : Int} {q' : Ptr}
    (ha₂ : AsgUp ⟨L, a⟩ (setMem m b₁ off₁ bs₁) lhs₂ pa i sz bx q y q')
    {rty : QualType} {rcat : ValueCat} {rloc : SrcPos}
    {ty₁ ty₂ ty : QualType} {cat₁ cat₂ cat : ValueCat} {loc₁ loc₂ loc : SrcPos} {k : Cont} {stk : List Frame}
    (hK₁ : ¬ K b₁) (hK₂ : ¬ K bx)
    (hI : I (.stmt (.expr (.mk (.comma (.mk (.assign lhs₁ rhs₁) ty₁ cat₁ loc₁)
      (.mk (.assign lhs₂ (upR pa i sz rty rcat rloc)) ty₂ cat₂ loc₂)) ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk (setMem ((setMem m b₁ off₁ bs₁).commit q true) bx 0 (ptrFrags q')), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k a stk (setMem ((setMem m b₁ off₁ bs₁).commit q true) bx 0 (ptrFrags q')), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.comma (.mk (.assign lhs₁ rhs₁) ty₁ cat₁ loc₁)
      (.mk (.assign lhs₂ (upR pa i sz rty rcat rloc)) ty₂ cat₂ loc₂)) ty cat loc)) k a stk m, log) := by
  have hF := commaForms (A := .mk (.assign lhs₁ rhs₁) ty₁ cat₁ loc₁)
    (B := .mk (.assign lhs₂ (upR pa i sz rty rcat rloc)) ty₂ cat₂ loc₂)
    (ty := ty) (cat := cat) (loc := loc) (ha₁.forms (ty := ty₁) (cat := cat₁) (loc := loc₁))
    (ha₂.forms (ty := ty₂) (cat := cat₂) (loc := loc₂))
    (fun h hd => by obtain ⟨fp, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (fun h hd => by obtain ⟨fp, rfl, rfl⟩ := h.done_inv hd; exact .src)
    (fun h hd => by obtain ⟨fp, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (fun h => by
      cases h with
      | post h' => cases h'; exact ⟨_, _, rfl⟩)
  refine reach_formsStmt hIK hF (.src .src)
    (fun _ _ h hd => by obtain ⟨v, fp, fp', g, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (CmF.kept (fun _ _ h => h.kept hK₁) fun _ _ h => (Kept.setMem hK₁ _ _).trans (by
      cases h with
      | post h' =>
        have e : ((setMem m b₁ off₁ bs₁).commit q true).blocks = (setMem m b₁ off₁ bs₁).blocks :=
          PtrTo.commit_blocks _ q true
        exact Kept.trans ⟨fun b blk' hb => .inr ⟨blk', by rw [← e]; exact hb, rfl, fun _ => rfl⟩,
          fun b blk hb => ⟨blk, by rw [e]; exact hb⟩, Nat.le_of_eq (commit_next _ q true).symm⟩ (h'.kept hK₂)
      | _ => exact Kept.refl _)) hI
    fun _ _ hf hd hI' => ?_
  obtain ⟨v, fp, fp', g, rfl, hB⟩ := hf.done_inv hd
  obtain ⟨fp'', -, rfl⟩ := hB.done_inv rfl
  exact h hI'

end
/-! ### `i = e₁, p = pa + i₂;` over the frame -/

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`i = e₁, p = pa + i₂;`** for an `int` slot `i` and a pointer slot `p`, `pa`'s value an
uncommitted ambiguity `.amb b₁ b₂ j ps` and `i₂`'s value `y` over the frame `i`'s store leaves
(`hq`, `hy`), the offset `y * sz` at least 0 and at most one past the end of the live object
`b₂`, `ps` the whole object at the offset 0 (updatecan's
`i = samerows, ph = GRAPHROW(canong,samerows,M)` at naugraph.c:154, the dynamic build's
`GRAPHROW0` expansion, `canong`'s class uncommitted and `samerows` 0 or positive). As
`reach_vcg_asgIntPtr` with the second half `reach_vcg_assignAmbUp`'s: after it, over the frame at
`ambUpMem m₀ q (y * sz)`, `i` holds `v'` and `p` holds `ambUpPtr M b₁ b₂ j ps (y * sz)`; every
block below `M.next` other than the two slots is as in `ambUpMem M q (y * sz)` (`KeptOut`), and
so is every choice. -/
theorem reach_vcg_asgIntPtrAmb (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {t : QualType}
    {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {rhs₁ : Ast.Expr} {v : Int}
    (hv : pureVal ⟨L, A⟩ M rhs₁ = some v) {v' : Int} (hw : wrapInt sg n v = v') {ty₁ : QualType} {cat₁ : ValueCat}
    {loc₁ : SrcPos} {xp : String} {sp : Slot} (hlp : look (upd S x (.int v')) xp = some sp) (hlayp : sp.lay = .ptr)
    {tp : QualType} {lp : SrcPos} (hlop : LayOK L A tp .ptr) {pa i₂ : Ast.Expr} {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub}
    (hq : ∀ M₁, FrB heap L m₀ A (upd S x (.int v')) M₁ → KeptOut [s.b] M M₁ →
      ptrVal ⟨L, A⟩ M₁ pa = some (.amb b₁ b₂ j ps)) (hj : M.choiceOf j = none) {y : Int}
    (hy : ∀ M₁, FrB heap L m₀ A (upd S x (.int v')) M₁ → KeptOut [s.b] M M₁ → pureVal ⟨L, A⟩ M₁ i₂ = some y)
    {sz : Nat} {blk : Block} (hb : M.blocks b₂ = some blk) (hne : b₂ ≠ s.b) (hal : blk.alive = true)
    (hob : blk.isObject = true) (hk0 : 0 ≤ y * sz) (hks : y * sz ≤ blk.size) (hps : y * sz = 0 → ps = .whole)
    {rty : QualType} {rcat : ValueCat} {rloc : SrcPos} {ty₂ : QualType} {cat₂ : ValueCat} {loc₂ : SrcPos}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.comma (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs₁) ty₁ cat₁ loc₁)
      (.mk (.assign (.mk (.var (.local xp)) tp .lvalue lp) (upR pa i₂ sz rty rcat rloc)) ty₂ cat₂ loc₂)) ty cat loc)) k A stk M, log))
    (h : ∀ M', FrB heap L (ambUpMem m₀ (.amb b₁ b₂ j ps) (y * sz)) A
        (upd (upd S x (.int v')) xp (.ptr (ambUpPtr M b₁ b₂ j ps (y * sz)))) M' →
      KeptOut [s.b, sp.b] (ambUpMem M (.amb b₁ b₂ j ps) (y * sz)) M' →
      (∀ b, K b → b < (ambUpMem m₀ (.amb b₁ b₂ j ps) (y * sz)).next) →
      (∀ j', M'.choiceOf j' = (ambUpMem M (.amb b₁ b₂ j ps) (y * sz)).choiceOf j') →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.comma (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs₁) ty₁ cat₁ loc₁)
      (.mk (.assign (.mk (.var (.local xp)) tp .lvalue lp) (upR pa i₂ sz rty rcat rloc)) ty₂ cat₂ loc₂)) ty cat loc)) k A stk M, log) := by
  have hnk := hF.notK hK hl
  have hF₁ : FrB _ _ _ _ _ _ := hw ▸ hF.store hl hlay v
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  obtain ⟨hsp, rfl⟩ := lookL_mem hlp
  have hokp := hF₁.base.slots sp (by simpa [flat] using hsp)
  have hvap := hokp.val; rw [hlayp] at hvap
  have hq₁ := hq _ hF₁ (keptOut_storeMem _ _ _ _)
  have hj₁ : (storeMem M s.b n v).choiceOf j = none := by rw [storeMem_eq_setMem, setMem_choiceOf]; exact hj
  have hb₁ : (storeMem M s.b n v).blocks b₂ = some blk := by rw [storeMem_blocks_ne hne]; exact hb
  rcases Int.lt_or_eq_of_le hk0 with hp | hz
  · simp only [ambUpMem_pos hp, ambUpPtr_pos hp] at h
    have hA : AsgUp ⟨L, A⟩ (storeMem M s.b n v) (.mk (.var (.local sp.x)) tp .lvalue lp) pa i₂ sz sp.b
        (.amb b₁ b₂ j ps) y (.blk b₂ (y * sz).toNat ps) :=
      ⟨locVal_var hokp.loc, volFree_local hokp.vol, hlop.1, hlop.2, hvap.slotAt, hq₁,
        hy _ hF₁ (keptOut_storeMem _ _ _ _), ⟨b₁, b₂, j, ps, blk, rfl, hj₁, hb₁, hal, hob, hp, hks, rfl⟩⟩
    have hF₂ := (hF₁.commit (.amb b₁ b₂ j ps) true).storePtr hlp hlayp (.blk b₂ (y * sz).toNat ps)
    have hko := (keptOut_commit (keptOut_storeMem M s.b n v) (.amb b₁ b₂ j ps) true).trans
      (keptOut_setMem _ sp.b 0 (ptrFrags (.blk b₂ (y * sz).toNat ps))) (by simp [commit_next, storeMem_next])
    rw [storeMem_eq_setMem] at hA hF₂ hko
    exact reach_asgAsgUpStmt hIK (hF.asgLInt hl hlay hlo hv) hA hnk (hF₁.notK hK hlp) hI fun hI' =>
      h _ hF₂ hko (by simpa [commit_next] using hK)
        (fun j' => by simp only [setMem_choiceOf, choiceOf_commit_amb, setMem_ambRep]) hI'
  · obtain rfl := hps hz.symm
    simp only [ambUpMem_zero hz.symm, ambUpPtr_zero hz.symm] at h
    have hA : AsgZ ⟨L, A⟩ (storeMem M s.b n v) (.mk (.var (.local sp.x)) tp .lvalue lp) pa i₂ sz sp.b
        (.amb b₁ b₂ j .whole) y b₂ :=
      ⟨⟨⟨.local sp.x, tp, lp, rfl, hokp.loc, hlop.1, hokp.vol, hlop.2⟩, hvap.slotAt⟩,
        ⟨hq₁, hy _ hF₁ (keptOut_storeMem _ _ _ _), hz.symm, b₁, j, blk, rfl, hj₁, hb₁, hal, hob⟩⟩
    have hheld : PtrHeld (storeMem M s.b n v) ((storeMem M s.b n v).norm (.amb b₁ b₂ j .whole)) := by
      have hh := ptrVal_held _ hq₁
      intro c₁ c₂ c s' he
      by_cases h2 : (storeMem M s.b n v).aliveB b₂ <;> by_cases h1 : (storeMem M s.b n v).aliveB b₁ <;>
        simp [Mem.norm, hj₁, h1, h2] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact hh _ _ _ _ rfl
    have hF₂ := hF₁.storePtr hlp hlayp _ (hF₁.base.ok.ambJoin_ptr hheld)
    rw [storeMem_eq_setMem] at hA hF₂ hheld
    have hnorm : (VerifiedCC.Logic.setMem M s.b 0 ((bytesOfInt n v).map AByte.int)).norm (.amb b₁ b₂ j .whole) =
        M.norm (.amb b₁ b₂ j .whole) := norm_setMem _ _ _ _ _
    exact reach_asgAsgZStmt hIK (hF.asgLInt hl hlay hlo hv) hA hnk (hF₁.notK hK hlp) hI fun hI' => by
      rw [hnorm] at hI' ⊢
      rw [hnorm] at hF₂
      exact h _ hF₂ ((keptOut_storeMem _ _ _ _).trans (by rw [← storeMem_eq_setMem]; exact keptOut_setMem _ _ _ _)
          (Nat.le_of_eq storeMem_next.symm)) hK
        (fun _ => by simp [storePtrMem]) hI'

end

attribute [c_stmt] reach_vcg_assignAmbUp

end VerifiedCC.Logic.VCG
