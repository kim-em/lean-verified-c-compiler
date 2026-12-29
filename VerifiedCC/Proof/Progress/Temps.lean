/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Frames

/-!
# The temporaries of a full expression (Quake Q5 PR C2-low-1b)

A call returned in memory (`CallStep.internalMem`, `CallStep.externalMem`)
allocates its result object as a temporary of the full expression
(`ExprCont.addTmp`), also added to the activation's base
(`Cont.addBase`), and `Step.tmpsEnd` frees the temporaries and drops them
from the base (`Cont.dropBase`). The facts here: a good continuation has
a base (`GoodKAt.based`), so adding a block puts it last among its
scopes (`scopes_addBases`), dropping the added blocks restores the
continuation (`dropBase_addBases`), and the memory facts of entering and
leaving the temporaries' scope (`MemOKAt.enterTail`, `MemOKAt.freeTail`).
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep

variable {L : Linked} {fl : Bool} {vo : Bool} {va : Bool} {am : Bool}
variable {mem : Bool} {bf : Bool}

/-! ### Continuations with a base -/

/-- A continuation whose outermost frame is a block ending the
activation (`.endBlock _ .stop`), where `Cont.addBase` adds. -/
def Based : Cont → Prop
  | .stop => False
  | .endBlock _ .stop => True
  | .endBlock _ k => Based k
  | .seq _ k | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ _ k | .initRest _ _ _ k | .initSlots _ _ _ k
  | .endSwitch k | .stmtExpr _ _ _ _ _ k => Based k

theorem Based.ne_stop {k : Cont} (h : Based k) : k ≠ .stop := by
  rintro rfl; exact h

theorem addBase_endBlock {bs : List BlockId} {k : Cont} (hk : k ≠ .stop) (b : BlockId) :
    (Cont.endBlock bs k).addBase b = .endBlock bs (k.addBase b) := by
  cases k <;> first | exact absurd rfl hk | rfl

theorem dropBase_endBlock {bs : List BlockId} {k : Cont} (hk : k ≠ .stop) (bs' : List BlockId) :
    (Cont.endBlock bs k).dropBase bs' = .endBlock bs (k.dropBase bs') := by
  cases k <;> first | exact absurd rfl hk | rfl

theorem Based.endBlock {bs : List BlockId} {k : Cont} (hk : k ≠ .stop) (h : Based (.endBlock bs k)) : Based k := by
  cases k <;> first | exact absurd rfl hk | exact h

theorem Based.of_endBlock {bs : List BlockId} {k : Cont} (h : Based k) : Based (.endBlock bs k) := by
  cases k <;> first | exact h | trivial

theorem Based.addBase : ∀ {k : Cont} (b : BlockId), Based k → Based (k.addBase b)
  | .stop, _, h => h.elim
  | .endBlock _ .stop, _, _ => trivial
  | .endBlock bs (.seq r k), b, h => Based.of_endBlock (k := (Cont.seq r k).addBase b) (Based.addBase (k := .seq r k) b h)
  | .endBlock bs (.endBlock bs' k), b, h =>
      Based.of_endBlock (k := (Cont.endBlock bs' k).addBase b) (Based.addBase (k := .endBlock bs' k) b h)
  | .endBlock bs (.loopWhile c s k), b, h =>
      Based.of_endBlock (k := (Cont.loopWhile c s k).addBase b) (Based.addBase (k := .loopWhile c s k) b h)
  | .endBlock bs (.loopDo s c k), b, h =>
      Based.of_endBlock (k := (Cont.loopDo s c k).addBase b) (Based.addBase (k := .loopDo s c k) b h)
  | .endBlock bs (.loopFor c st s i k), b, h =>
      Based.of_endBlock (k := (Cont.loopFor c st s i k).addBase b) (Based.addBase (k := .loopFor c st s i k) b h)
  | .endBlock bs (.initRest b' t st k), b, h =>
      Based.of_endBlock (k := (Cont.initRest b' t st k).addBase b) (Based.addBase (k := .initRest b' t st k) b h)
  | .endBlock bs (.initSlots b' t sl k), b, h =>
      Based.of_endBlock (k := (Cont.initSlots b' t sl k).addBase b) (Based.addBase (k := .initSlots b' t sl k) b h)
  | .endBlock bs (.endSwitch k), b, h =>
      Based.of_endBlock (k := (Cont.endSwitch k).addBase b) (Based.addBase (k := .endSwitch k) b h)
  | .endBlock bs (.stmtExpr bs' v body e c k), b, h =>
      Based.of_endBlock (k := (Cont.stmtExpr bs' v body e c k).addBase b) (Based.addBase (k := .stmtExpr bs' v body e c k) b h)
  | .seq _ k, b, h | .loopWhile _ _ k, b, h | .loopDo _ _ k, b, h | .loopFor _ _ _ _ k, b, h
  | .initRest _ _ _ k, b, h | .initSlots _ _ _ k, b, h | .endSwitch k, b, h | .stmtExpr _ _ _ _ _ k, b, h =>
      Based.addBase (k := k) b h

/-- Adding a block to a continuation with a base puts it last among its
scopes. -/
theorem scopes_addBase : ∀ {k : Cont} (b : BlockId), Based k → (k.addBase b).scopes = k.scopes ++ [b]
  | .stop, _, h => h.elim
  | .endBlock bs .stop, b, _ => by simp [Cont.addBase, Cont.scopes]
  | .endBlock bs (.seq r k), b, h => by
      rw [addBase_endBlock (by nofun)]; simp [Cont.scopes, scopes_addBase (k := .seq r k) b h]
  | .endBlock bs (.endBlock bs' k), b, h => by
      rw [addBase_endBlock (by nofun)]; simp [Cont.scopes, scopes_addBase (k := .endBlock bs' k) b h]
  | .endBlock bs (.loopWhile c s k), b, h => by
      rw [addBase_endBlock (by nofun)]; simp [Cont.scopes, scopes_addBase (k := .loopWhile c s k) b h]
  | .endBlock bs (.loopDo s c k), b, h => by
      rw [addBase_endBlock (by nofun)]; simp [Cont.scopes, scopes_addBase (k := .loopDo s c k) b h]
  | .endBlock bs (.loopFor c st s i k), b, h => by
      rw [addBase_endBlock (by nofun)]; simp [Cont.scopes, scopes_addBase (k := .loopFor c st s i k) b h]
  | .endBlock bs (.initRest b' t st k), b, h => by
      rw [addBase_endBlock (by nofun)]; simp [Cont.scopes, scopes_addBase (k := .initRest b' t st k) b h]
  | .endBlock bs (.initSlots b' t sl k), b, h => by
      rw [addBase_endBlock (by nofun)]; simp [Cont.scopes, scopes_addBase (k := .initSlots b' t sl k) b h]
  | .endBlock bs (.endSwitch k), b, h => by
      rw [addBase_endBlock (by nofun)]; simp [Cont.scopes, scopes_addBase (k := .endSwitch k) b h]
  | .endBlock bs (.stmtExpr bs' v body e c k), b, h => by
      rw [addBase_endBlock (by nofun)]; simp [Cont.scopes, scopes_addBase (k := .stmtExpr bs' v body e c k) b h]
  | .seq _ k, b, h | .loopWhile _ _ k, b, h | .loopDo _ _ k, b, h | .loopFor _ _ _ _ k, b, h
  | .initRest _ _ _ k, b, h | .initSlots _ _ _ k, b, h | .endSwitch k, b, h => by
      simp [Cont.addBase, Cont.scopes, scopes_addBase (k := k) b h]
  | .stmtExpr _ _ _ _ _ k, b, h => by
      simp [Cont.addBase, Cont.scopes, scopes_addBase (k := k) b h]

theorem addBases_nil (k : Cont) : k.addBases [] = k := rfl

theorem addBases_cons (k : Cont) (b : BlockId) (bs : List BlockId) : k.addBases (b :: bs) = (k.addBase b).addBases bs := rfl

theorem addBases_append (k : Cont) (bs bs' : List BlockId) : k.addBases (bs ++ bs') = (k.addBases bs).addBases bs' := by
  simp [Cont.addBases, List.foldl_append]

theorem Based.addBases : ∀ (bs : List BlockId) {k : Cont}, Based k → Based (k.addBases bs)
  | [], _, h => h
  | b :: bs, _, h => Based.addBases bs (h.addBase b)

theorem scopes_addBases : ∀ (bs : List BlockId) {k : Cont}, Based k → (k.addBases bs).scopes = k.scopes ++ bs
  | [], _, _ => by simp [addBases_nil]
  | b :: bs, k, h => by
    rw [addBases_cons, scopes_addBases bs (h.addBase b), scopes_addBase b h]; simp

/-- Dropping, from a continuation with a base, the blocks just added to it,
none of them already a scope, restores it. -/
theorem dropBase_addBases : ∀ {k : Cont} (bs : List BlockId), Based k → (∀ x ∈ bs, x ∉ k.scopes) →
    (k.addBases bs).dropBase bs = k
  | .stop, _, h, _ => h.elim
  | .endBlock bs' .stop, bs, _, hx => by
      have e : ∀ bs₀ : List BlockId, ∀ l, (Cont.endBlock bs₀ .stop).addBases l = .endBlock (bs₀ ++ l) .stop := by
        intro bs₀ l
        induction l generalizing bs₀ with
        | nil => simp [addBases_nil]
        | cons b l ih => rw [addBases_cons]; simp only [Cont.addBase]; rw [ih]; simp
      rw [e]
      simp only [Cont.dropBase, Cont.endBlock.injEq, and_true]
      rw [List.filter_append]
      have h1 : bs'.filter (fun x => decide (x ∉ bs)) = bs' := by
        rw [List.filter_eq_self]; intro x hx'
        simp only [decide_eq_true_eq]; intro hb
        exact hx x hb (by simp [Cont.scopes, hx'])
      have h2 : bs.filter (fun x => decide (x ∉ bs)) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx'; simp [hx']
      rw [h1, h2, List.append_nil]
  | .endBlock bs' (.seq r k), bs, h, hx => wrapE (k := .seq r k) bs' bs h hx
  | .endBlock bs' (.endBlock b₀ k), bs, h, hx => wrapE (k := .endBlock b₀ k) bs' bs h hx
  | .endBlock bs' (.loopWhile c s k), bs, h, hx => wrapE (k := .loopWhile c s k) bs' bs h hx
  | .endBlock bs' (.loopDo s c k), bs, h, hx => wrapE (k := .loopDo s c k) bs' bs h hx
  | .endBlock bs' (.loopFor c st s i k), bs, h, hx => wrapE (k := .loopFor c st s i k) bs' bs h hx
  | .endBlock bs' (.initRest b₀ t st k), bs, h, hx => wrapE (k := .initRest b₀ t st k) bs' bs h hx
  | .endBlock bs' (.initSlots b₀ t sl k), bs, h, hx => wrapE (k := .initSlots b₀ t sl k) bs' bs h hx
  | .endBlock bs' (.endSwitch k), bs, h, hx => wrapE (k := .endSwitch k) bs' bs h hx
  | .endBlock bs' (.stmtExpr b₀ v body e c k), bs, h, hx => wrapE (k := .stmtExpr b₀ v body e c k) bs' bs h hx
  | .seq r k, bs, h, hx => wrap (W := .seq r) (fun _ _ => rfl) (fun _ _ => rfl) bs h hx (fun _ h' => h')
  | .loopWhile c s k, bs, h, hx => wrap (W := .loopWhile c s) (fun _ _ => rfl) (fun _ _ => rfl) bs h hx (fun _ h' => h')
  | .loopDo s c k, bs, h, hx => wrap (W := .loopDo s c) (fun _ _ => rfl) (fun _ _ => rfl) bs h hx (fun _ h' => h')
  | .loopFor c st s i k, bs, h, hx => wrap (W := .loopFor c st s i) (fun _ _ => rfl) (fun _ _ => rfl) bs h hx (fun _ h' => h')
  | .initRest b₀ t st k, bs, h, hx => wrap (W := .initRest b₀ t st) (fun _ _ => rfl) (fun _ _ => rfl) bs h hx (fun _ h' => h')
  | .initSlots b₀ t sl k, bs, h, hx => wrap (W := .initSlots b₀ t sl) (fun _ _ => rfl) (fun _ _ => rfl) bs h hx (fun _ h' => h')
  | .endSwitch k, bs, h, hx => wrap (W := .endSwitch) (fun _ _ => rfl) (fun _ _ => rfl) bs h hx (fun _ h' => h')
  | .stmtExpr b₀ v body e c k, bs, h, hx => wrap (W := .stmtExpr b₀ v body e c) (fun _ _ => rfl) (fun _ _ => rfl) bs h hx
      (fun _ h' => List.mem_append_right _ h')
where
  /-- A frame that is not the base passes the blocks to the inner
  continuation. -/
  wrap {W : Cont → Cont} {k : Cont} (hA : ∀ k b, (W k).addBase b = W (k.addBase b))
      (hD : ∀ k bs, (W k).dropBase bs = W (k.dropBase bs)) (bs : List BlockId) (h : Based k)
      (hx : ∀ x ∈ bs, x ∉ (W k).scopes) (hs : ∀ x, x ∈ k.scopes → x ∈ (W k).scopes) :
      ((W k).addBases bs).dropBase bs = W k := by
    have e : ∀ l k, (W k).addBases l = W (k.addBases l) := by
      intro l
      induction l with
      | nil => intro k; rfl
      | cons b l ih => intro k; rw [addBases_cons, hA, ih]; rfl
    rw [e, hD, dropBase_addBases bs h (fun x hb h' => hx x hb (hs x h'))]
  wrapE {k : Cont} (bs' bs : List BlockId) (h : Based (.endBlock bs' k)) (hx : ∀ x ∈ bs, x ∉ (Cont.endBlock bs' k).scopes)
      (hk : k ≠ .stop := by nofun) :
      ((Cont.endBlock bs' k).addBases bs).dropBase bs = .endBlock bs' k := by
    have hb := h.endBlock hk
    have e : ∀ l k, Based k → (Cont.endBlock bs' k).addBases l = .endBlock bs' (k.addBases l) := by
      intro l
      induction l with
      | nil => intro k _; rfl
      | cons b l ih =>
        intro k hk'
        rw [addBases_cons, addBase_endBlock hk'.ne_stop, ih _ (hk'.addBase b)]; rfl
    rw [e _ _ hb, dropBase_endBlock ((hb.addBases bs).ne_stop),
      dropBase_addBases bs hb (fun x hx' hk' => hx x hx' (by simp [Cont.scopes, hk']))]

/-- A good continuation has a base. -/
theorem GoodKAt.based {F : Flags} {P : Program} {a : Act} {k : Cont} : ∀ {B : List String}, GoodKAt F P a B k bf → Based k := by
  induction k with
  | stop => intro _ h; exact h.elim
  | endBlock _ k ih =>
    intro _ h
    obtain ⟨_, _, _, _, ⟨rfl, -⟩ | hk⟩ := h
    · trivial
    · exact Based.of_endBlock (ih hk)
  | seq _ k ih | loopWhile _ _ k ih | loopDo _ _ k ih | loopFor _ _ _ _ k ih => intro _ h; exact ih h.2
  | initRest _ _ _ k ih | initSlots _ _ _ k ih => intro _ h; exact ih h.2.2
  | endSwitch k ih => intro _ h; exact ih h
  | stmtExpr _ _ _ _ _ k ih => intro _ h; exact ih h.2.2.2.2.2

/-! ### The continuation of a full expression with temporaries -/

/-- `GoodKTAt` of a context with no temporaries is `GoodKAt`. -/
theorem goodKT_of_not {F : Flags} {P : Program} {a : Act} {B : List String} {c : ExprCont} {k : Cont}
    (hc : c.isTmps = false) : GoodKTAt F P a B c k bf ↔ GoodKAt F P a B k bf := by
  cases c <;> first | rfl | simp [ExprCont.isTmps] at hc

/-- The temporaries of a context with them. -/
theorem tmpsOf_addTmp (b : BlockId) (c : ExprCont) : (c.addTmp b).tmpsOf = c.tmpsOf ++ [b] := by
  cases c <;> rfl

/-- Adding a temporary keeps the context under the temporaries. -/
theorem base_addTmp (b : BlockId) (c : ExprCont) : (c.addTmp b).base = c.base := by
  cases c <;> rfl

/-- Adding a temporary to a good context. -/
theorem GoodCAt.addTmp {F : Flags} {P : Program} {a : Act} {B : List String} {c : ExprCont}
    (h : GoodCAt F L P a B c bf) (b : BlockId) : GoodCAt F L P a B (c.addTmp b) bf := by
  cases c with
  | tmps bs c => exact h
  | _ => exact ⟨h, rfl⟩

/-- Adding a fresh temporary to the continuation of a full expression. -/
theorem GoodKTAt.addTmp {F : Flags} {P : Program} {a : Act} {B : List String} {c : ExprCont} {k : Cont}
    (h : GoodKTAt F P a B c k bf) {b : BlockId} (hb : b ∉ k.scopes) :
    GoodKTAt F P a B (c.addTmp b) (k.addBase b) bf := by
  cases c with
  | tmps bs c =>
    obtain ⟨k₀, rfl, hf, hk⟩ := h
    refine ⟨k₀, by rw [addBases_append]; rfl, fun x hx => ?_, hk⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact hf x hx
    · simp only [List.mem_singleton] at hx; subst hx
      intro h'; apply hb
      rw [scopes_addBases _ hk.based]; exact List.mem_append_left _ h'
  | _ => exact ⟨k, rfl, by simpa using hb, h⟩

/-- The scopes of the continuation of a full expression with
temporaries: its good continuation's, then the temporaries. -/
theorem GoodKTAt.scopes {F : Flags} {P : Program} {a : Act} {B : List String} {c : ExprCont} {k : Cont}
    (h : GoodKTAt F P a B c k bf) : ∃ k₀, GoodKAt F P a B k₀ bf ∧ k = k₀.addBases c.tmpsOf ∧
      k.scopes = k₀.scopes ++ c.tmpsOf ∧ k.dropBase c.tmpsOf = k₀ := by
  cases c with
  | tmps bs c =>
    obtain ⟨k₀, rfl, hf, hk⟩ := h
    exact ⟨k₀, hk, rfl, scopes_addBases _ hk.based, dropBase_addBases _ hk.based hf⟩
  | _ =>
    refine ⟨k, h, rfl, by simp [ExprCont.tmpsOf], ?_⟩
    exact dropBase_addBases (bs := []) h.based (by simp)

/-! ### Memory -/

theorem ScopesOK.perm {m : Mem} {l l' : List BlockId} (hp : l.Perm l') (h : ScopesOK m l) : ScopesOK m l' :=
  ⟨hp.nodup_iff.1 h.1, fun b hb => h.2 b (hp.mem_iff.2 hb)⟩

/-- Leaving the temporaries' scope: they are the last of the current
scopes. -/
theorem MemOKAt.freeTail {m : Mem} {bs cur : List BlockId} {stk : List Frame}
    (h : MemOKAt ⟨fl, vo, va, am, mem⟩ L m (cur ++ bs) stk bf) :
    MemOKAt ⟨fl, vo, va, am, mem⟩ L (m.freeAll bs) cur stk bf ∧ SizeKeep m (m.freeAll bs) :=
  MemOKAt.freeAll ⟨h.1, h.2.1.perm (by simpa using List.perm_append_comm.append_right (stkScopes stk)), h.2.2⟩

/-- Entering a scope of fresh blocks after the current ones. -/
theorem MemOKAt.enterTail {m m' : Mem} {bs cur : List BlockId} {stk : List Frame} (h : MemOKAt ⟨fl, vo, va, am, mem⟩ L m cur stk bf)
    (hw' : MInv m') (hk : Keep m m') (hnd : bs.Nodup) (hfresh : ∀ b ∈ bs, m.next ≤ b)
    (hlive : ∀ b ∈ bs, ∃ blk, m'.blocks b = some blk ∧ blk.alive = true ∧ blk.owner = .unit) :
    MemOKAt ⟨fl, vo, va, am, mem⟩ L m' (cur ++ bs) stk bf := by
  have h' := h.enter hw' hk hnd hfresh hlive
  exact ⟨h'.1, h'.2.1.perm (by simpa using List.perm_append_comm.append_right (stkScopes stk)), h'.2.2⟩

/-- Marking a block shared keeps the invariant. -/
theorem pres_share {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    Pres m (m.update b { blk with shared := true }) :=
  pres_update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl

/-- The result temporary of a call returned in memory: a fresh block,
with no address yet. -/
theorem alloc_addr_none {m m₀ : Mem} {n al : Nat} {bt : BlockId}
    (halloc : m.alloc n al .untyped (.object true) .unit false = (m₀, bt)) :
    ∀ blk, m₀.blocks bt = some blk → blk.addr = none := by
  have h₁ := congrArg Prod.fst halloc; have h₂ := congrArg Prod.snd halloc
  simp only [alloc_snd] at h₁ h₂
  subst h₁ h₂
  intro blk hb
  rw [alloc_new] at hb; cases hb; rfl

/-- Revealing a block with no address asks a consistent placement of the
memory before it (`Mem.ValidAddr`). -/
theorem consistent_of_reveal_new {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Reveal m b m' a)
    (hn : ∀ blk, m.blocks b = some blk → blk.addr = none) : ∃ pl, Mem.Consistent m pl := by
  cases h with
  | known hb _ ha => rw [hn _ hb] at ha; cases ha
  | fresh _ _ _ hv => obtain ⟨-, -, -, -, pl, ⟨hc, -⟩, -⟩ := hv; exact ⟨pl, hc⟩

/-- Allocating the result temporary, with a consistent placement: a
fresh block, alive and the units', in the current scopes, last. -/
theorem MemOKAt.allocTmp {m m₀ : Mem} {n al : Nat} {bt : BlockId} {cur : List BlockId} {stk : List Frame}
    (h : MemOKAt ⟨fl, vo, va, am, mem⟩ L m cur stk bf) (halloc : m.alloc n al .untyped (.object true) .unit false = (m₀, bt))
    (hc : ∃ pl, Mem.Consistent m₀ pl) :
    MemOKAt ⟨fl, vo, va, am, mem⟩ L m₀ (cur ++ [bt]) stk bf ∧ Keep m m₀ ∧ bt ∉ cur := by
  have h₁ := congrArg Prod.fst halloc; have h₂ := congrArg Prod.snd halloc
  simp only [alloc_snd] at h₁ h₂
  subst h₁ h₂
  obtain ⟨hw', hk⟩ := alloc_pres hc h.1
  refine ⟨h.enterTail hw' hk (by simp) (by simp) (by simpa using ⟨_, alloc_new .., rfl, rfl⟩), hk, fun hb => ?_⟩
  obtain ⟨blk, hb', -⟩ := h.2.1.2 _ (List.mem_append_left _ hb)
  exact absurd (h.1.lt_next hb') (Nat.lt_irrefl _)

/-- A suspended full expression, given a fresh temporary. -/
theorem SuspOKAt.addTmp {m : Mem} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {bt : BlockId}
    (h : SuspOKAt ⟨fl, vo, va, am, mem⟩ L m e c k a bf) (hbt : bt ∉ k.scopes) :
    SuspOKAt ⟨fl, vo, va, am, mem⟩ L m e (c.addTmp bt) (k.addBase bt) a bf ∧ (k.addBase bt).scopes = k.scopes ++ [bt] := by
  obtain ⟨hact, P, B, hP, hge, hh, hnb, hl, hc, hk⟩ := h
  obtain ⟨k₀, hk₀, hkeq, -, -⟩ := GoodKTAt.scopes hk
  have hB : Based k := by rw [hkeq]; exact Based.addBases _ hk₀.based
  exact ⟨⟨hact, P, B, hP, hge, hh, hnb, by rw [base_addTmp]; exact hl, hc.addTmp bt, hk.addTmp hbt⟩, scopes_addBase bt hB⟩

/-- The frame of an internal call returned in memory, its temporary last
among the caller's scopes. -/
theorem MemOKAt.pushTmp {m : Mem} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {bt : BlockId} {stk : List Frame}
    (hm : MemOKAt ⟨fl, vo, va, am, mem⟩ L m (k.scopes ++ [bt]) stk bf) (hs : SuspOKAt ⟨fl, vo, va, am, mem⟩ L m e (c.addTmp bt) (k.addBase bt) a bf)
    (hsc : (k.addBase bt).scopes = k.scopes ++ [bt]) :
    MemOKAt ⟨fl, vo, va, am, mem⟩ L m [] (.internal e (c.addTmp bt) (k.addBase bt) a :: stk) bf :=
  ⟨hm.1, by simpa [stkScopes_cons, Frame.scopes, hsc] using hm.2.1, fun f hf => by
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hs
    · exact hm.2.2 f hf⟩

/-- The frame of a pending call out returned in memory, its temporary
the call's `outDest` (`PendOutAt`). -/
theorem MemOKAt.pushPendTmp {m : Mem} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {bt : BlockId} {stk : List Frame}
    {sym : String} {args : List AbiVal} {rt : QualType}
    (hm : MemOKAt ⟨fl, vo, va, am, mem⟩ L m (k.scopes ++ [bt]) stk bf) (hs : SuspOKAt ⟨fl, vo, va, am, mem⟩ L m e (c.addTmp bt) (k.addBase bt) a bf)
    (hsc : (k.addBase bt).scopes = k.scopes ++ [bt]) (ha : a.outDest = none)
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = true)
    (hsz : (objSize L.target (L.comps a.unit) (L.enums a.unit) rt.ty).isSome)
    (hal : (objAlign L.target (L.comps a.unit) (L.enums a.unit) rt.ty).isSome) :
    MemOKAt ⟨fl, vo, va, am, mem⟩ L m [] (.pending sym args [] rt e (c.addTmp bt) (k.addBase bt)
      { a with outDest := some (.blk bt 0 .whole) } :: stk) bf :=
  ⟨hm.1, by simpa [stkScopes_cons, Frame.scopes, hsc] using hm.2.1, fun f hf => by
    rcases List.mem_cons.1 hf with rfl | hf
    · refine ⟨show SuspOKAt _ _ _ _ _ _ { a with outDest := none } bf by rw [Act.outDest_none_eq ha]; exact hs,
        .inr ⟨_, rfl, hrm, by rw [tmpsOf_addTmp]; simp, hsz, hal⟩⟩
    · exact hm.2.2 f hf⟩

end VerifiedCC.Proof.Progress
