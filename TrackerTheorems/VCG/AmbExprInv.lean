/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbExpr
import TrackerTheorems.VCG.AmbRedB

/-!
# Inversions of the expression steps of the fragment

The expression rules of `Step` that no state of the fragment (`rfragOK`)
takes: calls, builtins, statement expressions, volatile accesses,
atomics and volatile read-modify-writes, each of whose redexes is at a
node outside the fragment (`NodeOK`). Then what the remaining rules read
of an expression, the same in related ones (`ERel`): conflicts
(`ExprConflict`, through `RExpr.touched`), the redexes of the slice
(`RedInSlice`) and the read-modify-writes in progress (`RExpr.rmwOpen`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### Rules no state of the fragment takes -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {T : Target} {es : Array EnumInfo}

/-- No builtin is at an evaluation position of the fragment (`Step.trap`,
`Step.allocaUB`). -/
theorem plug_builtin {e b args nm fe ty kids r' e'} (hp : Plug e (.op (.builtin b args nm fe) ty kids) r' e')
    (hf : rfragOK e = true) : False := by
  have := nodeOK_of_frag (Plug.frag hp hf).1
  simp [NodeOK] at this

/-- The same where a builtin returns (`Step.alloca`). -/
theorem plugRet_builtin {e b args nm fe ty kids r' e'} (hp : PlugRet e (.op (.builtin b args nm fe) ty kids) r' e')
    (hf : rfragOK e = true) : False := by
  have := nodeOK_of_frag (PlugRet.frag hp hf).1
  simp [NodeOK] at this

/-- No call is at an evaluation position of the fragment (`Step.callUB`,
`Step.callPreUB`, `Step.callPreCompUB`). -/
theorem plug_call {e fn args fty gen ty kids r' e'} (hp : Plug e (.op (.call fn args fty gen) ty kids) r' e')
    (hf : rfragOK e = true) : False := by
  have := nodeOK_of_frag (Plug.frag hp hf).1
  simp [NodeOK] at this

/-- No call starts in the fragment (`Step.call`). -/
theorem callStep_frag {e c k stk m l s} (h : CallStep L E log e c k a stk m l s) (hf : rfragOK e = true) : False := by
  cases h <;> exact plug_call (by assumption) hf

/-- No statement expression is at an evaluation position of the fragment
(`Step.stmtExprS`, `Step.stmtExprUB`). -/
theorem plug_stmtExpr {e xs body v ty cat loc r' e'} (hp : Plug e (.src (.mk (.stmtExpr xs body v) ty cat loc)) r' e')
    (hf : rfragOK e = true) : False := by
  have := (Plug.frag hp hf).1
  simp [rfragOK, ExprOK, VerifiedCC.Frontend.Slice.Expr.anyNode, NodeOK] at this

/-- A volatile access is no redex of the fragment. -/
theorem volStep_frag {r m ev r' m'} (h : VolStep L a r m ev r' m') (hf : rfragOK r = true) : False := by
  cases h <;> (have := nodeOK_of_frag hf; simp_all [NodeOK])

theorem volRedex_frag {r} (h : VolRedex T es r) (hf : rfragOK r = true) : False := by
  unfold VolRedex at h
  split at h
  · have := nodeOK_of_frag hf; simp_all [NodeOK]
  · have := nodeOK_of_frag hf; simp_all [NodeOK]
  · exact h

/-- `Step.vol`. -/
theorem plug_volStep {e r r' e' m ev r'' m'} (hp : Plug e r r' e') (h : VolStep L a r m ev r'' m')
    (hf : rfragOK e = true) : False := volStep_frag h (Plug.frag hp hf).1

/-- `Step.volUB`. -/
theorem plug_volRedex {e r r' e'} (hp : Plug e r r' e') (h : VolRedex T es r) (hf : rfragOK e = true) : False :=
  volRedex_frag h (Plug.frag hp hf).1

theorem atomicNodeIn_not_ok {n : ExprNode} (h : AtomicNodeIn T es n) : NodeOK n = false := by
  cases n <;> simp_all [AtomicNodeIn, NodeOK]

theorem atomicRedex_frag {r} (h : AtomicRedex T es r) (hf : rfragOK r = true) : False := by
  cases r with
  | op n ty kids =>
    have := nodeOK_of_frag hf
    rw [atomicNodeIn_not_ok h.2] at this; cases this
  | _ => exact h

theorem atomicStep_frag {X r m acc r' m'} (h : AtomicStep X r m acc r' m') (hf : rfragOK r = true) : False := by
  cases h <;> (have := nodeOK_of_frag hf; simp_all [NodeOK])

theorem atomicVolStep_frag {r m ev r' m'} (h : AtomicVolStep L a r m ev r' m') (hf : rfragOK r = true) : False := by
  cases h <;> (have := nodeOK_of_frag hf; simp_all [NodeOK])

theorem atomicUBSome_frag {X r m} (h : AtomicUBSome X r m) (hf : rfragOK r = true) : False := by
  cases h <;> (have := nodeOK_of_frag hf; simp_all [NodeOK])

/-- `Step.atomic`. -/
theorem plugRet_atomicStep {X e r r' e' m acc r'' m'} (hp : PlugRet e r r' e') (h : AtomicStep X r m acc r'' m')
    (hf : rfragOK e = true) : False := atomicStep_frag h (PlugRet.frag hp hf).1

/-- `Step.atomicVol`. -/
theorem plugRet_atomicVolStep {e r r' e' m ev r'' m'} (hp : PlugRet e r r' e') (h : AtomicVolStep L a r m ev r'' m')
    (hf : rfragOK e = true) : False := atomicVolStep_frag h (PlugRet.frag hp hf).1

/-- `Step.atomicUB`, `Step.atomicVolUB`, `Step.atomicHitUB`. -/
theorem plug_atomicRedex {e r r' e'} (hp : Plug e r r' e') (h : AtomicRedex T es r) (hf : rfragOK e = true) : False :=
  atomicRedex_frag h (Plug.frag hp hf).1

/-- `Step.atomicUBSome`. -/
theorem plug_atomicUBSome {X e r r' e' m} (hp : Plug e r r' e') (h : AtomicUBSome X r m) (hf : rfragOK e = true) :
    False := atomicUBSome_frag h (Plug.frag hp hf).1

theorem volRMW_frag {P r m evs r' m'} (h : VolRMW T es P r m evs r' m') (hf : rfragOK r = true) : False := by
  cases h <;> (have := nodeOK_of_frag hf; simp_all [NodeOK])

theorem volRMWRedex_frag {r} (h : VolRMWRedex T es r) (hf : rfragOK r = true) : False := by
  unfold VolRMWRedex at h
  split at h <;> first | exact h | (have := nodeOK_of_frag hf; simp_all [NodeOK])

/-- `Step.volRMW`, `Step.volRMWReadConflictUB`, `Step.asmVolRMWConflictUB`,
`Step.asmVolRMWConflictTmpsUB`. -/
theorem plug2_volRMW {P e r ra ea rb eb m evs r' m'} (hp : Plug2 e r ra ea rb eb) (h : VolRMW T es P r m evs r' m')
    (hf : rfragOK e = true) : False := volRMW_frag h (Plug.frag hp.plug hf).1

/-- `Step.volRMWUB`. -/
theorem plug_volRMWRedex {e r r' e'} (hp : Plug e r r' e') (h : VolRMWRedex T es r) (hf : rfragOK e = true) : False :=
  volRMWRedex_frag h (Plug.frag hp hf).1

end

/-! ### What the rules read, the same in related expressions -/

section
variable {K : KG} {M : Mem}

theorem ERels.get' {ks ksv : List RExpr} (h : ERels K M ks ksv) :
    ∀ {i : Nat} {kv : RExpr}, ksv[i]? = some kv → ∃ k, ks[i]? = some k ∧ ERel K M k kv := by
  intro i kv hk
  induction ksv generalizing ks i with
  | nil => simp at hk
  | cons e es ih =>
    cases h with
    | cons he hs =>
      cases i with
      | zero => simp at hk; subst hk; exact ⟨_, rfl, he⟩
      | succ i => exact ih hs (by simpa using hk)

theorem ERels.take : ∀ {ks ksv : List RExpr}, ERels K M ks ksv → ∀ i, ERels K M (ks.take i) (ksv.take i)
  | _, _, .nil, _ => by simp; exact .nil
  | _, _, .cons _ _, 0 => .nil
  | _, _, .cons he hs, i + 1 => .cons he (ERels.take hs i)

theorem ERels.unseq {ks ksv : List RExpr} (h : ERels K M ks ksv) (n : ExprNode) :
    ERels K M (unseqKids n ks) (unseqKids n ksv) := by
  unfold unseqKids
  split
  · exact h.take 2
  · exact h

theorem ERels.done_all' : ∀ {ks ksv : List RExpr}, ERels K M ks ksv → (∀ k ∈ ksv, k.done.isSome) →
    ∀ k ∈ ks, k.done.isSome
  | _, _, .nil, _ => by simp
  | _, _, .cons h₁ hs, hd => by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [← h₁.done]; exact hd _ (List.mem_cons_self ..)
    · exact ERels.done_all' hs (fun k hk => hd k (List.mem_cons_of_mem _ hk)) k hk

mutual
/-- Related expressions have made the same accesses. -/
theorem ERel.touched : ∀ {e ev : RExpr}, ERel K M e ev → ev.touched = e.touched
  | _, _, .src _ => rfl
  | _, _, .val _ _ => rfl
  | _, _, .loc _ _ => rfl
  | _, _, .held _ _ => rfl
  | _, _, .hole _ => rfl
  | _, _, .op _ _ hs => by simp only [RExpr.touched]; exact ERels.touched hs
  | _, _, .seqd _ _ _ h => by simp only [RExpr.touched, ERel.touched h]
  | _, _, .pend _ h => by simp only [RExpr.touched]; exact ERel.touched h

theorem ERels.touched : ∀ {ks ksv : List RExpr}, ERels K M ks ksv → touchedList ksv = touchedList ks
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [touchedList, ERel.touched h, ERels.touched hs]
end

theorem ERels.kidsConflict {ks ksv : List RExpr} (h : ERels K M ks ksv) : KidsConflict ksv ↔ KidsConflict ks := by
  constructor
  · rintro ⟨i, j, ki, kj, hij, hi, hj, hc⟩
    obtain ⟨k₁, h₁, e₁⟩ := h.get' hi
    obtain ⟨k₂, h₂, e₂⟩ := h.get' hj
    exact ⟨i, j, k₁, k₂, hij, h₁, h₂, by rw [← e₁.touched, ← e₂.touched]; exact hc⟩
  · rintro ⟨i, j, ki, kj, hij, hi, hj, hc⟩
    obtain ⟨k₁, h₁, e₁⟩ := h.get hi
    obtain ⟨k₂, h₂, e₂⟩ := h.get hj
    exact ⟨i, j, k₁, k₂, hij, h₁, h₂, by rw [e₁.touched, e₂.touched]; exact hc⟩

/-- An evaluation position of the real expression is one of the view's,
at a related redex. -/
theorem ERel.plug_ex {e r r' e' : RExpr} (hp : Plug e r r' e') :
    ∀ {ev}, ERel K M e ev → ∃ rv ev', Plug ev rv r' ev' ∧ ERel K M r rv := by
  induction hp with
  | here => intro ev h; exact ⟨ev, _, .here, h⟩
  | kid hi _ ih =>
    intro ev h
    cases h with
    | op _ _ hs =>
      obtain ⟨kv, hkv, hk⟩ := hs.get hi
      obtain ⟨rv, _, hp', hr⟩ := ih hk
      exact ⟨rv, _, .kid hkv hp', hr⟩
  | seqd _ ih =>
    intro ev h
    cases h with
    | seqd _ _ _ he =>
      obtain ⟨rv, _, hp', hr⟩ := ih he
      exact ⟨rv, _, .seqd hp', hr⟩
  | pend _ ih =>
    intro ev h
    cases h with
    | pend _ he =>
      obtain ⟨rv, _, hp', hr⟩ := ih he
      exact ⟨rv, _, .pend hp', hr⟩

/-- An evaluation position of the view's expression is one of the real
one, at a related redex. -/
theorem ERel.plug_ex' {ev rv rv' ev' : RExpr} (hp : Plug ev rv rv' ev') :
    ∀ {e}, ERel K M e ev → ∃ r e', Plug e r rv' e' ∧ ERel K M r rv := by
  induction hp with
  | here => intro e h; exact ⟨e, _, .here, h⟩
  | kid hi _ ih =>
    intro e h
    cases h with
    | op _ _ hs =>
      obtain ⟨k, hk, hkr⟩ := hs.get' hi
      obtain ⟨r, _, hp', hr⟩ := ih hkr
      exact ⟨r, _, .kid hk hp', hr⟩
  | seqd _ ih =>
    intro e h
    cases h with
    | seqd _ _ _ he =>
      obtain ⟨r, _, hp', hr⟩ := ih he
      exact ⟨r, _, .seqd hp', hr⟩
  | pend _ ih =>
    intro e h
    cases h with
    | pend _ he =>
      obtain ⟨r, _, hp', hr⟩ := ih he
      exact ⟨r, _, .pend hp', hr⟩

/-- **Conflicts of related expressions** (`ExprConflict`): the same. -/
theorem ERel.exprConflict {e ev : RExpr} (h : ERel K M e ev) : ExprConflict ev ↔ ExprConflict e := by
  constructor
  · rintro ⟨n, ty, kids, r', e', hp, hc⟩
    obtain ⟨r, e'', hp', hr⟩ := h.plug_ex' hp
    cases hr with
    | op _ _ hs => exact ⟨n, ty, _, r', e'', hp', ((hs.unseq n).kidsConflict).mp hc⟩
  · rintro ⟨n, ty, kids, r', e', hp, hc⟩
    obtain ⟨rv, ev', hp', hr⟩ := h.plug_ex hp
    cases hr with
    | op _ _ hs => exact ⟨n, ty, _, r', ev', hp', ((hs.unseq n).kidsConflict).mpr hc⟩

/-- **Redexes of the slice** (`RedInSlice`), both ways. -/
theorem ERel.redInSlice' {T : Target} {es : Array EnumInfo} {r rv : RExpr} (h : ERel K M r rv)
    (hs : RedInSlice T es rv) : RedInSlice T es r := by
  cases h with
  | op n ty hks => exact ⟨hks.done_all' hs.1, hs.2⟩
  | seqd n ty fp he => simp only [RedInSlice] at hs ⊢; rw [← he.done]; exact hs
  | pend => trivial
  | _ => exact hs

theorem ERel.redInSlice_iff {T : Target} {es : Array EnumInfo} {r rv : RExpr} (h : ERel K M r rv) :
    RedInSlice T es rv ↔ RedInSlice T es r :=
  ⟨h.redInSlice', h.redInSlice⟩

/-! #### Read-modify-writes in progress -/

/-- What `heldRead` reads of an operand: a location, a value, held bytes. -/
def isLocE : RExpr → Bool
  | .loc _ _ => true
  | _ => false

def isValE : RExpr → Bool
  | .val _ _ => true
  | _ => false

def isHeldE : RExpr → Bool
  | .val (.agg _) [] => true
  | _ => false

theorem ERel.isLocE {e ev : RExpr} (h : ERel K M e ev) : isLocE ev = isLocE e := by
  cases h <;> rfl

theorem ERel.isValE {e ev : RExpr} (h : ERel K M e ev) : isValE ev = isValE e := by
  cases h <;> rfl

theorem ERel.isHeldE {e ev : RExpr} (h : ERel K M e ev) : isHeldE ev = isHeldE e := by
  cases h with
  | val fp hv =>
    rcases hv with ⟨rfl, -⟩ | ⟨p, pv, rfl, rfl, -⟩
    · rfl
    · rfl
  | held fp _ => cases fp <;> rfl
  | _ => rfl

theorem heldRead_three (n : ExprNode) (a b c : RExpr) :
    heldRead n [a, b, c] = (isLocE a && isHeldE c && heldRead n [.loc (.blk 0 0 .whole) [], .hole [], .val (.agg []) []]) := by
  cases a with
  | loc p f =>
    cases c with
    | val v fp => cases v <;> cases fp <;> simp [heldRead, isLocE, isHeldE]
    | _ => simp [heldRead, isLocE, isHeldE]
  | _ => simp [heldRead, isLocE, isHeldE]

theorem heldRead_four (n : ExprNode) (a b c d : RExpr) :
    heldRead n [a, b, c, d] = (isLocE a && isValE b && isHeldE c &&
      heldRead n [.loc (.blk 0 0 .whole) [], .val .void [], .val (.agg []) [], .hole []]) := by
  cases a with
  | loc p f =>
    cases b with
    | val w g =>
      cases c with
      | val v fp => cases v <;> cases fp <;> simp [heldRead, isLocE, isValE, isHeldE]
      | _ => simp [heldRead, isLocE, isValE, isHeldE]
    | _ => simp [heldRead, isLocE, isValE, isHeldE]
  | _ => simp [heldRead, isLocE, isValE, isHeldE]

theorem ERels.heldRead (n : ExprNode) : ∀ {ks ksv : List RExpr}, ERels K M ks ksv → heldRead n ksv = heldRead n ks
  | [], [], .nil => rfl
  | [_], [_], .cons _ .nil => by simp [VerifiedCC.C.heldRead]
  | [_, _], [_, _], .cons _ (.cons _ .nil) => by simp [VerifiedCC.C.heldRead]
  | [a, b, c], [a', b', c'], .cons h₁ (.cons _ (.cons h₃ .nil)) => by
    rw [heldRead_three n a' b' c', heldRead_three n a b c, h₁.isLocE, h₃.isHeldE]
  | [a, b, c, d], [a', b', c', d'], .cons h₁ (.cons h₂ (.cons h₃ (.cons _ .nil))) => by
    rw [heldRead_four n a' b' c' d', heldRead_four n a b c d, h₁.isLocE, h₂.isValE, h₃.isHeldE]
  | _ :: _ :: _ :: _ :: _ :: _, _ :: _ :: _ :: _ :: _ :: _, .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => by
    simp [VerifiedCC.C.heldRead]

mutual
/-- **Read-modify-writes in progress** (`RExpr.rmwOpen`): the same in
related expressions. -/
theorem ERel.rmwOpen : ∀ {e ev : RExpr}, ERel K M e ev → ev.rmwOpen = e.rmwOpen
  | _, _, .src _ => rfl
  | _, _, .val _ _ => rfl
  | _, _, .loc _ _ => rfl
  | _, _, .held _ _ => rfl
  | _, _, .hole _ => rfl
  | _, _, .op n _ hs => by simp only [RExpr.rmwOpen, ERels.heldRead n hs, ERels.rmwOpen hs]
  | _, _, .seqd _ _ _ h => by simp only [RExpr.rmwOpen]; exact ERel.rmwOpen h
  | _, _, .pend hst h => by simp only [RExpr.rmwOpen, hst.2.2.1, ERel.rmwOpen h]

theorem ERels.rmwOpen : ∀ {ks ksv : List RExpr}, ERels K M ks ksv → rmwOpenList ksv = rmwOpenList ks
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [rmwOpenList, ERel.rmwOpen h, ERels.rmwOpen hs]
end

end

/-- Close a goal whose step needs a redex outside the fragment. -/
macro "frag_vac " h:term : tactic =>
  `(tactic| (exfalso; first
    | exact plug_builtin ‹_› $h
    | exact plugRet_builtin ‹_› $h
    | exact plug_call ‹_› $h
    | exact callStep_frag ‹_› $h
    | exact plug_stmtExpr ‹_› $h
    | exact plug_volStep ‹_› ‹_› $h
    | exact plug_volRedex ‹_› ‹_› $h
    | exact plugRet_atomicStep ‹_› ‹_› $h
    | exact plugRet_atomicVolStep ‹_› ‹_› $h
    | exact plug_atomicRedex ‹_› ‹_› $h
    | exact plug_atomicUBSome ‹_› ‹_› $h
    | exact plug2_volRMW ‹_› ‹_› $h
    | exact plug_volRMWRedex ‹_› ‹_› $h))

end VerifiedCC.Logic.VCG
