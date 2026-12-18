/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Assign

/-!
# The rules of `c_exec`

Each rule reduces `Exec Q` of a statement state to `Exec Q` of the
states its execution reaches, with the side conditions that make that
execution the only one: the value of a pure expression (`pureVal`), the
cell an assignment writes (`Asg`), the objects a block allocates
(`AllocLocals`). A loop is cut at its `while` with an invariant and a
variant (`exec_loop`), and a condition splits on its value
(`exec_while`, `exec_ite`).
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop}

theorem notAsm_discard : NotAsm .discard := by intro _ _ _ _ _ h; cases h
theorem notAsm_ret : NotAsm .ret := by intro _ _ _ _ _ h; cases h
theorem notAsm_whileCond {c body} : NotAsm (.whileCond c body) := by intro _ _ _ _ _ h; cases h
theorem notAsm_ite {t e} : NotAsm (.ite t e) := by intro _ _ _ _ _ h; cases h
theorem notAsm_init {b off ty} : NotAsm (.init b off ty) := by intro _ _ _ _ _ h; cases h

/-! ### Sequencing -/

theorem exec_nullSeq {s : Stmt} {rest k a stk m} (h : Exec L E log Q (.stmt s (.seq rest k) a stk m)) :
    Exec L E log Q (.stmt .null (.seq (s :: rest) k) a stk m) := only_nullSeq.exec h

theorem exec_nullSeqEnd {k a stk m} (h : Exec L E log Q (.stmt .null k a stk m)) :
    Exec L E log Q (.stmt .null (.seq [] k) a stk m) := only_nullSeqEnd.exec h

theorem exec_nullEnd {bs k a stk m} (h : Exec L E log Q (.stmt .null k a stk (m.freeAll bs))) :
    Exec L E log Q (.stmt .null (.endBlock bs k) a stk m) := only_nullEnd.exec h

theorem exec_nullWhile {c body k a stk m} (h : Exec L E log Q (.stmt (.while c body) k a stk m)) :
    Exec L E log Q (.stmt .null (.loopWhile c body k) a stk m) := only_nullWhile.exec h

theorem only_labelS {lb s k a stk m} : Only L E log (.stmt (.label lb s) k a stk m) (.stmt s k a stk m) :=
  ⟨.labelS, by intro l s'' hs; cases hs <;> simp_all⟩

theorem exec_label {lb s k a stk m} (h : Exec L E log Q (.stmt s k a stk m)) :
    Exec L E log Q (.stmt (.label lb s) k a stk m) := only_labelS.exec h

/-! ### Blocks -/

theorem allocLocals_det {a m xs a₁ m₁ bs₁ a₂ m₂ bs₂} (h₁ : AllocLocals L a m xs a₁ m₁ bs₁)
    (h₂ : AllocLocals L a m xs a₂ m₂ bs₂) : a₁ = a₂ ∧ m₁ = m₂ ∧ bs₁ = bs₂ := by
  induction h₁ generalizing a₂ m₂ bs₂ with
  | nil => cases h₂; exact ⟨rfl, rfl, rfl⟩
  | cons hlv hn _ _ ih =>
    cases h₂ with
    | cons hlv' hn' _ h' =>
      rw [hlv] at hlv'; cases hlv'
      rw [hn] at hn'; cases hn'
      obtain ⟨rfl, rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl, rfl⟩

/-- A block of one object allocates it at the next block. -/
theorem allocLocals_one {a m x a' m' bs} (h : AllocLocals L a m [x] a' m' bs) :
    ∃ lv n, a.localVar x = some lv ∧ objSize L.target (L.comps a.unit) lv.type.ty = some n ∧
      a' = a.bind x m.next ∧ bs = [m.next] ∧
      m' = (m.alloc n (localAlign L.target (L.comps a.unit) lv) (volRanges L.target (L.comps a.unit) n lv.type)
        (localKind lv.type) (regLike := regLikeIn a.body lv)).1 := by
  cases h with
  | cons hlv hn _ h' => cases h'; exact ⟨_, _, hlv, hn, rfl, rfl, rfl⟩

/-- **Entering a block**, which allocates its objects (`AllocLocals`;
the premise is the room to place them). -/
theorem exec_block {xs body k a stk m a' m' bs} (hal : AllocLocals L a m xs.toList a' m' bs)
    (h : Exec L E log Q (.stmt .null (.seq body.toList (.endBlock bs k)) a' stk m')) :
    Exec L E log Q (.stmt (.block xs body) k a stk m) := by
  refine Exec.det (.block hal) ?_ h
  intro l s hs
  cases hs with
  | block hal' => obtain ⟨rfl, rfl, rfl⟩ := allocLocals_det hal hal'; exact ⟨rfl, rfl⟩
  | blockUB _ hn => exact absurd ⟨_, _, _, hal⟩ hn

/-! ### Expressions in statements -/

/-- **An assignment statement.** -/
theorem exec_assignStmt {lhs rhs : Ast.Expr} {ty cat loc} {k a stk m} {b n s al v}
    (ha : Asg ⟨L, a⟩ m lhs rhs b n s al v) (h : Exec L E log Q (.stmt .null k a stk (storeMem m b n v))) :
    Exec L E log Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m) :=
  only_exprS.exec <| (exec_assign ha notAsm_discard).bind fun _ ⟨_, he⟩ => he ▸ only_discardV.exec h

/-- **A `while` loop's test**, split on the condition's value. -/
theorem exec_while {c : Ast.Expr} {body k a stk m} {x : Int} (hv : pureVal ⟨L, a⟩ m c = some x)
    (ht : x ≠ 0 → Exec L E log Q (.stmt body (.loopWhile c body k) a stk m))
    (hf : x = 0 → Exec L E log Q (.stmt .null k a stk m)) :
    Exec L E log Q (.stmt (.while c body) k a stk m) := by
  refine only_whileS.exec <| (exec_pure notAsm_whileCond (by simp [hv])).bind ?_
  rintro _ ⟨v, fp, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  refine only_whileV.exec ?_
  by_cases hx : x = 0
  · simpa [hx] using hf hx
  · simpa [hx] using ht hx

/-- **An `if` statement**, split on the condition's value. -/
theorem exec_ite {c : Ast.Expr} {t e : Stmt} {k a stk m} {x : Int} (hv : pureVal ⟨L, a⟩ m c = some x)
    (ht : x ≠ 0 → Exec L E log Q (.stmt t k a stk m)) (hf : x = 0 → Exec L E log Q (.stmt e k a stk m)) :
    Exec L E log Q (.stmt (.ite c t e) k a stk m) := by
  refine Exec.det .iteS (by intro l s hs; cases hs <;> simp_all) ?_
  refine (exec_pure notAsm_ite (by simp [hv])).bind ?_
  rintro _ ⟨v, fp, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  refine only_iteV.exec ?_
  by_cases hx : x = 0
  · simpa [hx] using hf hx
  · simpa [hx] using ht hx

/-- **`return e`** of a pure expression. -/
theorem exec_ret {e : Ast.Expr} {k a stk m} {x : Int} (hv : pureVal ⟨L, a⟩ m e = some x)
    (h : Exec L E log Q (.ret (.int x) k a stk m)) : Exec L E log Q (.stmt (.ret (some e)) k a stk m) := by
  refine only_retSome.exec <| (exec_pure notAsm_ret (by simp [hv])).bind ?_
  rintro _ ⟨v, fp, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  exact only_retV.exec h

/-! ### Loops -/

/-- **A loop cut at its test**: an invariant `inv` of the memory that
each pass through the body, from the test back to it, preserves while
it decreases the variant `μ`, unless it reaches `Q`. -/
theorem exec_loop {c : Ast.Expr} {body k a stk} (inv : Mem → Prop) (μ : Mem → Nat)
    (h : ∀ m, inv m → Exec L E log (fun st => Q st ∨ ∃ m', st = .stmt (.while c body) k a stk m' ∧ inv m' ∧ μ m' < μ m)
      (.stmt (.while c body) k a stk m)) :
    ∀ m, inv m → Exec L E log Q (.stmt (.while c body) k a stk m) := by
  intro m hm
  refine Exec.cut (fun st => ∃ m, st = .stmt (.while c body) k a stk m ∧ inv m)
    (fun st => match st with | .stmt _ _ _ _ m => μ m | _ => 0) ?_ _ ⟨m, rfl, hm⟩
  rintro _ ⟨m, rfl, hm⟩
  refine (h m hm).mono ?_
  rintro st (hq | ⟨m', rfl, hm', hlt⟩)
  · exact .inl hq
  · exact .inr ⟨⟨m', rfl, hm'⟩, hlt⟩

/-! ### Declarations -/

/-- **A declaration with a pure initialiser** of an integer object,
`int x = e;`. -/
theorem exec_init {x : String} {e : Ast.Expr} {k a stk m} {b : BlockId} {lv : LocalVar} {n : Nat} {s : Bool}
    {al : Nat} {v : Int} (hb : a.locals x = some b) (hlv : a.localVar x = some lv)
    (hcomp : holdsComp lv.type.ty = false) (hbf : bfSubobject L.target (L.comps a.unit) lv.type [] = none)
    (hacc : accessOf L.target lv.type = some (.int n s, al)) (hvol : lv.type.quals.volatile = false)
    (hc : CellAt m b n al) (hv : pureVal ⟨L, a⟩ m e = some v)
    (h : Exec L E log Q (.stmt .null k a stk (storeMem m b n v))) :
    Exec L E log Q (.stmt (.init x #[.store #[] e]) k a stk m) := by
  have hbf' : bfSubobject L.target (L.comps a.unit) lv.type (#[] : Array SubobjectStep).toList = none := hbf
  refine Exec.det (.initS hb hlv (.inl hcomp)) ?_ ?_
  · intro l st hs
    cases hs with
    | initS hb' hlv' => rw [hb] at hb'; cases hb'; rw [hlv] at hlv'; cases hlv'; exact ⟨rfl, rfl⟩
    | initAgg hb' hlv' hc' => rw [hlv] at hlv'; cases hlv'; simp [hcomp] at hc'
  have hsub : subobject L.target (L.comps a.unit) lv.type (#[] : Array SubobjectStep).toList = some (0, lv.type) := rfl
  have hnc : ∀ c, lv.type.ty = .composite c → volAbove (L.comps a.unit) lv.type (#[] : Array SubobjectStep).toList = false := by
    intro c hc'; simp [hc', holdsComp] at hcomp
  refine Exec.det (.initStore hsub hnc) ?_ ?_
  · intro l st hs
    cases hs with
    | initStore hs' => rw [hsub] at hs'; cases hs'; exact ⟨rfl, rfl⟩
    | initStoreBF hs' => rw [hbf'] at hs'; cases hs'
  refine (exec_pure notAsm_init (by simp [hv])).bind ?_
  rintro _ ⟨v', fp, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  have hinit := initialise_cell (s := s) hc v
  refine Exec.det (.initV hacc hvol hinit) ?_ ?_
  · intro l st hs
    cases hs
    all_goals first | (exfalso; val_generic) | skip
    case initV =>
      rename_i c' al' m'' hacc' _ hin
      rw [hacc] at hacc'; cases hacc'
      exact ⟨rfl, by rw [initialise_cell_inv hc hin]⟩
    all_goals exfalso
    case initAggUB => simp_all [holdsComp]
    all_goals (have hnp : lv.type.ty = .nullptr := ‹_›; simp [accessOf, chunkOf, hnp] at hacc)
  refine Exec.det .initNil (by intro l st hs; cases hs <;> simp_all) h

/-! ### Postconditions that are not vacuous -/

/-- Two `Exec` judgments from one state: every execution reaches the
first's postcondition with the second still to hold, or the reverse. -/
theorem Exec.both {R : State → Prop} {s : State} (h₁ : Exec L E log Q s) (h₂ : Exec L E log R s) :
    Exec L E log (fun t => (Q t ∧ Exec L E log R t) ∨ (R t ∧ Exec L E log Q t)) s := by
  induction h₁ with
  | done hq => exact .done (.inl ⟨hq, h₂⟩)
  | @step s hp hl hn ih =>
    cases h₂ with
    | done hr => exact .done (.inr ⟨hr, .step hp hl hn⟩)
    | step _ _ hn₂ => exact .step hp hl fun s' hs => ih s' hs (hn₂ s' hs)

/-- A return to the environment ends what `Exec` can say: its only
silent steps are undefined. -/
theorem exec_ret_top {v : Val} {k a m} (h : Exec L E log Q (.ret v k a [] m)) (hw : ¬ Q .wrong) :
    Q (.ret v k a [] m) := by
  cases h with
  | done hq => exact hq
  | step hp _ hn =>
    obtain ⟨s', hs⟩ := hp
    have : s' = .wrong := by cases hs <;> first | rfl | simp_all
    subst this
    exact absurd rfl ((hn _ hs).not_wrong hw)

/-- **Two postconditions of returns to the environment agree**: if every
execution from `s` returns with `Q` and every one returns with `R`,
some return has both. -/
theorem exec_ret_agree {R : State → Prop} {s : State} (h₁ : Exec L E log Q s) (h₂ : Exec L E log R s)
    (hQ : ∀ t, Q t → ∃ v k a m, t = .ret v k a [] m) (hR : ∀ t, R t → ∃ v k a m, t = .ret v k a [] m)
    (hwQ : ¬ Q .wrong) (hwR : ¬ R .wrong) : ∃ t, Q t ∧ R t := by
  obtain ⟨c, -, -, hc⟩ := (Exec.both h₁ h₂).run
  rcases hc with ⟨hq, hr⟩ | ⟨hr, hq⟩
  · obtain ⟨v, k, a, m, he⟩ := hQ _ hq
    rw [he] at hq hr
    exact ⟨_, hq, exec_ret_top hr hwR⟩
  · obtain ⟨v, k, a, m, he⟩ := hR _ hr
    rw [he] at hq hr
    exact ⟨_, exec_ret_top hq hwQ, hr⟩

/-! ### The rules with computed values

The forms `c_exec` applies: the value of a pure expression is
`(pureVal X m e).getD 0`, with the side condition that it has one, so
that applying a rule leaves no value to guess. -/

/-- `pureVal` as `c_exec` writes it. -/
abbrev valOf (L : Linked) (a : Act) (m : Mem) (e : Ast.Expr) : Int := (pureVal ⟨L, a⟩ m e).getD 0

theorem valOf_eq {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} {v : Int} (h : pureVal ⟨L, a⟩ m e = some v) :
    valOf L a m e = v := by simp [valOf, h]

theorem pureVal_valOf {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} (h : (pureVal ⟨L, a⟩ m e).isSome) :
    pureVal ⟨L, a⟩ m e = some (valOf L a m e) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp h; simp [valOf, hv]

theorem exec_assignStmt_auto {lhs rhs : Ast.Expr} {ty cat loc} {k a stk m} {r : VarRef} {t : QualType} {l : SrcPos}
    {b n s al} (hl : lhs = .mk (.var r) t .lvalue l) (hb : refBlock ⟨L, a⟩ r = some b) (ht : intTy t = true)
    (hd : declVol ⟨L, a⟩ r = false) (hacc : accessOf L.target t = some (.int n s, al)) (hc : CellAt m b n al)
    (hv : (pureVal ⟨L, a⟩ m rhs).isSome)
    (h : Exec L E log Q (.stmt .null k a stk (storeMem m b n (valOf L a m rhs)))) :
    Exec L E log Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m) :=
  exec_assignStmt ⟨⟨r, t, l, hl, hb, ht, hd, hacc⟩, hc, pureVal_valOf hv⟩ h

theorem exec_while_auto {c : Ast.Expr} {body k a stk m} (hv : (pureVal ⟨L, a⟩ m c).isSome)
    (ht : valOf L a m c ≠ 0 → Exec L E log Q (.stmt body (.loopWhile c body k) a stk m))
    (hf : valOf L a m c = 0 → Exec L E log Q (.stmt .null k a stk m)) :
    Exec L E log Q (.stmt (.while c body) k a stk m) :=
  exec_while (pureVal_valOf hv) ht hf

theorem exec_ite_auto {c : Ast.Expr} {t e : Stmt} {k a stk m} (hv : (pureVal ⟨L, a⟩ m c).isSome)
    (ht : valOf L a m c ≠ 0 → Exec L E log Q (.stmt t k a stk m))
    (hf : valOf L a m c = 0 → Exec L E log Q (.stmt e k a stk m)) :
    Exec L E log Q (.stmt (.ite c t e) k a stk m) :=
  exec_ite (pureVal_valOf hv) ht hf

theorem exec_ret_auto {e : Ast.Expr} {k a stk m} (hv : (pureVal ⟨L, a⟩ m e).isSome)
    (h : Exec L E log Q (.ret (.int (valOf L a m e)) k a stk m)) : Exec L E log Q (.stmt (.ret (some e)) k a stk m) :=
  exec_ret (pureVal_valOf hv) h

theorem exec_init_auto {x : String} {e : Ast.Expr} {k a stk m} {b : BlockId} {lv : LocalVar} {n : Nat} {s : Bool}
    {al : Nat} (hb : a.locals x = some b) (hlv : a.localVar x = some lv)
    (hcomp : holdsComp lv.type.ty = false) (hbf : bfSubobject L.target (L.comps a.unit) lv.type [] = none)
    (hacc : accessOf L.target lv.type = some (.int n s, al)) (hvol : lv.type.quals.volatile = false)
    (hc : CellAt m b n al) (hv : (pureVal ⟨L, a⟩ m e).isSome)
    (h : Exec L E log Q (.stmt .null k a stk (storeMem m b n (valOf L a m e)))) :
    Exec L E log Q (.stmt (.init x #[.store #[] e]) k a stk m) :=
  exec_init hb hlv hcomp hbf hacc hvol hc (pureVal_valOf hv) h

theorem exec_block_nil {body k a stk m}
    (h : Exec L E log Q (.stmt .null (.seq body.toList (.endBlock [] k)) a stk m)) :
    Exec L E log Q (.stmt (.block #[] body) k a stk m) :=
  exec_block .nil h

end VerifiedCC.Logic
