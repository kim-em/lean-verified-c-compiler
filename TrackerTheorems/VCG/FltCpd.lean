/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AssignFlt
import TrackerTheorems.VCG.CompoundLt

/-!
# Floating compound assignments through an lvalue

`lhs op= rhs` (C17 6.5.16.2) for a non-volatile floating lvalue `lhs` that
`locVal` locates as a whole object (`.blk b off .whole`), whose bytes are a
writable slot (as `AsgLF`'s, `AssignFlt.lean`) holding the bits of a
floating value `x`, against
`Red.fcompound`, as nauty.c:693's `MULTIPLY` (`stats->grpsize1 *= index`,
`stats->grpsize1 /= 1e10`).

Covered: the computation type is the left operand's own floating type
(the same format `f` for the read, the arithmetic and the store; not
`float op= double`; the fixture's instance is `double op= double`), and
the right operand `rhs` is either a floating constant (`FltCst`) or the
implicit usual arithmetic conversion (`.usualArith`, not an explicit
`.cast`) to `f` of an integer expression of at most 64 bits whose value
`pureVal` gives (`IntFlt`; `index` in `grpsize1 *= index`) (`FOp`).

`Red.fcompound` is relational: the read is converted to the computation
type by `FltConv` (any result it permits), combined by `FltArith` (any
result `BinPermitted` permits) and converted back by `FltConv`, so a
compound has a result for each permitted outcome. `FCpdRes f o x y z'`
says `z'` is one; the rules quantify over every such `z'` and never pick
one.

* `FR`: the forms of the right operand's evaluation.
* `CpdLF`: the premises; `CSLF`: the forms of the evaluation.
* `reach_fcompoundL`, `reach_fcompoundLStmt`: each execution reaches the
  store of one permitted result; the continuation is taken for every
  permitted result.
* `reach_vcg_fcompoundAt`: the statement rule, with `reach_vcg_asgFltConstAt`'s frame.
* `reach_vcg_compoundAt`: the integer compound statement rule (`CpdL`) with
  the same frame.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run


/-! ### A floating cell -/

/-- `x` is a value of the floating format `f`. -/
def FltOf : FFmt → Val → Prop
  | .f32, .f32 _ => True
  | .f64, .f64 _ => True
  | _, _ => False

theorem fltOfBytes_of_bits {f : FFmt} {x : Val} (hx : FltOf f x) {ints : List (BitVec 8)}
    (h : intOfBytes false ints = fltBits x) : fltOfBytes f ints = x := by
  cases f <;> cases x <;> simp [FltOf] at hx <;> simp only [intOfBytes, Bool.false_eq_true, ↓reduceIte, fltBits,
    Int.natCast_inj] at h <;> simp [fltOfBytes, h]

/-- **A read of a floating cell at an offset reads its value**, leaving the
memory as it is: the cell's bytes, as an unsigned integer, are `x`'s bits. -/
theorem load_fltCell {m : Mem} {ps : PtrSub} {b : BlockId} {off : Nat} {f : FFmt} {al : Nat} {x : Val}
    (hx : FltOf f x) (h : cellValAt m b off f.bytes false al = some (fltBits x)) :
    m.Load (.flt f) al (.blk b off ps) b off m x := by
  obtain ⟨blk, ints, hb, hok, hi, hv⟩ := cellValAt_some h
  have := Mem.Load.mk (c := .flt f) (al := al) (p := .blk b off ps) (resolve_at (ps := ps) hb hok) hb
    (Mem.Decode.flt (f := f) (exposeFrags_of_ints _ hi) (intBytes_of_ints _ hi))
  rwa [fltOfBytes_of_bits hx hv.symm] at this

theorem load_fltCell_inv {m : Mem} {b : BlockId} {off : Nat} {f : FFmt} {al : Nat} {x : Val} (hx : FltOf f x)
    (h : cellValAt m b off f.bytes false al = some (fltBits x)) {ps : PtrSub} {b' off' : Nat} {m' : Mem} {v' : Val}
    (hl : m.Load (.flt f) al (.blk b off ps) b' off' m' v') : b' = b ∧ off' = off ∧ m' = m ∧ v' = x := by
  obtain ⟨blk, ints, hb, hok, hi, hv⟩ := cellValAt_some h
  cases hl with
  | mk hr hb' hd =>
    obtain ⟨rfl, rfl⟩ := resolve_at_inv hr
    rw [hb] at hb'; cases hb'
    simp only [Mem.commit, Chunk.size] at hd
    cases hd with
    | flt he hbytes =>
      obtain rfl := exposeFrags_ints hi he
      rw [intBytes_of_ints _ hi] at hbytes; cases hbytes
      exact ⟨rfl, rfl, rfl, fltOfBytes_of_bits hx hv.symm⟩
    | indet _ _ he hbytes =>
      obtain rfl := exposeFrags_ints hi he
      rw [intBytes_of_ints _ hi] at hbytes; cases hbytes

theorem loadV_fltCell {m : Mem} {ps : PtrSub} {b : BlockId} {off : Nat} {f : FFmt} {al : Nat} {x : Val}
    (hx : FltOf f x) (h : cellValAt m b off f.bytes false al = some (fltBits x)) :
    m.LoadV (.flt f) al (.blk b off ps) b off m x :=
  Mem.LoadV.ofLoad (load_fltCell hx h) (by cases f <;> cases x <;> simp_all [FltOf])
    (by cases f <;> cases x <;> simp_all [FltOf])

theorem loadV_fltCell_inv {m : Mem} {b : BlockId} {off : Nat} {f : FFmt} {al : Nat} {x : Val} (hx : FltOf f x)
    (h : cellValAt m b off f.bytes false al = some (fltBits x)) {ps : PtrSub} {b' off' : Nat} {m' : Mem} {v' : Val}
    (hl : m.LoadV (.flt f) al (.blk b off ps) b' off' m' v') : b' = b ∧ off' = off ∧ m' = m ∧ v' = x := by
  cases hl with
  | wide _ hl hx' hp _ =>
    obtain ⟨rfl, rfl, -, -⟩ := load_fltCell_inv hx h hl
    cases hp with
    | mk hb _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      obtain ⟨x', hx''⟩ := cellValAt_byte h hb (i := i) (by simpa [hx', Chunk.size] using hi)
      rw [hx''] at hu; cases hu
  | other _ hl => exact load_fltCell_inv hx h hl

/-! ### The right operand -/

/-- `rhs` is the implicit usual arithmetic conversion (`.usualArith`, not
an explicit `.cast`) to the floating format `f` of an integer expression
`e` of an integer kind of at most 64 bits (not `__int128`), whose value `v`
`pureVal` gives; `y` is `intToFlt`'s result for `v`. -/
def IntFlt (X : Ctx) (m : Mem) (rhs : Ast.Expr) (f : FFmt) (y : Val) : Prop :=
  ∃ e cst fe rp t c l k₁ fk v, rhs = .mk (.conv .usualArith e cst fe rp) t c l ∧
    intKindIn (X.L.prog X.act.unit).enums e.ty.ty = some k₁ ∧ X.L.target.intWidth k₁ ≤ 64 ∧ t.ty = .float fk ∧
    fltFmt X.L.target fk = some f ∧ pureVal X m e = some v ∧ intToFlt X.L.target k₁ f v = y

/-- **The right operands covered**: a floating constant (`FltCst`), or an
`IntFlt` usual arithmetic conversion to floating of an integer expression
`pureVal` evaluates, of at most 64 bits (module documentation). -/
def FOp (X : Ctx) (m : Mem) (rhs : Ast.Expr) (f : FFmt) (y : Val) : Prop :=
  FltCst X rhs f y ∨ IntFlt X m rhs f y

/-- **The forms of the right operand's evaluation**: the source; the
conversion over its operand's forms; the value. -/
inductive FR (X : Ctx) (m : Mem) (rhs : Ast.Expr) (y : Val) : RExpr → Prop
  | src : FR X m rhs y (.src rhs)
  | cv {e cst fe rp t c l ke} : rhs = .mk (.conv .usualArith e cst fe rp) t c l → PE X m e ke →
      FR X m rhs y (.op (.conv .usualArith e cst fe rp) t [ke])
  | val {fp} : Reads fp → FR X m rhs y (.val y fp)

section
variable {X : Ctx} {m : Mem} {rhs : Ast.Expr} {f : FFmt} {y : Val} {r : RExpr}

theorem FR.not_pend (h : FR X m rhs y r) : ∀ st r', r ≠ .pend st r' := by
  intro st r' he; subst he; cases h

theorem FR.not_loc (h : FR X m rhs y r) : ∀ p fp, r ≠ .loc p fp := by
  intro p fp he; subst he; cases h

theorem FR.done {fp : Footprint} (h : FR X m rhs y r) (hd : r.done = some fp) : r = .val y fp ∧ Reads fp := by
  cases h with
  | src => simp [RExpr.done] at hd
  | cv => simp [RExpr.done] at hd
  | val hf => simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩

theorem FR.reads (h : FR X m rhs y r) : Reads r.touched := by
  cases h with
  | src => exact reads_nil
  | cv _ he => simpa [RExpr.touched, touchedList] using he.reads
  | val hf => simpa [RExpr.touched] using hf

theorem FR.not_callReadyIn (h : FR X m rhs y r) : ¬ CallReadyIn r := by
  have key : ∀ {r₀ x e'}, Plug r r₀ x e' → r₀ = r ∨ ∃ e₀, PE X m e₀ r₀ := by
    intro r₀ x e' hp
    cases h with
    | src => exact .inl (plug_src hp).1
    | cv _ he =>
      rcases plug_single hp with ⟨rfl, -⟩ | ⟨k', hp', -⟩
      · exact .inl rfl
      · obtain ⟨e₀, he₀, -⟩ := plug_PE hp' he; exact .inr ⟨_, he₀⟩
    | val => exact .inl (plug_val hp).1
  rintro (⟨f, args, fty, gen, ty, kids, x, e', hp, -⟩ | ⟨b, args, nm, fe, ty, kids, x, e', -, hp, -⟩) <;>
  · rcases key hp with he | ⟨e₀, he₀⟩
    · subst he; cases h
    · cases he₀

/-- The modeled `.usualArith` conversion to floating of an integer of a kind
of at most 64 bits (`hw`; not `wideToFlt`) has the one result `intToFlt`
(the target profile's rounding, C17 6.3.1.4p2). -/
theorem conv_intFlt_inv {T : Target} {P : Program} {m m' : Mem} {src dst : CType} {k₁ : IntKind} {fk : FloatKind}
    {v : Int} {v' : Val} (hs : intKindIn P.enums src = some k₁) (hw : T.intWidth k₁ ≤ 64) (hd : dst = .float fk)
    (hc : Conv T P m .usualArith src dst (.int v) m' v') :
    m' = m ∧ ∃ f, fltFmt T fk = some f ∧ v' = intToFlt T k₁ f v := by
  subst hd
  cases hc with
  | int _ _ hd' => simp [intKindIn] at hd'
  | intToFlt _ hs' _ hd' hf hr =>
    rw [hs] at hs'; cases hs'; cases hd'; exact ⟨rfl, _, hf, hr.symm⟩
  | fltToFlt _ hs' => subst hs'; simp [intKindIn] at hs
  | wideToFlt _ hs' hw' =>
    rw [hs] at hs'; cases hs'; omega
  | _ => simp_all

end

section
variable {X : Ctx} {m : Mem} {rhs : Ast.Expr} {f : FFmt} {y : Val} {r : RExpr}

/-- The conversion node has a step once its operand is evaluated. -/
theorem IntFlt.red_cv (hc : IntFlt X m rhs f y) {e : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {t : QualType}
    {c : ValueCat} {l : SrcPos} (he : rhs = .mk (.conv .usualArith e cst fe rp) t c l) {v : Int} {fp : Footprint}
    (hv : pureVal X m e = some v) {m₁ : Mem} :
    Red X (.op (.conv .usualArith e cst fe rp) t [.val (.int v) fp]) m₁ (.val y fp) m₁ := by
  obtain ⟨e', cst', fe', rp', t', c', l', k₁, fk, v', he', hk, hw, ht, hf, hv', hy⟩ := hc
  rw [he] at he'; cases he'
  rw [hv] at hv'; cases hv'
  exact .conv (.intToFlt (.inl rfl) hk hw ht hf hy)

/-- The steps of the conversion node with its operand evaluated. -/
theorem IntFlt.red_cv_inv (hc : IntFlt X m rhs f y) {e : Ast.Expr} {cst fe : Bool} {rp : List ConvKind}
    {t : QualType} {c : ValueCat} {l : SrcPos} (he : rhs = .mk (.conv .usualArith e cst fe rp) t c l) {ke : RExpr}
    (hk : PE X m e ke) {x : RExpr} {m₁ m' : Mem}
    (hr : Red X (.op (.conv .usualArith e cst fe rp) t [ke]) m₁ x m') :
    m' = m₁ ∧ ∃ fp, Reads fp ∧ x = .val y fp := by
  obtain ⟨e', cst', fe', rp', t', c', l', k₁, fk, v', he', hik, hw, ht, hf, hv', hy⟩ := hc
  rw [he] at he'; cases he'
  cases hr
  case conv hcv =>
    obtain ⟨v₀, fp, hv₀, hfp, hke⟩ := hk.done_val (by simp [RExpr.done]) (by simp [hv'])
    cases hke
    rw [hv'] at hv₀; cases hv₀
    obtain ⟨rfl, f', hf', rfl⟩ := conv_intFlt_inv hik hw ht hcv
    rw [hf] at hf'; cases hf'
    exact ⟨rfl, _, hfp, by rw [hy]⟩
  case pendLift hk' =>
    rename_i i _ _ _
    match i, hk' with
    | 0, hk' => simp at hk'; subst hk'; exact hk.not_pend.elim
  all_goals first
    | (cases hk; done)
    | (simp [storeLhs] at *; done)
    | (simp_all; done)
    | skip

end

section
variable {X : Ctx} {m : Mem} {rhs : Ast.Expr} {f : FFmt} {y : Val} {r : RExpr}

/-- **The steps of the right operand's evaluation**, at any position: the
memory is unchanged and the work decreases. -/
theorem FR.step {m' : Mem} (hc : FOp X m rhs f y) (h : FR X m rhs y r) :
    ∀ {r₀ x r' : RExpr}, Plug r r₀ x r' → Red X r₀ m x m' → m' = m ∧ FR X m rhs y r' ∧ μ r' < μ r := by
  intro r₀ x r' hp hr
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    rcases hc with ⟨n, t, c, l, fk, rfl, ht, hf, hn⟩ | ⟨e, cst, fe, rp, t, c, l, k₁, fk, v, rfl, hk, hw, ht, hf, hv, hy⟩
    · cases hr with
      | floatConst ht' hf' hn' =>
        rw [ht] at ht'; cases ht'
        rw [hf] at hf'; cases hf'
        rw [hn] at hn'; cases hn'
        exact ⟨rfl, .val reads_nil, by simp [μ, esz]⟩
      | unfold hk => simp [kidsOf] at hk
      | vmUnfold hk => simp [vmKids] at hk
    · cases hr with
      | unfold hk' =>
        simp [kidsOf] at hk'; subst hk'
        exact ⟨rfl, .cv rfl (.src (good_of_pureVal hv)), by simp [μ, μl, esz]⟩
      | vmUnfold hk' => simp [vmKids] at hk'
  | @cv e cst fe rp t c l ke he hk =>
    have hi : IntFlt X m rhs f y := by
      rcases hc with ⟨_, _, _, _, _, he', -⟩ | hi
      · rw [he] at he'; cases he'
      · exact hi
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k', hp', rfl⟩
    · obtain ⟨rfl, fp, hfp, rfl⟩ := hi.red_cv_inv he hk hr
      exact ⟨rfl, .val hfp, by simp [μ]⟩
    · obtain ⟨rfl, hk', hlt⟩ := pe_plug_red hk hp' hr
      exact ⟨rfl, .cv he hk', by simp only [μ, μl]; omega⟩
  | val => obtain ⟨rfl, -⟩ := plug_val hp; cases hr

/-- **The right operand, not yet evaluated, has a step** at a position. -/
theorem FR.progress (hc : FOp X m rhs f y) (h : FR X m rhs y r) (hd : r.done = none) :
    ∃ r₀ x r', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m := by
  cases h with
  | src =>
    rcases hc with ⟨n, t, c, l, fk, rfl, ht, hf, hn⟩ | ⟨e, cst, fe, rp, t, c, l, k₁, fk, v, rfl, -⟩
    · exact ⟨_, _, _, .here, rfl, .floatConst ht hf hn⟩
    · exact ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @cv e cst fe rp t c l ke he hk =>
    have hi : IntFlt X m rhs f y := by
      rcases hc with ⟨_, _, _, _, _, he', -⟩ | hi
      · rw [he] at he'; cases he'
      · exact hi
    cases hdk : ke.done with
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hk hdk
      exact ⟨_, _, _, .kid (i := 0) rfl hp, he₀.not_builtin, hred⟩
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, v, he', -, -, -, -, hv, -⟩ := id hi
      rw [he] at he'; cases he'
      obtain ⟨v₀, fp, hv₀, -, rfl⟩ := hk.done_val (by simp [hdk]) (by simp [hv])
      exact ⟨_, _, _, .here, rfl, hi.red_cv he hv₀⟩
  | val => simp [RExpr.done] at hd

end

section
variable {L : Linked} {a : Act} {m : Mem} {rhs : Ast.Expr} {f : FFmt} {y : Val} {r : RExpr}

/-- The conversion node is inert. -/
theorem IntFlt.inert_cv (hc : IntFlt ⟨L, a⟩ m rhs f y) {e : Ast.Expr} {cst fe : Bool} {rp : List ConvKind}
    {t : QualType} {c : ValueCat} {l : SrcPos} (he : rhs = .mk (.conv .usualArith e cst fe rp) t c l) {ke : RExpr}
    (hk : PE ⟨L, a⟩ m e ke) : Inert L a m (.op (.conv .usualArith e cst fe rp) t [ke]) := by
  have hv : (pureVal ⟨L, a⟩ m e).isSome := by
    obtain ⟨_, _, _, _, _, _, _, _, _, v, he', -, -, -, -, hv, -⟩ := hc
    rw [he] at he'; cases he'; simp [hv]
  have hx : ∀ m₁, RedInSlice L.target (L.enums a.unit) (.op (.conv .usualArith e cst fe rp) t [ke]) →
      ∃ r' m', Red ⟨L, a⟩ (.op (.conv .usualArith e cst fe rp) t [ke]) m₁ r' m' := by
    intro m₁ hs
    obtain ⟨v₀, fp, hv₀, -, rfl⟩ := hk.done_val (hs.1 _ (by simp)) hv
    exact ⟨_, _, hc.red_cv he hv₀⟩
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by cases ke <;> simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed _ hs hn => exact hn (hx _ hs)
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; cases ke <;> simp [readTarget] at hrt
      | volObj hacc => cases ke <;> simp [accessed] at hacc
      | nullptrAccess hn => cases ke <;> simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => cases ke <;> simp [bfAccessed] at hba
      | volAgg hacc => cases ke <;> simp [accessed] at hacc
      | volVa hva => cases ke <;> simp [vaAccessed] at hva
      | _ => simp_all
    slice := hx _ }

theorem FR.inert (hc : FOp ⟨L, a⟩ m rhs f y) (h : FR ⟨L, a⟩ m rhs y r) :
    ∀ r₀ x r', Plug r r₀ x r' → Inert L a m r₀ := by
  intro r₀ x r' hp
  cases h with
  | src =>
    obtain ⟨rfl, -⟩ := plug_src hp
    exact inert_src (by
      rcases hc with ⟨_, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩ <;> intros <;> simp)
  | @cv e cst fe rp t c l ke he hk =>
    have hi : IntFlt ⟨L, a⟩ m rhs f y := by
      rcases hc with ⟨_, _, _, _, _, he', -⟩ | hi
      · rw [he] at he'; cases he'
      · exact hi
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact hi.inert_cv he hk
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hk; exact he₀.inert
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem FR.inertRet (hc : FOp ⟨L, a⟩ m rhs f y) (h : FR ⟨L, a⟩ m rhs y r) :
    ∀ r₀ x r', PlugRet r r₀ x r' → Inert L a m r₀ := by
  intro r₀ x r' hp
  cases h with
  | src =>
    obtain ⟨rfl, -⟩ := plugRet_src hp
    exact inert_src (by
      rcases hc with ⟨_, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩ <;> intros <;> simp)
  | @cv e cst fe rp t c l ke he hk =>
    have hi : IntFlt ⟨L, a⟩ m rhs f y := by
      rcases hc with ⟨_, _, _, _, _, he', -⟩ | hi
      · rw [he] at he'; cases he'
      · exact hi
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact hi.inert_cv he hk
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hk; exact he₀.inert
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

theorem FR.not_exprConflict (h : FR ⟨L, a⟩ m rhs y r) : ¬ ExprConflict r :=
  not_exprConflict_of_reads h.reads

end

/-! ### Floating results -/

section
open IEEEFloat IEEEFloat.C

theorem quietRel_exists {f : Format} (hf : f.WF) (x : Bits f) : ∃ r, QuietRel r x := by
  cases hx : x.isNaN
  · exact ⟨x, fun _ => rfl, by simp [hx]⟩
  · exact ⟨Bits.quiet x, by simp [hx], fun _ => Bits.isQNaN_quiet hf hx⟩

theorem binPermitted_exists {f : Format} (hf : f.WF) (op : BinOp) (a b : Bits f) : ∃ r, op.Permitted a b r := by
  unfold BinOp.Permitted BinOp.PermittedBy
  split
  · exact ⟨a, trivial⟩
  · split
    · exact ⟨a, .inl rfl⟩
    · exact quietRel_exists hf _

/-- **Floating arithmetic has a result** for every operator `fltBinOp`
recognizes (`ho`; not `%` or a shift) and operands of its format. -/
theorem fltArith_exists {f : FFmt} {o : ArithOp} {op : BinOp} (ho : fltBinOp o = some op) {a b : Val}
    (ha : FltOf f a) (hb : FltOf f b) : ∃ r, FltArith f o a b r := by
  cases f <;> cases a <;> cases b <;> simp [FltOf] at ha hb
  · rename_i a b
    obtain ⟨r, hr⟩ := binPermitted_exists (f := Format.binary32) (by decide) op a b
    exact ⟨.f32 r, .f32 ho hr⟩
  · rename_i a b
    obtain ⟨r, hr⟩ := binPermitted_exists (f := Format.binary64) Format.binary64_wf op a b
    exact ⟨.f64 r, .f64 ho hr⟩

/-- A conversion between a format and itself is the identity. -/
theorem fltConv_same {f : FFmt} {a r : Val} (h : FltConv f f a r) : r = a := by
  cases h with
  | f32f32 h => simp [ConvertPermitted, ConvertPermittedBy] at h; rw [h]
  | f64f64 h => simp [ConvertPermitted, ConvertPermittedBy] at h; rw [h]

theorem fltConv_refl {f : FFmt} {a : Val} (ha : FltOf f a) : FltConv f f a a := by
  cases f <;> cases a <;> simp [FltOf] at ha
  · exact .f32f32 (by simp [ConvertPermitted, ConvertPermittedBy]; rfl)
  · exact .f64f64 (by simp [ConvertPermitted, ConvertPermittedBy]; rfl)

end

theorem getElem_pair_pendFR {X : Ctx} {m : Mem} {a rhs : Ast.Expr} {y : Val} {ka kc r : RExpr} {i : Nat}
    {st : PendStore} (ha : PE X m a ka) (hc : FR X m rhs y kc) (h : [ka, kc][i]? = some (.pend st r)) : False := by
  match i, h with
  | 0, h => simp at h; subst h; exact ha.not_pend
  | 1, h => simp at h; subst h; exact hc.not_pend _ _ rfl

theorem getElem_triple_pendFR {X : Ctx} {m : Mem} {rhs : Ast.Expr} {y : Val} {p : Ptr} {f : Footprint}
    {kr r : RExpr} {v : Val} {i : Nat} {st : PendStore} (hr : FR X m rhs y kr)
    (h : [.loc p f, kr, .val v []][i]? = some (.pend st r)) : False := by
  match i, h with
  | 0, h => simp at h
  | 1, h => simp at h; subst h; exact hr.not_pend _ _ rfl
  | 2, h => simp at h

/-! ### The compound assignment -/

/-- **`z'` is a result of `l op= r`** in the floating format `f`, for the
read `x` and the right operand's value `y`: `x` converted to the
computation type (`FltConv`), combined with `y` (`FltArith`), and the
result converted back (`FltConv`), each any result the conversion or
operation permits (`Red.fcompound`, for `l`'s type the computation type). -/
def FCpdRes (f : FFmt) (o : ArithOp) (x y z' : Val) : Prop :=
  ∃ a z, FltConv f f x a ∧ FltArith f o a y z ∧ FltConv f f z z'

theorem fltConv_fltOf {f : FFmt} {x z : Val} (h : FltConv f f x z) : FltOf f z := by
  cases h <;> trivial

/-- The results are those of the arithmetic: a conversion between a
format and itself is the identity (`fltConv_same`). -/
theorem fCpdRes_iff {f : FFmt} {o : ArithOp} {x y z' : Val} (hx : FltOf f x) :
    FCpdRes f o x y z' ↔ FltArith f o x y z' := by
  constructor
  · rintro ⟨a, z, h₁, h₂, h₃⟩
    rw [fltConv_same h₁] at h₂; rw [fltConv_same h₃]; exact h₂
  · intro h
    have hz : FltOf f z' := by cases h <;> trivial
    exact ⟨x, z', fltConv_refl hx, h, fltConv_refl hz⟩

theorem FCpdRes.fltOf {f : FFmt} {o : ArithOp} {x y z' : Val} (h : FCpdRes f o x y z') : FltOf f z' := by
  obtain ⟨_, _, -, -, h⟩ := h; exact fltConv_fltOf h

theorem encode_fltOf {f : FFmt} {x : Val} (hx : FltOf f x) : Mem.encode (.flt f) x = some (fltBytes f x) := by
  cases f <;> cases x <;> simp_all [FltOf] <;> rfl

theorem fltBytes_length_of {f : FFmt} {x : Val} (hx : FltOf f x) : (fltBytes f x).length = (Chunk.flt f).size := by
  cases f <;> cases x <;> simp_all [FltOf, fltBytes, bytesOfInt, Chunk.size, FFmt.bytes]

/-- A conversion between a floating type and itself is `FltConv`'s. -/
theorem conv_flt_inv {T : Target} {P : Program} {m m' : Mem} {k : ConvKind} {fk : FloatKind} {f : FFmt}
    (hf : fltFmt T fk = some f) (hk : k = .usualArith ∨ k = .assign) {v v' : Val}
    (hc : Conv T P m k (.float fk) (.float fk) v m' v') : m' = m ∧ FltConv f f v v' := by
  cases hc with
  | fltToFlt _ hs hf₁ hd hf₂ hcv =>
    cases hs; cases hd
    rw [hf] at hf₁ hf₂; cases hf₁; cases hf₂
    exact ⟨rfl, hcv⟩
  | int _ hs => simp [intKindIn] at hs
  | toBool => rcases hk with h | h <;> cases h
  | _ => first | (simp_all [intKindIn]; done) | (rcases hk with h | h <;> cases h; done) | simp_all

theorem conv_flt {T : Target} {P : Program} {m : Mem} {k : ConvKind} {fk : FloatKind} {f : FFmt}
    (hf : fltFmt T fk = some f) (hk : k = .usualArith ∨ k = .assign) {v v' : Val} (h : FltConv f f v v') :
    Conv T P m k (.float fk) (.float fk) v m v' :=
  .fltToFlt (by rcases hk with rfl | rfl <;> simp) rfl hf rfl hf h

/-- **A floating compound assignment `lhs op= rhs` through an lvalue**
(module documentation): `lhs` is located at offset `off` of block `b`, a
non-volatile slot of floating type `fk` of format `f` holding `x`, with
`ct` of that same type (`double op= double`), arithmetic kind `k` in `f`,
the conversions the frontend makes (`usualArith` to `ct`, `assign` back),
and the right operand one `FOp` covers, of value `y`. -/
structure CpdLF (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (o : ArithOp) (k : ArithKind) (ct : QualType)
    (tc fc : ConvKind) (b off : Nat) (f : FFmt) (al : Nat) (x y : Val) : Prop where
  loc : locVal X m lhs = some (.blk b off .whole)
  vol : volFree X lhs = true
  ty : ∃ fk, lhs.ty.ty = .float fk ∧ ct.ty = .float fk ∧ fltFmt X.L.target fk = some f
  nvol : lhs.ty.quals.volatile = false
  acc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (.flt f, al)
  slot : SlotAt m b off (Chunk.flt f).size al
  fmt : FltOf f x
  cell : cellValAt m b off f.bytes false al = some (fltBits x)
  kind : arithFltOf X.L.target k = some f
  bop : (fltBinOp o).isSome = true
  conv : tc = .usualArith ∧ fc = .assign
  op : FOp X m rhs f y

/-- The write of the compound assignment. -/
def cpdLFTouch (m : Mem) (lhs : Ast.Expr) (b off : Nat) (f : FFmt) : Touch :=
  ⟨true, b, off, (Chunk.flt f).size, false, false, MemberRepr m b off lhs, touchKindAt m b off (.flt f) lhs⟩

/-- Its pending store (`Red.defer`, a read-modify-write). -/
def cpdLFPend (b off : Nat) (f : FFmt) (z : Val) : PendStore := ⟨b, off, fltBytes f z, true⟩

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType}
  {tc fc : ConvKind} {b off : Nat} {f : FFmt} {al : Nat} {x y : Val}

theorem CpdLF.lhs_done (h : CpdLF X m lhs rhs o k ct tc fc b off f al x y) {kl : RExpr} (hk : PE X m lhs kl)
    (hd : kl.done.isSome) : ∃ fp, Reads fp ∧ kl = .loc (.blk b off .whole) fp := by
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc hd (by simp [h.loc])
  rw [h.loc] at hq; cases hq; exact ⟨fp, hf, rfl⟩

theorem CpdLF.loc_eq (h : CpdLF X m lhs rhs o k ct tc fc b off f al x y) {kl : RExpr} (hl : PE X m lhs kl)
    {p : Ptr} {fp : Footprint} (he : kl = .loc p fp) : p = .blk b off .whole := by
  subst he
  obtain ⟨f₁, -, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
  cases hkl; rfl

/-- **The step of the node with its operands evaluated that makes a
value**: the read, the arithmetic and the store of a permitted result. -/
theorem CpdLF.red_val (h : CpdLF X m lhs rhs o k ct tc fc b off f al x y) {fe : Bool} {ty : QualType}
    {kl kr : RExpr} (hl : PE X m lhs kl) (hr : FR X m rhs y kr) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl, kr]) m (.val v' fp') m') :
    FCpdRes f o x y v' ∧ m' = VerifiedCC.Logic.setMem m b off (fltBytes f v') ∧
      fp'.getLast? = some (cpdLFTouch m lhs b off f) := by
  obtain ⟨fk, hlt, hct, hf⟩ := h.ty
  obtain ⟨rfl, rfl⟩ := h.conv
  cases hred
  case fcompound =>
    have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some _›
    have hload := ‹m.LoadV _ _ _ _ _ _ _›
    have hst := ‹Mem.Store _ _ _ _ _ _ _ _›
    have hk' := ‹arithFltOf X.L.target k = _›
    have har := ‹FltArith _ _ _ _ _›
    have hc₁ := ‹Conv _ _ _ .usualArith _ _ _ _ _›
    have hc₂ := ‹Conv _ _ _ (fltBack .assign _) _ _ _ _ _›
    rw [h.acc] at hacc; cases hacc
    obtain ⟨f₁, hf₁, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
    cases hkl
    obtain ⟨hkr, hf₂⟩ := hr.done rfl
    cases hkr
    obtain ⟨rfl, rfl, rfl, hxe⟩ := loadV_fltCell_inv h.fmt h.cell hload
    rw [hxe, hlt, hct] at hc₁
    rw [hlt, hct] at hc₂
    simp only [fltBack] at hc₂
    obtain ⟨rfl, hcv₁⟩ := conv_flt_inv hf (.inl rfl) hc₁
    obtain ⟨rfl, hcv₂⟩ := conv_flt_inv hf (.inr rfl) hc₂
    rw [h.kind] at hk'; cases hk'
    have hres : FCpdRes f o x y _ := ⟨_, _, hcv₁, har, hcv₂⟩
    obtain ⟨-, -, rfl⟩ := store_slot_inv h.slot (encode_fltOf hres.fltOf) hst
    exact ⟨hres, rfl, by simp [cpdLFTouch]⟩
  case compound =>
    have hk' := ‹arithIntOf k = _›
    have := h.kind
    cases k <;> simp_all [arithIntOf, arithFltOf]
  all_goals first
    | (simp_all [Ast.Expr.ty]; done)
    | (cases hl; done)
    | skip

end

theorem FOp.fltOf {X : Ctx} {m : Mem} {rhs : Ast.Expr} {f : FFmt} {y : Val} (h : FOp X m rhs f y) : FltOf f y := by
  rcases h with ⟨n, -, -, -, -, -, -, -, hn⟩ | ⟨-, -, -, -, -, -, -, k₁, -, v, -, -, -, -, -, -, rfl⟩
  · cases f <;> cases n <;> simp [fltConst] at hn <;> subst hn <;> trivial
  · cases f <;> trivial

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType}
  {tc fc : ConvKind} {b off : Nat} {f : FFmt} {al : Nat} {x y : Val}

/-- The node with its operands evaluated has a step making a value, in any
memory where the slot is one holding `x`. -/
theorem CpdLF.red_exists (h : CpdLF X m lhs rhs o k ct tc fc b off f al x y) {fe : Bool} {ty : QualType}
    {kl kr : RExpr} (hl : PE X m lhs kl) (hr : FR X m rhs y kr) (hdl : kl.done.isSome) (hdr : kr.done.isSome)
    {m₁ : Mem} (hs : SlotAt m₁ b off (Chunk.flt f).size al)
    (hc : cellValAt m₁ b off f.bytes false al = some (fltBits x)) :
    ∃ v fp m', Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl, kr]) m₁ (.val v fp) m' := by
  obtain ⟨fk, hlt, hct, hf⟩ := h.ty
  obtain ⟨rfl, rfl⟩ := h.conv
  obtain ⟨f₁, hf₁, rfl⟩ := h.lhs_done hl hdl
  obtain ⟨f₂, hd₂⟩ := Option.isSome_iff_exists.mp hdr
  obtain ⟨rfl, hf₂⟩ := hr.done hd₂
  obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp h.bop
  obtain ⟨z, hz⟩ := fltArith_exists hop h.fmt h.op.fltOf
  have hzf : FltOf f z := by cases hz <;> trivial
  have hrd : Reads [(⟨false, b, off, (Chunk.flt f).size, false, false, MemberRepr m₁ b off lhs,
      touchKindAt m₁ b off (.flt f) lhs⟩ : Touch)] := by
    intro t ht; simp at ht; subst ht; rfl
  have hrf : Reads (f₂.filter (·.byCall = false)) := fun t ht => hf₂ t (List.mem_filter.mp ht).1
  have hc₁ : Conv X.L.target (X.L.prog X.act.unit) m₁ .usualArith lhs.ty.ty ct.ty x m₁ x := by
    rw [hlt, hct]; exact conv_flt hf (.inl rfl) (fltConv_refl h.fmt)
  have hc₂ : Conv X.L.target (X.L.prog X.act.unit) m₁ (fltBack .assign lhs.ty.ty) ct.ty lhs.ty.ty z m₁ z := by
    rw [hlt, hct]; exact conv_flt hf (.inr rfl) (fltConv_refl hzf)
  exact ⟨_, _, _, .fcompound h.nvol h.acc ⟨noConflict_reads (by simp [hf₁, hf₂]), conflict_reads hrd hrf⟩
    (loadV_fltCell h.fmt hc) hc₁ h.kind hz hc₂ (store_slot hs (encode_fltOf hzf))
    (not_writeClash_reads (reads_append hf₁ hf₂) _)⟩

end

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType}
  {tc fc : ConvKind} {b off : Nat} {f : FFmt} {al : Nat} {x y : Val}

/-- The node with its read held has a step, in any memory where the slot
is one, when the bytes held are those of `x`. -/
theorem CpdLF.red_exists_held (h : CpdLF X m lhs rhs o k ct tc fc b off f al x y) {fe : Bool} {ty : QualType}
    {f₁ : Footprint} {kr : RExpr} (hl : PE X m lhs (.loc (.blk b off .whole) f₁)) (hr : FR X m rhs y kr)
    (hdr : kr.done.isSome) {bs : List AByte} (hbl : bs.length = f.bytes)
    (hbs : (intsOf bs).map (intOfBytes false) = some (fltBits x)) {m₁ : Mem}
    (hs : SlotAt m₁ b off (Chunk.flt f).size al) :
    ∃ r' m', Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b off .whole) f₁, kr, .val (.agg bs) []]) m₁ r' m' := by
  obtain ⟨f₂, hd₂⟩ := Option.isSome_iff_exists.mp hdr
  obtain ⟨rfl, -⟩ := hr.done hd₂
  obtain ⟨blk, hb, hok, hw⟩ := hs
  have hok' : ReadOK blk off f.bytes al := by simpa [Chunk.size] using hok
  have hc' := cellValAt_update_setBytes (s := false) (m := m₁) (b := b) hok' hbl
  rw [hbs] at hc'
  obtain ⟨v, fp, m', hred⟩ := h.red_exists (fe := fe) (ty := ty) hl hr (by simp [RExpr.done]) hdr
    (slotAt_update_setBytes hok hw off bs) hc'
  exact ⟨_, m', Red.compoundHeld (l := lhs) rfl h.acc
    (by simpa [Mem.norm, Chunk.size] using resolve_at (ps := .whole) hb hok) hb hred⟩

/-- The step of the node with its read held that makes a value. -/
theorem CpdLF.red_val_held (h : CpdLF X m lhs rhs o k ct tc fc b off f al x y) {fe : Bool} {ty : QualType}
    {f₁ : Footprint} {kr : RExpr} (hl : PE X m lhs (.loc (.blk b off .whole) f₁)) (hr : FR X m rhs y kr)
    {blk : Block} (hb : m.blocks b = some blk) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b off .whole) f₁, kr, .val (.agg (Mem.getBytes blk off (Chunk.flt f).size)) []]) m (.val v' fp') m') :
    FCpdRes f o x y v' ∧ m' = VerifiedCC.Logic.setMem m b off (fltBytes f v') ∧
      fp'.getLast? = some (cpdLFTouch m lhs b off f) := by
  obtain ⟨blk₀, hb₀, hok, -⟩ := h.slot
  rw [hb] at hb₀; cases hb₀
  cases hred with
  | compoundHeld hl' ha' hres hb' hin =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    rw [h.acc] at ha'
    simp only [Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    rw [hb] at hb'; cases hb'
    rw [update_setBytes_getBytes_at hb _ _ hok.2.2.2.1] at hin
    exact h.red_val hl hr hin

/-- The defer of a store whose step makes it. -/
theorem CpdLF.defer_eq (h : CpdLF X m lhs rhs o k ct tc fc b off f al x y) {z : Val} (hz : FltOf f z)
    {blk₁ blk₂ : Block} (hb₁ : m.blocks (cpdLFTouch m lhs b off f).blk = some blk₁)
    (hb₂ : (VerifiedCC.Logic.setMem m b off (fltBytes f z)).blocks (cpdLFTouch m lhs b off f).blk = some blk₂) :
    (⟨(cpdLFTouch m lhs b off f).blk, (cpdLFTouch m lhs b off f).off,
        Mem.getBytes blk₂ (cpdLFTouch m lhs b off f).off (cpdLFTouch m lhs b off f).size,
        true⟩ : PendStore) = cpdLFPend b off f z ∧
      (VerifiedCC.Logic.setMem m b off (fltBytes f z)).update (cpdLFTouch m lhs b off f).blk
        (Mem.setBytes blk₂ (cpdLFTouch m lhs b off f).off
          (Mem.getBytes blk₁ (cpdLFTouch m lhs b off f).off (cpdLFTouch m lhs b off f).size)) = m := by
  obtain ⟨blk, hb, -⟩ := h.slot
  simp only [cpdLFTouch] at hb₁ hb₂ ⊢
  rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
  rw [setMem_blocks_self hb] at hb₂
  have hbe := Option.some.inj hb₂; subst hbe
  have hlen := fltBytes_length_of hz
  refine ⟨?_, ?_⟩
  · have := getBytes_setBytes_at blk off (fltBytes f z)
    rw [hlen] at this
    simp [cpdLFPend, this]
  · exact setMem_revert hb hlen

/-- **The steps of the node**: the store of a permitted result, made or
deferred, or the read made early and held. -/
theorem CpdLF.red_node (h : CpdLF X m lhs rhs o k ct tc fc b off f al x y) {fe : Bool} {ty : QualType}
    {kl kr : RExpr} (hl : PE X m lhs kl) (hr : FR X m rhs y kr) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl, kr]) m r' m') :
    (∃ z fp, FCpdRes f o x y z ∧ r' = .val z fp ∧ m' = VerifiedCC.Logic.setMem m b off (fltBytes f z)) ∨
      (∃ z fp, FCpdRes f o x y z ∧ r' = .pend (cpdLFPend b off f z) (.val z fp) ∧ m' = m) ∨
      (∃ f₁ blk, kl = .loc (.blk b off .whole) f₁ ∧ m.blocks b = some blk ∧
        r' = .op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b off .whole) f₁, kr,
          .val (.agg (Mem.getBytes blk off (Chunk.flt f).size)) []] ∧ m' = m) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨hz, rfl, -⟩ := h.red_val hl hr hred
    exact .inl ⟨_, fp', hz, rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f' ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨hz, rfl, hl'⟩ := h.red_val hl hr hin
      rw [hl'] at hlast
      cases hlast
      obtain ⟨he, hm⟩ := h.defer_eq hz.fltOf hb₁ hb₂
      exact .inr (.inl ⟨_, fp₀, hz, by simp only [rmwNode]; rw [he], hm⟩)
    | pendLift _ hk => exact absurd hk (fun hk => getElem_pair_pendFR hl hr hk)
  | .op _ _ _, hred =>
    cases hred
    case compoundRead =>
      have hl₀ := ‹compoundLhs _ = some _›
      have hacc := ‹accessOf _ _ _ = some _›
      have hload := ‹m.LoadV _ _ _ _ _ _ _›
      have hblk := ‹m.blocks _ = some _›
      have hheld := ‹heldBytes _ _ = some _›
      simp only [compoundLhs, Option.some.injEq] at hl₀
      subst hl₀
      obtain ⟨f₁, -, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
      cases hkl
      rw [h.acc] at hacc
      simp only [Option.some.injEq, Prod.mk.injEq] at hacc
      obtain ⟨rfl, rfl⟩ := hacc
      obtain ⟨rfl, rfl, -, -⟩ := loadV_fltCell_inv h.fmt h.cell hload
      simp only [heldBytes, Option.some.injEq] at hheld
      subst hheld
      exact .inr (.inr ⟨_, _, rfl, hblk, rfl, rfl⟩)
    all_goals first
      | (cases hl; done)
      | (simp [vmStride] at *; done)
      | skip
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- **The steps of the node with its read held**: the store of a permitted
result, made or deferred. -/
theorem CpdLF.red_held (h : CpdLF X m lhs rhs o k ct tc fc b off f al x y) {fe : Bool} {ty : QualType}
    {f₁ : Footprint} {kr : RExpr} (hl : PE X m lhs (.loc (.blk b off .whole) f₁)) (hr : FR X m rhs y kr)
    {blk : Block} (hb : m.blocks b = some blk) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b off .whole) f₁, kr, .val (.agg (Mem.getBytes blk off (Chunk.flt f).size)) []]) m r' m') :
    (∃ z fp, FCpdRes f o x y z ∧ r' = .val z fp ∧ m' = VerifiedCC.Logic.setMem m b off (fltBytes f z)) ∨
      (∃ z fp, FCpdRes f o x y z ∧ r' = .pend (cpdLFPend b off f z) (.val z fp) ∧ m' = m) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨hz, rfl, -⟩ := h.red_val_held hl hr hb hred
    exact .inl ⟨_, fp', hz, rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f' ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨hz, rfl, hl'⟩ := h.red_val_held hl hr hb hin
      rw [hl'] at hlast
      cases hlast
      obtain ⟨he, hm⟩ := h.defer_eq hz.fltOf hb₁ hb₂
      exact .inr ⟨_, fp₀, hz, by simp only [rmwNode]; rw [he], hm⟩
    | pendLift _ hk => exact (getElem_triple_pendFR hr hk).elim
  | .op _ _ _, hred =>
    cases hred
    case compoundDrop => exact (hr.not_callReadyIn ‹_›).elim
    all_goals first
      | (simp [compoundLhs, vmStride] at *; done)
      | skip
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)

end

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType}
  {tc fc : ConvKind} {b off : Nat} {f : FFmt} {al : Nat} {x y : Val}

/-- **The node is not undefined.** -/
theorem CpdLF.not_redUB (h : CpdLF X m lhs rhs o k ct tc fc b off f al x y) {fe : Bool} {ty : QualType}
    {kl kr : RExpr} (hl : PE X m lhs kl) (hr : FR X m rhs y kr) :
    ¬ RedUB X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl, kr]) m := by
  have hcell := h.cell
  obtain ⟨fk, hlt, hct, hf⟩ := h.ty
  intro hu
  cases hu with
  | placed hrm hs hn =>
    obtain ⟨v, fp, m', hred⟩ := h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp))
      (slotAt_revealMore hrm h.slot) (cellValAt_revealMore hrm hcell)
    exact hn ⟨_, _, hred⟩
  | picked hrm hrc hpk =>
    obtain ⟨t', p, c', al', hrt, ha', -, hsz, hres⟩ := hrc
    cases kl <;> cases kr <;> simp only [readTarget, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hrt
    obtain ⟨rfl, rfl⟩ := hrt
    obtain rfl := h.loc_eq hl rfl
    rw [h.acc] at ha'
    simp only [Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    have hc := cellValAt_revealMore hrm hcell
    obtain ⟨blk, ints, hblk, hok, -, -⟩ := cellValAt_some hc
    cases hpk with
    | mk hb₀ _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      rw [hblk] at hb₀; cases hb₀
      obtain ⟨x', hx'⟩ := cellValAt_byte hc hblk (i := i) (by simp only [Chunk.size] at hsz; omega)
      rw [hx'] at hu; cases hu
  | volObj hacc htv' hen hva hres hb₁ hvt hs =>
    cases kl <;> cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain rfl := h.loc_eq hl rfl
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    exact not_volTouch (by simpa using namedObj_volFree h.vol) (h.slot.nonvol hb₁) hvt
  | fcompoundBack hfs htv hacc hload hc₁ hk har hno =>
    obtain ⟨rfl, rfl⟩ := h.conv
    rw [h.acc] at hacc
    simp only [Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    rw [h.kind] at hk; cases hk
    rename_i z
    have hz : FltOf f z := by cases har <;> trivial
    rw [hlt, hct] at hno
    exact hno ⟨_, _, conv_flt hf (.inr rfl) (fltConv_refl hz)⟩
  | nullptrAccess hn => cases kl <;> cases kr <;> simp [NullptrRedex] at hn
  | bfFcompoundBack => cases hl
  | bitField _ hbf => cases hbf <;> cases hl
  | volBitField hba => exact bfAccessed_compound_PE hl hba
  | earlyRead hl' hvol hacc hsl hdn hok hrm hno =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    obtain rfl := h.loc_eq hl rfl
    rw [h.acc] at hacc
    simp only [Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    exact hno ⟨_, _, _, _, load_fltCell h.fmt (cellValAt_revealMore hrm hcell)⟩
  | earlyVolObj hl' hvol hacc hsl hdn hok hload hblk hheld hvt =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    obtain rfl := h.loc_eq hl rfl
    have hacc' := h.acc
    simp only [volAccessOf, hlt] at hacc
    rw [hacc'] at hacc
    simp only [Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    obtain ⟨rfl, rfl, -, -⟩ := load_fltCell_inv h.fmt hcell hload
    exact not_volTouch (by simpa using namedObj_volFree h.vol) (h.slot.nonvol hblk) hvt
  | volAgg hacc _ _ htc =>
    cases kl <;> cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [hlt] at htc
  | volVa hva => cases kl <;> cases kr <;> simp [vaAccessed] at hva

/-- **The node with its read held is not undefined.** -/
theorem CpdLF.not_redUB_held (h : CpdLF X m lhs rhs o k ct tc fc b off f al x y) {fe : Bool} {ty : QualType}
    {f₁ : Footprint} {kr : RExpr} (hl : PE X m lhs (.loc (.blk b off .whole) f₁)) (hr : FR X m rhs y kr)
    {blk : Block} (hb : m.blocks b = some blk) :
    ¬ RedUB X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b off .whole) f₁, kr, .val (.agg (Mem.getBytes blk off (Chunk.flt f).size)) []]) m := by
  have hcell := h.cell
  obtain ⟨blk₀, ints, hb₀, hok, hi, hx⟩ := cellValAt_some hcell
  rw [hb] at hb₀; cases hb₀
  intro hu
  cases hu with
  | placed hrm hs hn =>
    exact hn (h.red_exists_held hl hr (hs.1 _ (by simp)) (by simp [Mem.getBytes, Chunk.size])
      (by simp [Chunk.size, hi, hx]) (slotAt_revealMore hrm h.slot))
  | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
  | volObj hacc => simp [accessed] at hacc
  | nullptrAccess hn => simp [NullptrRedex] at hn
  | bitField _ hbf => cases hbf
  | volBitField hba => simp [bfAccessed] at hba
  | volAgg hacc => simp [accessed] at hacc
  | volVa hva => simp [vaAccessed] at hva
  | held hl' ha' hres hb' hu' =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    rw [h.acc] at ha'
    simp only [Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    rw [hb] at hb'; cases hb'
    simp only [Chunk.size] at hu'
    rw [update_setBytes_getBytes_at hb _ _ hok.2.2.2.1] at hu'
    exact h.not_redUB hl hr hu'

end

/-! ### The steps of the evaluation -/

/-- The forms of a floating compound assignment's evaluation, of node `nd`
(`.compoundAssign`): the source; the node over its operands' forms; the
node with the read of `lhs` made early and held (`Red.compoundRead`); the
pending store of a permitted result `z`; the value `z`, stored. -/
inductive CSLF (X : Ctx) (m : Mem) (nd : ExprNode) (lhs rhs : Ast.Expr) (ty : QualType) (cat : ValueCat)
    (loc : SrcPos) (b off : Nat) (f : FFmt) (o : ArithOp) (x y : Val) : RExpr → Mem → Prop
  | src : CSLF X m nd lhs rhs ty cat loc b off f o x y (.src (.mk nd ty cat loc)) m
  | node {kl kr} : PE X m lhs kl → FR X m rhs y kr → CSLF X m nd lhs rhs ty cat loc b off f o x y (.op nd ty [kl, kr]) m
  | held {f₁ kr blk} : PE X m lhs (.loc (.blk b off .whole) f₁) → FR X m rhs y kr → m.blocks b = some blk →
      CSLF X m nd lhs rhs ty cat loc b off f o x y
        (.op nd ty [.loc (.blk b off .whole) f₁, kr, .val (.agg (Mem.getBytes blk off (Chunk.flt f).size)) []]) m
  | pend {z fp} : FCpdRes f o x y z →
      CSLF X m nd lhs rhs ty cat loc b off f o x y (.pend (cpdLFPend b off f z) (.val z fp)) m
  | done {z fp} : FCpdRes f o x y z →
      CSLF X m nd lhs rhs ty cat loc b off f o x y (.val z fp) (VerifiedCC.Logic.setMem m b off (fltBytes f z))

/-- The work left. -/
def cpdLFW (lhs rhs : Ast.Expr) : RExpr → Nat
  | .src _ => esz lhs + esz rhs + 4
  | .op _ _ [kl, kr] => μ kl + μ kr + 3
  | .op _ _ [_, kr, _] => μ kr + 2
  | .pend _ _ => 1
  | _ => 0

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType}
  {tc fc : ConvKind} {b off : Nat} {f : FFmt} {al : Nat} {x y : Val}

theorem CpdLF.inert_node (h : CpdLF ⟨L, a⟩ m lhs rhs o k ct tc fc b off f al x y) {fe : Bool} {ty : QualType}
    {kl kr : RExpr} (hl : PE ⟨L, a⟩ m lhs kl) (hr : FR ⟨L, a⟩ m rhs y kr) :
    Inert L a m (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl, kr]) := by
  have htv := h.nvol
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by cases kl <;> cases kr <;> simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h <;> simp_all
    notVolRMWRedex := by cases kl <;> cases kr <;> simp [VolRMWRedex, htv]
    notUB := h.not_redUB hl hr
    slice := fun hs => by
      obtain ⟨_, _, _, hred⟩ := h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) h.slot h.cell
      exact ⟨_, _, hred⟩ }

theorem CpdLF.inert_held (h : CpdLF ⟨L, a⟩ m lhs rhs o k ct tc fc b off f al x y) {fe : Bool} {ty : QualType}
    {f₁ : Footprint} {kr : RExpr} (hl : PE ⟨L, a⟩ m lhs (.loc (.blk b off .whole) f₁)) (hr : FR ⟨L, a⟩ m rhs y kr)
    {blk : Block} (hb : m.blocks b = some blk) :
    Inert L a m (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b off .whole) f₁, kr, .val (.agg (Mem.getBytes blk off (Chunk.flt f).size)) []]) := by
  obtain ⟨blk₀, ints, hb₀, hok, hi, hx⟩ := cellValAt_some h.cell
  rw [hb] at hb₀; cases hb₀
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h.not_redUB_held hl hr hb
    slice := fun hs => h.red_exists_held hl hr (hs.1 _ (by simp)) (by simp [Mem.getBytes, Chunk.size])
      (by simp [Chunk.size, hi, hx]) h.slot }

theorem CpdLF.inert_pend (h : CpdLF ⟨L, a⟩ m lhs rhs o k ct tc fc b off f al x y) {z : Val} {e : RExpr} :
    Inert L a m (.pend (cpdLFPend b off f z) e) := by
  have hfire : ∀ m₁, SlotAt m₁ b off (Chunk.flt f).size al →
      ∃ r' m', Red ⟨L, a⟩ (.pend (cpdLFPend b off f z) e) m₁ r' m' := by
    intro m₁ hs
    obtain ⟨blk, hb, hok, -⟩ := hs
    exact ⟨_, _, .pendFire (by simpa [cpdLFPend] using hb) hok.2.1⟩
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ h; cases h
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intros; simp_all
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm _ hn => exact hn (hfire _ (slotAt_revealMore hrm h.slot))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ h.slot }

theorem CpdLF.red_pend (h : CpdLF ⟨L, a⟩ m lhs rhs o k ct tc fc b off f al x y) {z : Val} {e r' : RExpr}
    {m' : Mem} (hred : Red ⟨L, a⟩ (.pend (cpdLFPend b off f z) e) m r' m') :
    r' = e ∧ m' = VerifiedCC.Logic.setMem m b off (fltBytes f z) := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -⟩ := h.slot
    simp only [cpdLFPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [VerifiedCC.Logic.setMem, hb', cpdLFPend]⟩

theorem not_exprConflict_pairFR {nd : ExprNode} {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hr : FR ⟨L, a⟩ m rhs y kr) : ¬ ExprConflict (.op nd ty [kl, kr]) :=
  not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hl.reads hr.reads)

theorem not_exprConflict_heldFR {nd : ExprNode} {ty : QualType} {p : Ptr} {fp : Footprint} {kr : RExpr} {v : Val}
    (hf : Reads fp) (hr : FR ⟨L, a⟩ m rhs y kr) : ¬ ExprConflict (.op nd ty [.loc p fp, kr, .val v []]) :=
  not_exprConflict_of_reads (by
    simpa [RExpr.touched, touchedList] using reads_append (reads_append hf hr.reads) reads_nil)

end

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType}
  {tc fc : ConvKind} {b off : Nat} {f : FFmt} {al : Nat} {x y : Val}

variable {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}

/-- Every redex position of a form not done is inert. -/
theorem CSLF.inert (ha : CpdLF ⟨L, a⟩ m lhs rhs o k ct tc fc b off f al x y) {e : RExpr} {m' : Mem}
    (h : CSLF ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off f o x y e m')
    (hd : e.done = none) : ∀ r₀ x' r', Plug e r₀ x' r' → Inert L a m r₀ := by
  intro r₀ x' r' hp
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hl hr =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact ha.inert_node hl hr
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
    · exact hr.inert ha.op _ _ _ hp'
  | held hl hr hb =>
    rcases plug_triple hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact ha.inert_held hl hr hb
    · obtain ⟨rfl, -⟩ := plug_loc hp'; exact hl.inert
    · exact hr.inert ha.op _ _ _ hp'
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | pend =>
    cases hp with
    | here => exact ha.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | done => simp [RExpr.done] at hd

theorem CSLF.inertRet (ha : CpdLF ⟨L, a⟩ m lhs rhs o k ct tc fc b off f al x y) {e : RExpr} {m' : Mem}
    (h : CSLF ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off f o x y e m')
    (hd : e.done = none) : ∀ r₀ x' r', PlugRet e r₀ x' r' → Inert L a m r₀ := by
  intro r₀ x' r' hp
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hl hr =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact ha.inert_node hl hr
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
    · exact hr.inertRet ha.op _ _ _ hp'
  | held hl hr hb =>
    rcases plugRet_triple hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact ha.inert_held hl hr hb
    · obtain ⟨rfl, -⟩ := plugRet_loc hp'; exact hl.inert
    · exact hr.inertRet ha.op _ _ _ hp'
    · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | pend =>
    cases hp with
    | here => exact ha.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | done => simp [RExpr.done] at hd

theorem CSLF.nc {e : RExpr} {m' : Mem}
    (h : CSLF ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off f o x y e m') :
    ¬ ExprConflict e := by
  cases h with
  | src => exact not_exprConflict_src
  | node hl hr => exact not_exprConflict_pairFR hl hr
  | held hl hr hb => exact not_exprConflict_heldFR (by simpa [RExpr.touched] using hl.reads) hr
  | pend => exact not_exprConflict_pend
  | done => rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1

/-- **A step at a position of a form not done** gives a form, with less
work left. -/
theorem CSLF.red (ha : CpdLF ⟨L, a⟩ m lhs rhs o k ct tc fc b off f al x y) {e r₀ x' e' : RExpr} {m' m'' : Mem}
    (h : CSLF ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off f o x y e m')
    (hd : e.done = none) (hp : Plug e r₀ x' e') (hred : Red ⟨L, a⟩ r₀ m' x' m'') :
    CSLF ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off f o x y e' m'' ∧
      cpdLFW lhs rhs e' < cpdLFW lhs rhs e := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    have hl : Good ⟨L, a⟩ m lhs := good_of_locVal ha.loc
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.src hl) .src, by simp [cpdLFW, μ]⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node kl kr hl hr =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · rcases ha.red_node hl hr hred with ⟨z, fp, hz, rfl, rfl⟩ | ⟨z, fp, hz, rfl, rfl⟩ | ⟨f₁, blk, rfl, hb, rfl, rfl⟩
      · exact ⟨.done hz, by simp [cpdLFW]⟩
      · exact ⟨.pend hz, by simp [cpdLFW]⟩
      · exact ⟨.held hl hr hb, by simp [cpdLFW, μ]⟩
    · obtain ⟨rfl, hl', hlt⟩ := pe_plug_red hl hp' hred
      exact ⟨.node hl' hr, by simp only [cpdLFW]; omega⟩
    · obtain ⟨rfl, hr', hlt⟩ := hr.step ha.op hp' hred
      exact ⟨.node hl hr', by simp only [cpdLFW]; omega⟩
  | @held f₁ kr blk hl hr hb =>
    rcases plug_triple hp with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩ | ⟨kr', hp', rfl⟩ | ⟨_, hp', rfl⟩
    · rcases ha.red_held hl hr hb hred with ⟨z, fp, hz, rfl, rfl⟩ | ⟨z, fp, hz, rfl, rfl⟩
      · exact ⟨.done hz, by simp [cpdLFW]⟩
      · exact ⟨.pend hz, by simp [cpdLFW]⟩
    · obtain ⟨rfl, -⟩ := plug_loc hp'; cases hred
    · obtain ⟨rfl, hr', hlt⟩ := hr.step ha.op hp' hred
      exact ⟨.held hl hr' hb, by simp only [cpdLFW]; omega⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | @pend z fp hz =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := ha.red_pend hred
      exact ⟨.done hz, by simp [cpdLFW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

/-- **A form not done has a step** at a position. -/
theorem CSLF.exists (ha : CpdLF ⟨L, a⟩ m lhs rhs o k ct tc fc b off f al x y) {e : RExpr} {m' : Mem}
    (h : CSLF ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off f o x y e m')
    (hd : e.done = none) : ∃ r₀ x' e' m'', Plug e r₀ x' e' ∧ Red ⟨L, a⟩ r₀ m' x' m'' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kl kr hl hr =>
    cases hdl : kl.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
    | some _ =>
      cases hdr : kr.done with
      | none =>
        obtain ⟨r₀, x', r', hp, hb, hred⟩ := hr.progress ha.op hdr
        exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, hb⟩
      | some _ =>
        obtain ⟨_, _, _, hred⟩ := ha.red_exists (fe := fe) (ty := ty) hl hr (by simp [hdl]) (by simp [hdr]) ha.slot
          ha.cell
        exact ⟨_, _, _, _, .here, hred, rfl⟩
  | @held f₁ kr blk hl hr hb =>
    cases hdr : kr.done with
    | none =>
      obtain ⟨r₀, x', r', hp, hb', hred⟩ := hr.progress ha.op hdr
      exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, hb'⟩
    | some _ =>
      obtain ⟨blk₀, ints, hb₀, hok, hi, hx⟩ := cellValAt_some ha.cell
      rw [hb] at hb₀; cases hb₀
      obtain ⟨_, _, hred⟩ := ha.red_exists_held (fe := fe) (ty := ty) (bs := Mem.getBytes blk off (Chunk.flt f).size)
        hl hr (by simp [hdr]) (by simp [Mem.getBytes, Chunk.size]) (by simp [Chunk.size, hi, hx]) ha.slot
      exact ⟨_, _, _, _, .here, hred, rfl⟩
  | pend =>
    obtain ⟨blk, hb, hok, -⟩ := ha.slot
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [cpdLFPend] using hb) hok.2.1, rfl⟩
  | done => simp [RExpr.done] at hd

/-- The memory of a form not done is the start's. -/
theorem CSLF.mem {e : RExpr} {m' : Mem}
    (h : CSLF ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off f o x y e m')
    (hd : e.done = none) : m' = m := by
  cases h <;> first | rfl | simp [RExpr.done] at hd

/-- **The steps of a floating compound assignment's evaluation.** -/
theorem step_CSLF {E : EnvSpec} {log : List Event} (ha : CpdLF ⟨L, a⟩ m lhs rhs o k ct tc fc b off f al x y)
    {e : RExpr} {m' : Mem}
    (h : CSLF ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off f o x y e m')
    (hd : e.done = none) {c : ExprCont} {kc : Cont} {stk : List Frame} (hc : NotAsm c) {l : Option Event}
    {st : State} (hs : Step L E log (.expr e c kc a stk m') l st) :
    l = none ∧ ∃ e' m'', st = .expr e' c kc a stk m'' ∧
      CSLF ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off f o x y e' m'' ∧
      cpdLFW lhs rhs e' < cpdLFW lhs rhs e := by
  obtain rfl := h.mem hd
  obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert (h.inert ha hd) (h.inertRet ha hd) h.nc hd hc hs
  exact ⟨rfl, _, _, rfl, h.red ha hd hp hred⟩

theorem step_CSLF_exists {E : EnvSpec} {log : List Event} (ha : CpdLF ⟨L, a⟩ m lhs rhs o k ct tc fc b off f al x y)
    {e : RExpr} {m' : Mem}
    (h : CSLF ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off f o x y e m')
    (hd : e.done = none) {c : ExprCont} {kc : Cont} {stk : List Frame} :
    ∃ st, Step L E log (.expr e c kc a stk m') none st := by
  obtain ⟨r₀, x', e', m'', hp, hred, hb⟩ := h.exists ha hd
  exact step_of_red h.nc hb hp hred

end

/-! ### Reach rules -/

theorem fltBytes_eq_of {f : FFmt} {z : Val} (hz : FltOf f z) :
    fltBytes f z = (bytesOfInt f.bytes (fltBits z)).map AByte.int := by
  cases f <;> cases z <;> simp_all [FltOf] <;> rfl

theorem wrapInt_fltBits_of {f : FFmt} {z : Val} (hz : FltOf f z) : wrapInt false f.bytes (fltBits z) = fltBits z := by
  cases f <;> cases z <;> simp_all [FltOf, wrapInt, fltBits, FFmt.bytes] <;> omega

/-- **A floating value written into a slot reads back as its bits.** -/
theorem cellValAt_fltBytes_of {m : Mem} {b off : Nat} {f : FFmt} {al : Nat} {z : Val}
    (hs : SlotAt m b off (Chunk.flt f).size al) (hz : FltOf f z) :
    cellValAt (VerifiedCC.Logic.setMem m b off (fltBytes f z)) b off f.bytes false al = some (fltBits z) := by
  have hr : ReadAt m b off f.bytes al := by simpa [Chunk.size] using hs.readAt
  rw [fltBytes_eq_of hz, cellValAt_setMem_self hr, wrapInt_fltBits_of hz]

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType}
  {tc fc : ConvKind} {b off : Nat} {f : FFmt} {al : Nat} {x y : Val}

/-- **A floating compound assignment through an lvalue evaluates silently
to a permitted result**, its bytes written, into a block not protected,
under a continuation that is not an inline-assembly operand's (`NotAsm`):
each execution reaches one permitted result, and the continuation is taken
for every result `z` the arithmetic permits. -/
theorem reach_fcompoundL (hIK : IKeep I K) (ha : CpdLF ⟨L, a⟩ m lhs rhs o k ct tc fc b off f al x y)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {c : ExprCont} {kc : Cont} {stk : List Frame}
    (hc : NotAsm c) (hK : ¬ K b)
    (hI : I (.expr (.src (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) c kc a stk m, log))
    (hk : ∀ z fp, FCpdRes f o x y z →
      I (.expr (.val z fp) c kc a stk (VerifiedCC.Logic.setMem m b off (fltBytes f z)), log) →
      Reach (openLTS L E) I W Q (.expr (.val z fp) c kc a stk (VerifiedCC.Logic.setMem m b off (fltBytes f z)), log)) :
    Reach (openLTS L E) I W Q (.expr (.src (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) c kc a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) c kc a stk m)
    rfl (CSLF ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off f o x y) (cpdLFW lhs rhs)
    ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h; cases h <;> first | exact Kept.refl _ | exact Kept.setMem hK _ _
  · intro r m' h hd; exact step_CSLF_exists ha h hd
  · intro r m' h hd l st hs; exact step_CSLF ha h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | done hz => exact hk _ _ hz hI'
    | _ => simp [RExpr.done] at hd

/-- **A floating compound assignment statement through an lvalue**, into
a block not protected, for every permitted result. -/
theorem reach_fcompoundLStmt (hIK : IKeep I K) (ha : CpdLF ⟨L, a⟩ m lhs rhs o k ct tc fc b off f al x y)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {kc : Cont} {stk : List Frame} (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) kc a stk m, log))
    (h : ∀ z, FCpdRes f o x y z → I (.stmt .null kc a stk (VerifiedCC.Logic.setMem m b off (fltBytes f z)), log) →
      Reach (openLTS L E) I W Q (.stmt .null kc a stk (VerifiedCC.Logic.setMem m b off (fltBytes f z)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) kc a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_fcompoundL hIK ha notAsm_discard hK hI₀ fun _ _ hz hI₁ =>
      Only.reachSame hIK only_discardV rfl rfl hI₁ (h _ hz)

variable {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {stk : List Frame} {kc : Cont}

/-- **`lhs op= rhs;` through a floating lvalue, into a block whose frame
entries, if it has any, all have layout `.obj`** (nauty.c:693,
`stats->grpsize1 /= 1e10;`), with `reach_vcg_asgFltConstAt`'s frame.
Covered (`CpdLF`): the computation type the left operand's own (here
`double op= double`), and a right operand that is a floating constant or
an `IntFlt` usual arithmetic conversion to floating of an integer
expression of at most 64 bits whose value `pureVal` gives (`FOp`). The continuation is taken for **every** result `z` the
arithmetic permits (`FCpdRes`, `Red.fcompound`), with the frame after the
write in both memories (`FrB.setMemAt`), the bound of `K`, and the cell
read back as `z`'s bits. -/
theorem reach_vcg_fcompoundAt (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (ha : CpdLF ⟨L, A⟩ M lhs rhs o k ct tc fc b off f al x y)
    (hs : ∀ s ∈ flat S, s.b = b → ∃ n al, s.lay = .obj n al)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) kc A stk M, log))
    (h : ∀ z, FCpdRes f o x y z →
      FrB heap L (VerifiedCC.Logic.setMem m₀ b off (fltBytes f z)) A S
        (VerifiedCC.Logic.setMem M b off (fltBytes f z)) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off (fltBytes f z)).next) →
      cellValAt (VerifiedCC.Logic.setMem M b off (fltBytes f z)) b off f.bytes false al = some (fltBits z) →
      I (.stmt .null kc A stk (VerifiedCC.Logic.setMem M b off (fltBytes f z)), log) →
      Reach (openLTS L E) I W Q (.stmt .null kc A stk (VerifiedCC.Logic.setMem M b off (fltBytes f z)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) kc A stk M, log) :=
  reach_fcompoundLStmt hIK ha hKb hI fun z hz => by
    have hF' := hF.setMemAt (bs := (bytesOfInt f.bytes (fltBits z)).map AByte.int) StoreOK.ints hs off
    rw [← fltBytes_eq_of hz.fltOf] at hF'
    exact h z hz hF' (by simpa using hK) (cellValAt_fltBytes_of ha.slot hz.fltOf)

/-- **`lhs op= rhs;` through an integer lvalue (`CpdL`), into a block
whose frame entries, if it has any, all have layout `.obj`** (nauty.c:693,
`stats->grpsize2 += 10;`), with `reach_vcg_asgFltConstAt`'s frame: the
frame after the write in both memories (`FrB.setMemAt`), the bound of
`K`. `CpdL.arith` is the premise that `intArith` has a result (it fails,
for example, on signed overflow or division by zero, C17 6.5p5,
6.5.5p5). -/
theorem reach_vcg_compoundAt (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {n : Nat} {s : Bool}
    {x' y' z' : Int} {kl : IntKind} (ha : CpdL ⟨L, A⟩ M lhs rhs o k ct tc fc b off n s al x' y' z' kl)
    (hs : ∀ s ∈ flat S, s.b = b → ∃ n al, s.lay = .obj n al)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) kc A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl z'))) A S
        (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl z'))) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl z'))).next) →
      I (.stmt .null kc A stk (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl z'))), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null kc A stk (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl z'))), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) kc A stk M, log) :=
  reach_compoundLStmt hIK ha hKb hI (h (hF.setMemAt StoreOK.ints hs off) (by simpa using hK))

end

end VerifiedCC.Logic.VCG
