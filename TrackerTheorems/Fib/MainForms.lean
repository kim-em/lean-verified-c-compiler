/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.Print
import TrackerTheorems.Fib.Proof
import TrackerTheorems.Logic.Cast
import TrackerTheorems.Logic.CallStop

/-!
# `print_ulong((unsigned long)fib(i))`, as it is evaluated

The forms of the call statement of `main`'s loop, as it is evaluated
(`OutF`): the designator of `print_ulong` and its argument, the cast
of the call `fib(i)` (`ArgFF`), the call evolving to its value (`InF`),
up to the call of `print_ulong` ready to be made; and the facts of each
form that `exec_calls_stop` asks for.
-/

namespace TrackerTheorems.Fib

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `main`'s activation, its `i` in the block `bi`. -/
abbrev mainAct (u : Nat) (bi : BlockId) : Act := (Act.start u mainDecl mainBody).bind "i" bi

/-- `main`'s context. -/
abbrev mCtx (L : Linked) (u : Nat) (bi : BlockId) : Ctx := ⟨L, mainAct u bi⟩

/-- `fib(i)`. -/
abbrev fibCallE (fnT pT : QualType) (l : List SrcPos) : Ast.Expr :=
  call1E (.global "fib" none) fnT l[0]! pT l[1]! (lvI l[2]! l[3]!) fibFty false tLong .rvalue l[4]!

/-- The cast's node. -/
abbrev castN (fnT pT : QualType) (l : List SrcPos) : ExprNode := .conv .cast (fibCallE fnT pT l) true false []

/-- `print_ulong((unsigned long)fib(i))`. -/
abbrev puCallE (fnT pT gnT gT : QualType) (l : List SrcPos) (a b c : SrcPos) : Ast.Expr :=
  call1E (.global "print_ulong" none) gnT a gT b (argF fnT pT l) puFty false tVoid .rvalue c

/-- The outer call's node. -/
abbrev outN (fnT pT gnT gT : QualType) (l : List SrcPos) (a b : SrcPos) : ExprNode :=
  .call (decayE (.global "print_ulong" none) gnT a gT b) #[argF fnT pT l] puFty false

/-- The ready call of `fib(i)`. -/
abbrev fibReady (fnT pT : QualType) (l : List SrcPos) (bf : BlockId) (x : Int) (fpa : Footprint) : RExpr :=
  ready1 (.global "fib" none) fnT l[0]! pT l[1]! (lvI l[2]! l[3]!) fibFty false tLong bf x fpa

/-! ### Values -/

section
variable {L : Linked} {u : Nat} {bi : BlockId} {m : Mem} {j : Nat}

theorem refBlock_i : refBlock (mCtx L u bi) (.local "i") = some bi := by simp [refBlock, Act.bind]

theorem refBlock_mglobal {s : String} {b' : BlockId} (h : L.resolve u s = some b') :
    refBlock (mCtx L u bi) (.global s none) = some b' := h

theorem declVol_i : declVol (mCtx L u bi) (.local "i") = false := by rfl

theorem readVal_i (hT : L.target = Target.x86_64_linux) (hc : cellVal m bi 4 true 4 = some (j : Int)) :
    readVal (mCtx L u bi) m (.local "i") tInt = some (j : Int) := by
  rw [readVal_eq rfl declVol_i refBlock_i (access_int hT), hc]

theorem pureVal_lvI (hT : L.target = Target.x86_64_linux) (hc : cellVal m bi 4 true 4 = some (j : Int))
    (l₁ l₂ : SrcPos) : pureVal (mCtx L u bi) m (lvI l₁ l₂) = some (j : Int) := by
  simp only [pureVal]; exact readVal_i hT hc

theorem pureVal_condI (hT : L.target = Target.x86_64_linux) (hc : cellVal m bi 4 true 4 = some (j : Int))
    (l : List SrcPos) : pureVal (mCtx L u bi) m (condI l) = some (if j ≤ 38 then 1 else 0) := by
  rw [pureVal, pureVal_lvI hT hc]
  simp [cmpNum, cmpIsInt, intTy_tInt, Ast.Expr.ty, pureVal]
  by_cases h : j ≤ 38 <;> simp [h] <;> omega
end

/-! ### The forms -/

section
variable (L : Linked) (u : Nat) (bi bf bp : BlockId) (j : Nat) (fnT pT gnT gT : QualType) (l : List SrcPos)
  (a b c : SrcPos)

/-- **The call `fib(i)` as it is evaluated in `m`**, to its value. -/
inductive InF (m : Mem) : RExpr → Prop
  | call {k} : Call1 (mCtx L u bi) m (.global "fib" none) fnT l[0]! pT l[1]! (lvI l[2]! l[3]!) fibFty false tLong
      .rvalue l[4]! bf k → InF m k
  | val {fp} : Reads fp → InF m (.val (.int (fib j)) fp)

/-- **The argument `(unsigned long)fib(i)` as it is evaluated.** -/
inductive ArgFF (m : Mem) : RExpr → Prop
  | src : ArgFF m (.src (argF fnT pT l))
  | op {k} : InF L u bi bf j fnT pT l m k → ArgFF m (.op (castN fnT pT l) tULong [k])
  | val {fp} : Reads fp → ArgFF m (.val (.int (fib j)) fp)

/-- **The call `print_ulong((unsigned long)fib(i))` as it is evaluated**,
before the call of `print_ulong`. -/
inductive OutF (m : Mem) : RExpr → Prop
  | src : OutF m (.src (puCallE fnT pT gnT gT l a b c))
  | op {kf ka} : FnF (mCtx L u bi) m (.mk (.var (.global "print_ulong" none)) gnT .lvalue a) false false gT .rvalue b
      bp kf → ArgFF L u bi bf j fnT pT l m ka → OutF m (.op (outN fnT pT gnT gT l a b) tVoid [kf, ka])
end

/-- The work left, the arguments of a call not yet started counted as
they evaluate (`μ` counts them as pure). -/
def μo : RExpr → Nat
  | .src (.mk (.call f args _ _) _ _ _) => esz f + (args.toList.map esz).sum + 3
  | r => μ r

/-! ### The call of `fib` -/

section
variable {L : Linked} {u : Nat} {bi bf bp : BlockId} {j : Nat} {fnT pT gnT gT : QualType} {l : List SrcPos}
  {a b c : SrcPos} {m m' : Mem}

theorem InF.step {k r₀ x k' : RExpr} (h : InF L u bi bf j fnT pT l m k)
    (hT : L.target = Target.x86_64_linux) (hc : cellVal m bi 4 true 4 = some (j : Int))
    (hres : L.resolve u "fib" = some bf)
    (hp : Plug k r₀ x k') (hi : Inert L (mainAct u bi) m r₀) (hr : Red (mCtx L u bi) r₀ m x m') :
    m' = m ∧ InF L u bi bf j fnT pT l m k' ∧ μ k' < μ k := by
  cases h with
  | call h =>
    obtain ⟨rfl, h', hlt⟩ := h.step (refBlock_mglobal hres) (by rw [pureVal_lvI hT hc]; rfl) hp hi hr
    exact ⟨rfl, .call h', hlt⟩
  | val => obtain ⟨rfl, rfl⟩ := plug_val hp; cases hr

theorem InF.redexes {k : RExpr} (h : InF L u bi bf j fnT pT l m k) : Redexes L (mainAct u bi) m k := by
  cases h with
  | call h => exact h.redexes
  | val => exact .val

theorem InF.reads {k : RExpr} (h : InF L u bi bf j fnT pT l m k) : Reads k.touched := by
  cases h with
  | call h => exact h.reads
  | val hf => exact hf

theorem InF.rmwOpen {k : RExpr} (h : InF L u bi bf j fnT pT l m k) : k.rmwOpen = false := by
  cases h with
  | call h => exact h.rmwOpen
  | val => rfl

theorem InF.not_pend {k : RExpr} (h : InF L u bi bf j fnT pT l m k) : ∀ st r, k ≠ .pend st r := by
  cases h with
  | call h => exact h.not_pend
  | val => simp

theorem InF.not_loc {k : RExpr} (h : InF L u bi bf j fnT pT l m k) : ∀ p fp, k ≠ .loc p fp := by
  cases h with
  | call h => exact h.not_loc
  | val => simp

theorem InF.int {k : RExpr} (h : InF L u bi bf j fnT pT l m k) : ∀ v fp, k = .val v fp → ∃ x, v = .int x := by
  cases h with
  | call h => intro v fp he; exact (h.not_val v fp he).elim
  | val => intro v fp he; cases he; exact ⟨_, rfl⟩

theorem InF.alike {k : RExpr} (hm : ReadsAlike (mCtx L u bi) m' m) (h : InF L u bi bf j fnT pT l m k) :
    InF L u bi bf j fnT pT l m' k := by
  cases h with
  | call h => exact .call (h.alike hm)
  | val hf => exact .val hf

theorem InF.done {k : RExpr} {fp : Footprint} (h : InF L u bi bf j fnT pT l m k) (hd : k.done = some fp) :
    k = .val (.int (fib j)) fp ∧ Reads fp := by
  cases h with
  | call h => rw [h.done] at hd; cases hd
  | val hf => simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩

theorem InF.call_pos {k x k' : RExpr} {fn args fty gen ty kids} (h : InF L u bi bf j fnT pT l m k)
    (hT : L.target = Target.x86_64_linux) (hc : cellVal m bi 4 true 4 = some (j : Int))
    (hp : Plug k (.op (.call fn args fty gen) ty kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    k' = x ∧ ∃ fpa, Reads fpa ∧ k = fibReady fnT pT l bf j fpa := by
  cases h with
  | call h => exact h.call_pos (pureVal_lvI hT hc _ _) hp hd
  | val => cases (plug_val hp).1

theorem InF.not_plugRet_hole {k y k' : RExpr} {fp : Footprint} (h : InF L u bi bf j fnT pT l m k)
    (hp : PlugRet k (.hole fp) y k') : False := by
  cases h with
  | call h => exact h.not_plugRet_hole hp
  | val => cases (plugRet_val hp).1

theorem InF.progress {k : RExpr} (h : InF L u bi bf j fnT pT l m k)
    (hT : L.target = Target.x86_64_linux) (hc : cellVal m bi 4 true 4 = some (j : Int)) (hd : k.done = none) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red (mCtx L u bi) r₀ m x m) ∨
      ∃ fpa, Reads fpa ∧ k = fibReady fnT pT l bf j fpa := by
  cases h with
  | call h => exact h.progress (pureVal_lvI hT hc _ _)
  | val => simp [RExpr.done] at hd
end

/-! ### The cast -/

section
variable {L : Linked} {u : Nat} {bi bf bp : BlockId} {j : Nat} {fnT pT gnT gT : QualType} {l : List SrcPos}
  {a b c : SrcPos} {m m' : Mem}

theorem fib_lt_ulong (hj : j ≤ 38) : (fib j : Int) < 2 ^ 64 := by
  have := fib_lt j (by omega); omega

theorem ArgFF.step {k r₀ x k' : RExpr} (h : ArgFF L u bi bf j fnT pT l m k)
    (hT : L.target = Target.x86_64_linux) (hc : cellVal m bi 4 true 4 = some (j : Int)) (hj : j ≤ 38)
    (hres : L.resolve u "fib" = some bf)
    (hp : Plug k r₀ x k') (hi : Inert L (mainAct u bi) m r₀) (hr : Red (mCtx L u bi) r₀ m x m') :
    m' = m ∧ ArgFF L u bi bf j fnT pT l m k' ∧ μ k' < μ k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_cast_src hr
    exact ⟨rfl, .op (.call .src), by simp [μ, μl, esz]⟩
  | op h =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · obtain ⟨v, fp, rfl, rfl, rfl⟩ := red_cast_op (k₁ := .long) (k₂ := .ulong) h.not_pend rfl rfl hr
      obtain ⟨he, hf⟩ := h.done (fp := fp) rfl
      cases he
      refine ⟨rfl, ?_, by simp [μ, μl]⟩
      rw [convInt_ulong hT (by omega) (fib_lt_ulong hj)]
      exact .val hf
    · obtain ⟨rfl, h', hlt⟩ := h.step hT hc hres hp₁ hi hr
      exact ⟨rfl, .op h', by simp only [μ, μl]; omega⟩
  | val => obtain ⟨rfl, rfl⟩ := plug_val hp; cases hr

theorem ArgFF.redexes {k : RExpr} (h : ArgFF L u bi bf j fnT pT l m k) : Redexes L (mainAct u bi) m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | op h =>
    refine .op (.inl (inert_cast_op (k₁ := .long) (k₂ := .ulong) h.not_pend h.int h.not_loc rfl rfl)) fun k hk => ?_
    simp at hk; subst hk; exact h.redexes
  | val => exact .val

theorem ArgFF.reads {k : RExpr} (h : ArgFF L u bi bf j fnT pT l m k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | op h => simpa [RExpr.touched, touchedList] using h.reads
  | val hf => exact hf

theorem ArgFF.rmwOpen {k : RExpr} (h : ArgFF L u bi bf j fnT pT l m k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | op h => simp [RExpr.rmwOpen, heldRead, rmwOpenList, h.rmwOpen]
  | val => rfl

theorem ArgFF.not_pend {k : RExpr} (h : ArgFF L u bi bf j fnT pT l m k) : ∀ st r, k ≠ .pend st r := by
  cases h <;> simp

theorem ArgFF.alike {k : RExpr} (hm : ReadsAlike (mCtx L u bi) m' m) (h : ArgFF L u bi bf j fnT pT l m k) :
    ArgFF L u bi bf j fnT pT l m' k := by
  cases h with
  | src => exact .src
  | op h => exact .op (h.alike hm)
  | val hf => exact .val hf

theorem ArgFF.done {k : RExpr} {fp : Footprint} (h : ArgFF L u bi bf j fnT pT l m k) (hd : k.done = some fp) :
    k = .val (.int (fib j)) fp ∧ Reads fp := by
  cases h with
  | val hf => simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩
  | _ => simp [RExpr.done] at hd

theorem ArgFF.call_pos {k x k' : RExpr} {fn args fty gen ty kids} (h : ArgFF L u bi bf j fnT pT l m k)
    (hT : L.target = Target.x86_64_linux) (hc : cellVal m bi 4 true 4 = some (j : Int))
    (hp : Plug k (.op (.call fn args fty gen) ty kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    ∃ fpa, Reads fpa ∧ k = .op (castN fnT pT l) tULong [fibReady fnT pT l bf j fpa] ∧
      k' = .op (castN fnT pT l) tULong [x] := by
  cases h with
  | src => cases (plug_src hp).1
  | op h =>
    rcases plug_single hp with ⟨he, -⟩ | ⟨k₁, hp₁, rfl⟩
    · cases he
    · obtain ⟨rfl, fpa, hfa, rfl⟩ := h.call_pos hT hc hp₁ hd
      exact ⟨fpa, hfa, rfl, rfl⟩
  | val => cases (plug_val hp).1

theorem ArgFF.progress {k : RExpr} (h : ArgFF L u bi bf j fnT pT l m k)
    (hT : L.target = Target.x86_64_linux) (hc : cellVal m bi 4 true 4 = some (j : Int)) (hd : k.done = none) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red (mCtx L u bi) r₀ m x m) ∨
      ∃ fpa x k', Plug k (fibReady fnT pT l bf j fpa) x k' := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @op k₀ h =>
    cases hd₀ : k₀.done with
    | none =>
      rcases h.progress hT hc hd₀ with ⟨r₀, x, k', hp, hb, hr⟩ | ⟨fpa, -, rfl⟩
      · exact .inl ⟨r₀, x, _, .kid (i := 0) rfl hp, hb, hr⟩
      · exact .inr ⟨fpa, .hole [], _, .kid (i := 0) rfl .here⟩
    | some f₀ =>
      obtain ⟨rfl, -⟩ := h.done hd₀
      exact .inl ⟨_, _, _, .here, rfl, .conv (.int (.inr (.inr (.inr (.inr rfl)))) rfl rfl)⟩
  | val => simp [RExpr.done] at hd
end

/-! ### The outer call -/

section
variable {L : Linked} {u : Nat} {bi bf bp : BlockId} {j : Nat} {fnT pT gnT gT : QualType} {l : List SrcPos}
  {a b c : SrcPos} {m m' : Mem}

/-- The call of `print_ulong` ready to be made, its argument `fib j`. -/
abbrev OutStop (gnT gT fnT pT : QualType) (l : List SrcPos) (a b : SrcPos) (bp : BlockId) (j : Nat) (r : RExpr) : Prop :=
  ∃ fpa, Reads fpa ∧ r = puReady gnT a gT b (argF fnT pT l) bp (fib j) fpa

theorem OutF.step {k r₀ x k' : RExpr} (h : OutF L u bi bf bp j fnT pT gnT gT l a b c m k)
    (hT : L.target = Target.x86_64_linux) (hc : cellVal m bi 4 true 4 = some (j : Int)) (hj : j ≤ 38)
    (hres : L.resolve u "fib" = some bf) (hresp : L.resolve u "print_ulong" = some bp)
    (hp : Plug k r₀ x k') (hi : Inert L (mainAct u bi) m r₀) (hr : Red (mCtx L u bi) r₀ m x m') :
    m' = m ∧ OutF L u bi bf bp j fnT pT gnT gT l a b c m k' ∧ μo k' < μo k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_call_src hr
    exact ⟨rfl, .op .src .src, by simp [μo, μ, μl, esz]⟩
  | op hf ha =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact absurd rfl (hi.notCall _ _ _ _ _ _)
    · obtain ⟨rfl, hf', hlt⟩ := hf.step (refBlock_mglobal hresp) hp₁ hr
      exact ⟨rfl, .op hf' ha, by simp only [μo, μ, μl]; omega⟩
    · obtain ⟨rfl, ha', hlt⟩ := ha.step hT hc hj hres hp₁ hi hr
      exact ⟨rfl, .op hf ha', by simp only [μo, μ, μl]; omega⟩

theorem OutF.redexes {k : RExpr} (h : OutF L u bi bf bp j fnT pT gnT gT l a b c m k) :
    Redexes L (mainAct u bi) m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | op hf ha =>
    refine .op (.inr ⟨_, _, _, _, _, _, rfl, fun i st r => ?_⟩) (fun k hk => ?_)
    · match i with
      | 0 => simpa using hf.not_pend
      | 1 => simp; rintro rfl; exact ha.not_pend _ _ rfl
      | _ + 2 => simp
    · simp at hk; rcases hk with rfl | rfl
      · exact hf.redexes
      · exact ha.redexes

theorem OutF.reads {k : RExpr} (h : OutF L u bi bf bp j fnT pT gnT gT l a b c m k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | op hf ha => simpa [RExpr.touched, touchedList] using reads_append hf.reads ha.reads

theorem OutF.rmwOpen {k : RExpr} (h : OutF L u bi bf bp j fnT pT gnT gT l a b c m k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | op hf ha => simp [RExpr.rmwOpen, heldRead, rmwOpenList, hf.rmwOpen, ha.rmwOpen]

theorem OutF.done {k : RExpr} (h : OutF L u bi bf bp j fnT pT gnT gT l a b c m k) : k.done = none := by
  cases h <;> rfl

theorem OutF.alike {k : RExpr} (hm : ReadsAlike (mCtx L u bi) m' m) (h : OutF L u bi bf bp j fnT pT gnT gT l a b c m k) :
    OutF L u bi bf bp j fnT pT gnT gT l a b c m' k := by
  cases h with
  | src => exact .src
  | op hf ha => exact .op (hf.alike hm) (ha.alike hm)

/-- A ready call in the statement is `print_ulong`'s (the stop), or
`fib`'s, in the cast. -/
theorem OutF.call_pos {k x k' : RExpr} {fn args fty gen ty kids} (h : OutF L u bi bf bp j fnT pT gnT gT l a b c m k)
    (hT : L.target = Target.x86_64_linux) (hc : cellVal m bi 4 true 4 = some (j : Int))
    (hp : Plug k (.op (.call fn args fty gen) ty kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    OutStop gnT gT fnT pT l a b bp j k ∨
      ∃ kf fpa, FnF (mCtx L u bi) m (.mk (.var (.global "print_ulong" none)) gnT .lvalue a) false false gT .rvalue b
        bp kf ∧ Reads fpa ∧
        k = .op (outN fnT pT gnT gT l a b) tVoid [kf, .op (castN fnT pT l) tULong [fibReady fnT pT l bf j fpa]] ∧
        k' = .op (outN fnT pT gnT gT l a b) tVoid [kf, .op (castN fnT pT l) tULong [x]] ∧
        RExpr.op (.call fn args fty gen) ty kids = fibReady fnT pT l bf j fpa := by
  cases h with
  | src => cases (plug_src hp).1
  | @op kf ka hf ha =>
    rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, rfl⟩
    · cases he
      have hdf := hd kf (by simp); have hda := hd ka (by simp)
      obtain ⟨ff, hff⟩ := Option.isSome_iff_exists.mp hdf
      obtain ⟨rfl, rfl⟩ := hf.done hff
      obtain ⟨fa, hfa⟩ := Option.isSome_iff_exists.mp hda
      obtain ⟨rfl, hra⟩ := ha.done hfa
      exact .inl ⟨fa, hra, rfl⟩
    · exact (hf.not_plug_call hp₁).elim
    · obtain ⟨fpa, hfa, rfl, rfl⟩ := ha.call_pos hT hc hp₁ hd
      refine .inr ⟨kf, fpa, hf, hfa, rfl, rfl, ?_⟩
      rcases plug_single hp₁ with ⟨he, -⟩ | ⟨k₂, hp₂, -⟩
      · cases he
      · rcases ready1_plug hp₂ with ⟨he, -⟩ | ⟨w, fp, he⟩
        · exact he
        · cases he

/-- The statement not yet at the stop has a step, or a ready call of `fib`. -/
theorem OutF.progress {k : RExpr} (h : OutF L u bi bf bp j fnT pT gnT gT l a b c m k)
    (hT : L.target = Target.x86_64_linux) (hc : cellVal m bi 4 true 4 = some (j : Int))
    (hS : ¬ OutStop gnT gT fnT pT l a b bp j k) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red (mCtx L u bi) r₀ m x m) ∨
      ∃ fpa x k', Plug k (fibReady fnT pT l bf j fpa) x k' := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @op kf ka hf ha =>
    cases hdf : kf.done with
    | none =>
      obtain ⟨r₀, x, k', hp, hb, hr⟩ := hf.progress hdf
      exact .inl ⟨r₀, x, _, .kid (i := 0) rfl hp, hb, hr⟩
    | some ff =>
      obtain ⟨rfl, rfl⟩ := hf.done hdf
      cases hda : ka.done with
      | none =>
        rcases ha.progress hT hc hda with ⟨r₀, x, k', hp, hb, hr⟩ | ⟨fpa, x, k', hp⟩
        · exact .inl ⟨r₀, x, _, .kid (i := 1) rfl hp, hb, hr⟩
        · exact .inr ⟨fpa, x, _, .kid (i := 1) rfl hp⟩
      | some fa =>
        obtain ⟨rfl, hra⟩ := ha.done hda
        exact absurd ⟨fa, hra, rfl⟩ hS

end

/-! ### The call of `fib` from `main` -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {u bf N : Nat} {a : Act} {m : Mem} {fnT pT : QualType}
  {l : List SrcPos} {j : Nat} {fpa : Footprint} {r x e' : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame}

theorem fib_callStep_main (hL : Link L u bf N) {pl : BlockId → Nat} {Y : Nat} (hp : Pre u bf N m pl Y) (hu : a.unit = u)
    (hj : j < 63) (hfa : Reads fpa) (hplug : Plug r (fibReady fnT pT l bf j fpa) x e') :
    ∃ s, CallStep L E log r c k a stk m none s := by
  obtain ⟨e'', hp'⟩ := VerifiedCC.Logic.Plug.any hplug (.hole ([[], fpa].flatten))
  obtain ⟨blk, hblk, hal, hkd⟩ := hp.fblk
  have h0 : -2 ^ 31 ≤ (j : Int) := by omega
  have h1 : (j : Int) < 2 ^ 31 := by omega
  refine ⟨_, .internal hp' rfl (noConflict_reads (by simp; exact ⟨reads_nil, hfa⟩)) rfl hblk hal hkd hL.defn rfl
    (hu ▸ hL.compat) ?_ (fun v hv => by simp at hv; subst hv; simp [Passable, Val.Indet]) rfl rfl
    (bindParams_fib hL.target h0 h1 (entry_alloc_consistent hp))⟩
  rw [hu]
  exact .cons (.inl hL.argCompat) .nil
end

end TrackerTheorems.Fib
