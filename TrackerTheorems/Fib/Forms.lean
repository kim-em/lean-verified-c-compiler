/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.Facts
import TrackerTheorems.Logic.Nodes
import TrackerTheorems.Logic.Call1

/-!
# `fib`'s return expression as it is evaluated

The forms of `n < 2 ? (long)n : fib(n - 1) + fib(n - 2)` in an
activation of `fib` with `n` in the block `b`: each call (`CallF`), the
sum (`AddF`) and the whole (`FibS`), with their steps, redexes and
progress.
-/

namespace TrackerTheorems.Fib

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The context of an activation of `fib` with `n` in the block `b`. -/
abbrev ctx (L : Linked) (u : Nat) (b : BlockId) : Ctx := ⟨L, actOf u b⟩

/-- The designator `fib`. -/
abbrev fnV (fnT : QualType) (ls : List SrcPos) : Expr := .mk (.var (.global "fib" none)) fnT .lvalue ls[0]!
/-- `fib`, decayed. -/
abbrev fnE (fnT pT : QualType) (ls : List SrcPos) : Expr :=
  .mk (.conv .functionDecay (fnV fnT ls) false false []) pT .rvalue ls[1]!
/-- `n - j`. -/
abbrev argE (j : Int) (ls : List SrcPos) : Expr :=
  .mk (.arith .sub (.signed 32) (lvN ls[2]! ls[3]!) (.mk (.intConst j) tInt .rvalue ls[4]!) false) tInt .rvalue ls[5]!
/-- `n < 2`. -/
abbrev condC (l : List SrcPos) : Expr :=
  .mk (.cmp .lt (.signed 32) (lvN l[0]! l[1]!) (.mk (.intConst 2) tInt .rvalue l[2]!) false) tInt .rvalue l[3]!
/-- `(long)n`. -/
abbrev condT (l : List SrcPos) : Expr := .mk (.conv .usualArith (lvN l[4]! l[5]!) false false []) tLong .rvalue l[6]!
/-- `fib(n - 1) + fib(n - 2)`. -/
abbrev addE (fnT pT : QualType) (l ls₁ ls₂ : List SrcPos) : Expr :=
  .mk (.arith .add (.signed 64) (callFib fnT pT fibDecl.type 1 ls₁) (callFib fnT pT fibDecl.type 2 ls₂) false)
    tLong .rvalue l[7]!
/-- The whole return expression. -/
abbrev topE (fnT pT : QualType) (l ls₁ ls₂ : List SrcPos) : Expr :=
  .mk (.cond (condC l) (condT l) (addE fnT pT l ls₁ ls₂)) tLong .rvalue l[8]!

section
variable (L : Linked) (u : Nat) (b bf : BlockId) (n : Nat) (fnT pT : QualType)

/-- The call `fib(n - j)`, as it is evaluated in `m`. -/
inductive CallF (m : Mem) (j : Nat) (ls : List SrcPos) : RExpr → Prop
  | src : CallF m j ls (.src (callFib fnT pT fibDecl.type j ls))
  | op {kf ka} : FnF (ctx L u b) m (fnV fnT ls) false false pT .rvalue ls[1]! bf kf →
      PE (ctx L u b) m (argE j ls) ka →
      CallF m j ls (.op (.call (fnE fnT pT ls) #[argE j ls] fibDecl.type false) tLong [kf, ka])
  | val {fp} : Reads fp → CallF m j ls (.val (.int (fib (n - j))) fp)

/-- The call `fib(n - j)` ready to be made. -/
abbrev readyCall (j : Nat) (ls : List SrcPos) (fpa : Footprint) : RExpr :=
  .op (.call (fnE fnT pT ls) #[argE j ls] fibDecl.type false) tLong
    [.val (.ptr (.blk bf 0 .whole)) [], .val (.int ((n : Int) - j)) fpa]
end

/-! ### Values -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {m : Mem} {n : Nat}

theorem refBlock_n : refBlock (ctx L u b) (.local "n") = some b := by simp [refBlock, Act.bind]

theorem declVol_n : declVol (ctx L u b) (.local "n") = false := by rfl

theorem intTy_tInt : intTy tInt = true := rfl

theorem readVal_n (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 4 true 4 = some (n : Int)) :
    readVal (ctx L u b) m (.local "n") tInt = some (n : Int) := by
  rw [readVal_eq rfl declVol_n refBlock_n (access_int hT), hc]

theorem pureVal_lvN (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 4 true 4 = some (n : Int))
    (l₁ l₂ : SrcPos) : pureVal (ctx L u b) m (lvN l₁ l₂) = some (n : Int) := by
  simp only [pureVal]; exact readVal_n hT hc

theorem pureVal_argE (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 4 true 4 = some (n : Int)) (hn : n < 63)
    (j : Nat) (hj : j ≤ 2) (ls : List SrcPos) : pureVal (ctx L u b) m (argE j ls) = some ((n : Int) - j) := by
  simp only [pureVal, intTy_tInt, Ast.Expr.ty, arithIntOf, readVal_n hT hc, Bool.and_self, ↓reduceIte]
  exact intArith_sub_signed ⟨by simp; omega, by simp; omega⟩

theorem pureVal_condC (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 4 true 4 = some (n : Int))
    (l : List SrcPos) : pureVal (ctx L u b) m (condC l) = some (if n < 2 then 1 else 0) := by
  simp [pureVal, intTy_tInt, Ast.Expr.ty, cmpIsInt, readVal_n hT hc, cmpNum]
  split <;> split <;> first | rfl | omega

theorem pureVal_condT (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 4 true 4 = some (n : Int)) (hn : n < 63)
    (l : List SrcPos) : pureVal (ctx L u b) m (condT l) = some (n : Int) := by
  simp only [pureVal, intConvKind, intTy_tInt, Ast.Expr.ty, readVal_n hT hc, Bool.and_self, ↓reduceIte]
  have : (n : Int) < 63 := by exact_mod_cast hn
  simp only [Option.map_some]
  show some (convInt L.target .long (n : Int)) = _
  rw [convInt_long (x := (n : Int)) hT (by omega) (by omega)]
end

/-! ### A call -/

section
variable {L : Linked} {u : Nat} {b bf : BlockId} {n : Nat} {fnT pT : QualType} {m m' : Mem} {j : Nat}
  {ls : List SrcPos}

theorem refBlock_fib (hres : L.resolve u "fib" = some bf) : refBlock (ctx L u b) (.global "fib" none) = some bf :=
  hres

theorem argE_good (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 4 true 4 = some (n : Int)) (hn : n < 63)
    (hj : j ≤ 2) : (pureVal (ctx L u b) m (argE j ls)).isSome := by
  rw [pureVal_argE hT hc hn j hj]; rfl

theorem CallF.step {k r₀ x k' : RExpr} (h : CallF L u b bf n fnT pT m j ls k)
    (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 4 true 4 = some (n : Int)) (hn : n < 63) (hj : j ≤ 2)
    (hres : L.resolve u "fib" = some bf)
    (hp : Plug k r₀ x k') (hi : Inert L (actOf u b) m r₀) (hr : Red (ctx L u b) r₀ m x m') :
    m' = m ∧ CallF L u b bf n fnT pT m j ls k' ∧ μ k' < μ k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_call_src hr
    have hg := argE_good (u := u) (ls := ls) hT hc hn hj
    refine ⟨rfl, .op .src (.src (.inl hg)), ?_⟩
    simp [μ, μl, esz, ew]
  | op hf ha =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact absurd rfl (hi.notCall _ _ _ _ _ _)
    · obtain ⟨rfl, hf', hlt⟩ := hf.step (refBlock_fib hres) hp₁ hr
      exact ⟨rfl, .op hf' ha, by simp only [μ, μl]; omega⟩
    · obtain ⟨rfl, ha', hlt⟩ := pe_plug_red ha hp₁ hr
      exact ⟨rfl, .op hf ha', by simp only [μ, μl]; omega⟩
  | val => obtain ⟨rfl, rfl⟩ := plug_val hp; cases hr

theorem CallF.redexes {k : RExpr} (h : CallF L u b bf n fnT pT m j ls k) : Redexes L (actOf u b) m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | op hf ha =>
    refine .op (.inr ⟨_, _, _, _, _, _, rfl, fun i st r => ?_⟩) (fun k hk => ?_)
    · match i with
      | 0 => simpa using hf.not_pend
      | 1 => simp; rintro rfl; exact ha.not_pend
      | _ + 2 => simp
    · simp at hk; rcases hk with rfl | rfl
      · exact hf.redexes
      · exact .pe ha
  | val => exact .val

theorem CallF.reads {k : RExpr} (h : CallF L u b bf n fnT pT m j ls k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | op hf ha => simpa [RExpr.touched, touchedList] using reads_append hf.reads ha.reads
  | val hf => exact hf

theorem CallF.rmwOpen {k : RExpr} (h : CallF L u b bf n fnT pT m j ls k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | op hf ha => simp [RExpr.rmwOpen, heldRead, rmwOpenList, hf.rmwOpen, ha.rmwOpen]
  | val => rfl

theorem CallF.alike {k : RExpr} (hm : ReadsAlike (ctx L u b) m' m) (h : CallF L u b bf n fnT pT m j ls k) :
    CallF L u b bf n fnT pT m' j ls k := by
  cases h with
  | src => exact .src
  | op hf ha => exact .op (hf.alike hm) (ha.alike hm)
  | val hf => exact .val hf

theorem CallF.not_pend {k : RExpr} (h : CallF L u b bf n fnT pT m j ls k) : ∀ st r, k ≠ .pend st r := by
  cases h <;> simp

theorem CallF.done {k : RExpr} {fp : Footprint} (h : CallF L u b bf n fnT pT m j ls k) (hd : k.done = some fp) :
    k = .val (.int (fib (n - j))) fp ∧ Reads fp := by
  cases h <;> simp_all [RExpr.done]

/-- A call ready to be made is the call node itself, its operands values. -/
theorem CallF.call_pos {k x k' : RExpr} {fn args fty gen ty kids}
    (h : CallF L u b bf n fnT pT m j ls k)
    (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 4 true 4 = some (n : Int)) (hn : n < 63) (hj : j ≤ 2)
    (hp : Plug k (.op (.call fn args fty gen) ty kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    k' = x ∧ ∃ fpa, Reads fpa ∧ k = readyCall bf n fnT pT j ls fpa ∧
      RExpr.op (.call fn args fty gen) ty kids = readyCall bf n fnT pT j ls fpa := by
  cases h with
  | src => cases (plug_src hp).1
  | @op kf ka hf ha =>
    rcases plug_pair hp with ⟨he, rfl⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
      have hdf := hd kf (by simp); have hda := hd ka (by simp)
      obtain ⟨ff, hff⟩ := Option.isSome_iff_exists.mp hdf
      obtain ⟨rfl, rfl⟩ := hf.done hff
      obtain ⟨v, fpa, hv, hra, rfl⟩ := ha.done_val hda (argE_good (u := u) hT hc hn hj)
      rw [pureVal_argE hT hc hn j hj] at hv; cases hv
      exact ⟨rfl, fpa, hra, rfl, rfl⟩
    · exact (hf.not_plug_call hp₁).elim
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ ha; cases he₀
  | val => cases (plug_val hp).1

theorem CallF.not_plugRet_hole {k y k' : RExpr} {fp : Footprint} (h : CallF L u b bf n fnT pT m j ls k)
    (hp : PlugRet k (.hole fp) y k') : False := by
  cases h with
  | src => cases (plugRet_src hp).1
  | op hf ha =>
    rcases plugRet_pair_eq hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · exact hf.not_plugRet_hole hp₁
    · obtain ⟨e₀, he₀⟩ := plugRet_PE hp₁ ha; cases he₀
  | val => cases (plugRet_val hp).1

/-- A call not yet a value has a step, or is ready. -/
theorem CallF.progress {k : RExpr} (h : CallF L u b bf n fnT pT m j ls k)
    (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 4 true 4 = some (n : Int)) (hn : n < 63) (hj : j ≤ 2)
    (hd : k.done = none) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red (ctx L u b) r₀ m x m) ∨
      ∃ fpa, Reads fpa ∧ k = readyCall bf n fnT pT j ls fpa := by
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
        obtain ⟨r₀, x, k', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red ha hda
        exact .inl ⟨r₀, x, _, .kid (i := 1) rfl hp, he₀.not_builtin, hr⟩
      | some fa =>
        obtain ⟨v, fpa, hv, hra, rfl⟩ := ha.done_val (by simp [hda]) (argE_good (u := u) hT hc hn hj)
        rw [pureVal_argE hT hc hn j hj] at hv; cases hv
        exact .inr ⟨fpa, hra, rfl⟩
  | val => simp [RExpr.done] at hd
end

/-! ### The sum -/

theorem fib_sum {n : Nat} (hn2 : 2 ≤ n) (hn : n < 63) :
    intArith .add true 64 (fib (n - 1) : Int) (fib (n - 2) : Int) = some (fib n : Int) := by
  have h := fib_add n hn2
  have hl := fib_lt n hn
  have hz : ((fib (n - 1) : Int) + fib (n - 2)) = fib n := by exact_mod_cast h
  rw [intArith_add_signed, hz]
  rw [hz]; constructor
  · have : (0 : Int) ≤ fib n := Int.natCast_nonneg _
    have : (0 : Int) ≤ 2 ^ (64 - 1) := by decide
    omega
  · exact hl

section
variable (L : Linked) (u : Nat) (b bf : BlockId) (n : Nat) (fnT pT : QualType) (ls₁ ls₂ l : List SrcPos)

/-- The sum `fib(n - 1) + fib(n - 2)`, as it is evaluated in `m`. -/
inductive AddF (m : Mem) : RExpr → Prop
  | src : AddF m (.src (addE fnT pT l ls₁ ls₂))
  | op {k₁ k₂} : CallF L u b bf n fnT pT m 1 ls₁ k₁ → CallF L u b bf n fnT pT m 2 ls₂ k₂ →
      AddF m (.op (.arith .add (.signed 64) (callFib fnT pT fibDecl.type 1 ls₁) (callFib fnT pT fibDecl.type 2 ls₂) false)
        tLong [k₁, k₂])
  | val {fp} : Reads fp → AddF m (.val (.int (fib n)) fp)
end

section
variable {L : Linked} {u : Nat} {b bf : BlockId} {n : Nat} {fnT pT : QualType} {m m' : Mem} {ls₁ ls₂ l : List SrcPos}

theorem CallF.int {k : RExpr} {j : Nat} {ls : List SrcPos} (h : CallF L u b bf n fnT pT m j ls k) :
    ∀ v f, k = .val v f → ∃ x, v = .int x := by
  intro v f he; cases h <;> cases he; exact ⟨_, rfl⟩

theorem AddF.step {k r₀ x k' : RExpr} (h : AddF L u b bf n fnT pT ls₁ ls₂ l m k)
    (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 4 true 4 = some (n : Int)) (hn2 : 2 ≤ n) (hn : n < 63)
    (hres : L.resolve u "fib" = some bf)
    (hp : Plug k r₀ x k') (hi : Inert L (actOf u b) m r₀) (hr : Red (ctx L u b) r₀ m x m') :
    m' = m ∧ AddF L u b bf n fnT pT ls₁ ls₂ l m k' ∧ μ k' < μ k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_arith_src hr
    exact ⟨rfl, .op .src .src, by simp [μ, μl, esz]⟩
  | op h₁ h₂ =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · obtain ⟨x₁, f₁, y₁, f₂, z, rfl, rfl, hz, rfl, rfl⟩ :=
        red_arith_op h₁.not_pend h₂.not_pend h₁.int h₂.int hr
      cases h₁ with | val hf₁ => cases h₂ with | val hf₂ =>
      rw [fib_sum hn2 hn] at hz; cases hz
      exact ⟨rfl, .val (reads_append hf₁ hf₂), by simp [μ, μl]⟩
    · obtain ⟨rfl, h₁', hlt⟩ := h₁.step hT hc hn (by decide) hres hp₁ hi hr
      exact ⟨rfl, .op h₁' h₂, by simp only [μ, μl]; omega⟩
    · obtain ⟨rfl, h₂', hlt⟩ := h₂.step hT hc hn (by decide) hres hp₁ hi hr
      exact ⟨rfl, .op h₁ h₂', by simp only [μ, μl]; omega⟩
  | val => obtain ⟨rfl, rfl⟩ := plug_val hp; cases hr

theorem AddF.redexes {k : RExpr} (h : AddF L u b bf n fnT pT ls₁ ls₂ l m k) (hn2 : 2 ≤ n) (hn : n < 63) :
    Redexes L (actOf u b) m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | op h₁ h₂ =>
    refine .op (.inl (inert_arith_vals h₁.not_pend h₂.not_pend fun f₁ f₂ hd₁ hd₂ => ?_)) (fun k hk => ?_)
    · obtain ⟨rfl, hr₁⟩ := h₁.done hd₁
      obtain ⟨rfl, hr₂⟩ := h₂.done hd₂
      exact ⟨_, _, _, rfl, rfl, noConflict_reads (by simp; exact ⟨hr₁, hr₂⟩), fib_sum hn2 hn⟩
    · simp at hk; rcases hk with rfl | rfl
      · exact h₁.redexes
      · exact h₂.redexes
  | val => exact .val

theorem AddF.reads {k : RExpr} (h : AddF L u b bf n fnT pT ls₁ ls₂ l m k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | op h₁ h₂ => simpa [RExpr.touched, touchedList] using reads_append h₁.reads h₂.reads
  | val hf => exact hf

theorem AddF.rmwOpen {k : RExpr} (h : AddF L u b bf n fnT pT ls₁ ls₂ l m k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | op h₁ h₂ => simp [RExpr.rmwOpen, heldRead, rmwOpenList, h₁.rmwOpen, h₂.rmwOpen]
  | val => rfl

theorem AddF.alike {k : RExpr} (hm : ReadsAlike (ctx L u b) m' m) (h : AddF L u b bf n fnT pT ls₁ ls₂ l m k) :
    AddF L u b bf n fnT pT ls₁ ls₂ l m' k := by
  cases h with
  | src => exact .src
  | op h₁ h₂ => exact .op (h₁.alike hm) (h₂.alike hm)
  | val hf => exact .val hf

theorem AddF.not_pend {k : RExpr} (h : AddF L u b bf n fnT pT ls₁ ls₂ l m k) : ∀ st r, k ≠ .pend st r := by
  cases h <;> simp

theorem AddF.not_loc {k : RExpr} (h : AddF L u b bf n fnT pT ls₁ ls₂ l m k) : ∀ p fp, k ≠ .loc p fp := by
  cases h <;> simp

/-- A ready call in the sum is one of its two calls. -/
theorem AddF.call_pos {k x k' : RExpr} {fn args fty gen ty kids}
    (h : AddF L u b bf n fnT pT ls₁ ls₂ l m k)
    (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 4 true 4 = some (n : Int)) (hn : n < 63)
    (hp : Plug k (.op (.call fn args fty gen) ty kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    (∃ k₂ fpa, Reads fpa ∧ CallF L u b bf n fnT pT m 2 ls₂ k₂ ∧
      k = .op (.arith .add (.signed 64) (callFib fnT pT fibDecl.type 1 ls₁) (callFib fnT pT fibDecl.type 2 ls₂) false)
        tLong [readyCall bf n fnT pT 1 ls₁ fpa, k₂] ∧
      k' = .op (.arith .add (.signed 64) (callFib fnT pT fibDecl.type 1 ls₁) (callFib fnT pT fibDecl.type 2 ls₂) false)
        tLong [x, k₂] ∧
      RExpr.op (.call fn args fty gen) ty kids = readyCall bf n fnT pT 1 ls₁ fpa) ∨
    (∃ k₁ fpa, Reads fpa ∧ CallF L u b bf n fnT pT m 1 ls₁ k₁ ∧
      k = .op (.arith .add (.signed 64) (callFib fnT pT fibDecl.type 1 ls₁) (callFib fnT pT fibDecl.type 2 ls₂) false)
        tLong [k₁, readyCall bf n fnT pT 2 ls₂ fpa] ∧
      k' = .op (.arith .add (.signed 64) (callFib fnT pT fibDecl.type 1 ls₁) (callFib fnT pT fibDecl.type 2 ls₂) false)
        tLong [k₁, x] ∧
      RExpr.op (.call fn args fty gen) ty kids = readyCall bf n fnT pT 2 ls₂ fpa) := by
  cases h with
  | src => cases (plug_src hp).1
  | op h₁ h₂ =>
    rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · cases he
    · obtain ⟨rfl, fpa, hr, rfl, he⟩ := h₁.call_pos hT hc hn (by decide) hp₁ hd
      exact .inl ⟨_, fpa, hr, h₂, rfl, rfl, he⟩
    · obtain ⟨rfl, fpa, hr, rfl, he⟩ := h₂.call_pos hT hc hn (by decide) hp₁ hd
      exact .inr ⟨_, fpa, hr, h₁, rfl, rfl, he⟩
  | val => cases (plug_val hp).1

/-- The sum not yet a value has a step, or a ready call. -/
theorem AddF.progress {k : RExpr} (h : AddF L u b bf n fnT pT ls₁ ls₂ l m k)
    (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 4 true 4 = some (n : Int)) (hn2 : 2 ≤ n) (hn : n < 63)
    (hd : k.done = none) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red (ctx L u b) r₀ m x m) ∨
      ∃ j ls fpa x k', Plug k (readyCall bf n fnT pT j ls fpa) x k' := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @op k₁ k₂ h₁ h₂ =>
    cases hd₁ : k₁.done with
    | none =>
      rcases h₁.progress hT hc hn (by decide) hd₁ with ⟨r₀, x, k', hp, hb, hr⟩ | ⟨fpa, -, rfl⟩
      · exact .inl ⟨r₀, x, _, .kid (i := 0) rfl hp, hb, hr⟩
      · exact .inr ⟨1, ls₁, fpa, .hole [], _, .kid (i := 0) rfl .here⟩
    | some f₁ =>
      cases hd₂ : k₂.done with
      | none =>
        rcases h₂.progress hT hc hn (by decide) hd₂ with ⟨r₀, x, k', hp, hb, hr⟩ | ⟨fpa, -, rfl⟩
        · exact .inl ⟨r₀, x, _, .kid (i := 1) rfl hp, hb, hr⟩
        · exact .inr ⟨2, ls₂, fpa, .hole [], _, .kid (i := 1) rfl .here⟩
      | some f₂ =>
        obtain ⟨rfl, hr₁⟩ := h₁.done hd₁
        obtain ⟨rfl, hr₂⟩ := h₂.done hd₂
        exact .inl ⟨_, _, _, .here, rfl, .arith rfl (noConflict_reads (by simp; exact ⟨hr₁, hr₂⟩)) (fib_sum hn2 hn)⟩
  | val => simp [RExpr.done] at hd
end

/-! ### The whole -/

section
variable (L : Linked) (u : Nat) (b bf : BlockId) (n : Nat) (fnT pT : QualType) (ls₁ ls₂ l : List SrcPos)

/-- The conditional node of the return expression. -/
abbrev condN : ExprNode := .cond (condC l) (condT l) (addE fnT pT l ls₁ ls₂)

/-- `fib`'s return expression, as it is evaluated in `m`. -/
inductive FibS (m : Mem) : RExpr → Prop
  | src : FibS m (.src (topE fnT pT l ls₁ ls₂))
  | cnd {k} : PE (ctx L u b) m (condC l) k → FibS m (.op (condN fnT pT ls₁ ls₂ l) tLong [k])
  | lo {fp k} : n < 2 → PE (ctx L u b) m (condT l) k → Reads fp →
      FibS m (.seqd (condN fnT pT ls₁ ls₂ l) tLong fp k)
  | hi {fp k} : 2 ≤ n → AddF L u b bf n fnT pT ls₁ ls₂ l m k → Reads fp →
      FibS m (.seqd (condN fnT pT ls₁ ls₂ l) tLong fp k)
  | fin {fp} : FibS m (.val (.int (fib n)) fp)
end

section
variable {L : Linked} {u : Nat} {b bf : BlockId} {n : Nat} {fnT pT : QualType} {m m' : Mem} {ls₁ ls₂ l : List SrcPos}

theorem _root_.VerifiedCC.Logic.PE.int_of_val {X : Ctx} {e : Ast.Expr} {k : RExpr} (h : PE X m e k)
    (hp : ptrVal X m e = none) : ∀ v fp, k = .val v fp → ∃ x, v = .int x := by
  intro v fp he; cases h <;> cases he
  · exact ⟨_, rfl⟩
  · simp_all

theorem _root_.VerifiedCC.Logic.PE.not_loc' {X : Ctx} {e : Ast.Expr} {k : RExpr} (h : PE X m e k) (he : ∀ r t l, e ≠ .mk (.var r) t .lvalue l)
    (hd : ∀ p sb t l, e ≠ .mk (.deref p sb) t .lvalue l) (hm : ∀ a c i t l, e ≠ .mk (.member a c i) t .lvalue l)
    (hs : ∀ s t l, e ≠ .mk (.stringLit s) t .lvalue l) :
    ∀ p fp, k ≠ .loc p fp := by
  rintro p fp rfl; cases h
  · exact he _ _ _ rfl
  · exact hd _ _ _ _ rfl
  · exact hs _ _ _ rfl
  · exact hm _ _ _ _ _ rfl

theorem _root_.VerifiedCC.Logic.PE.val_inv {X : Ctx} {e : Ast.Expr} {v : Val} {fp : Footprint} {x : Int} (h : PE X m e (.val v fp))
    (hv : pureVal X m e = some x) : v = .int x ∧ Reads fp := by
  cases h with
  | val hv' hr => rw [hv] at hv'; cases hv'; exact ⟨rfl, hr⟩
  | ptr hp => exact (pureVal_ptrVal hv hp).elim

theorem FibS.step {r r₀ x r' : RExpr} (h : FibS L u b bf n fnT pT ls₁ ls₂ l m r)
    (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 4 true 4 = some (n : Int)) (hn : n < 63)
    (hres : L.resolve u "fib" = some bf)
    (hp : Plug r r₀ x r') (hi : Inert L (actOf u b) m r₀) (hr : Red (ctx L u b) r₀ m x m') :
    m' = m ∧ FibS L u b bf n fnT pT ls₁ ls₂ l m r' ∧ μ r' < μ r := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_cond_src hr
    exact ⟨rfl, .cnd (.src (.inl (by rw [pureVal_condC hT hc]; rfl))), by simp [μ, μl, esz]⟩
  | cnd hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · obtain ⟨v, fp, bb, rfl, hb, rfl, rfl⟩ := red_cond_op (fun st r he => by subst he; exact hk.not_pend) hr
      obtain ⟨rfl, hrd⟩ := hk.val_inv (pureVal_condC hT hc l)
      simp only [truth] at hb; cases hb
      by_cases h2 : n < 2
      · have e : ((if n < 2 then (1 : Int) else 0) != 0) = true := by simp [h2]
        refine ⟨rfl, ?_, ?_⟩
        · simp only [e, ↓reduceIte]; exact .lo h2 (.src (.inl (by rw [pureVal_condT hT hc hn]; rfl))) (reads_settle hrd)
        · simp only [e, ↓reduceIte]; simp [μ, μl, esz, ew]
      · have e : ((if n < 2 then (1 : Int) else 0) != 0) = false := by simp [h2]
        refine ⟨rfl, ?_, ?_⟩
        · simp only [e, Bool.false_eq_true, ↓reduceIte]; exact .hi (by omega) .src (reads_settle hrd)
        · simp only [e, Bool.false_eq_true, ↓reduceIte]; simp [μ, μl, esz, ew]
    · obtain ⟨rfl, hk', hlt⟩ := pe_plug_red hk hp₁ hr
      exact ⟨rfl, .cnd hk', by simp only [μ, μl]; omega⟩
  | lo h2 hk hf =>
    rcases plug_seqd_inv hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · obtain ⟨v, fp', g, rfl, -, rfl, rfl⟩ := red_cond_seqd (fun st r he => by subst he; exact hk.not_pend) hr
      obtain ⟨rfl, -⟩ := hk.val_inv (pureVal_condT hT hc hn l)
      have e : (n : Int) = fib n := by rw [fib_small n h2]
      rw [e]
      exact ⟨rfl, .fin, by simp [μ]⟩
    · obtain ⟨rfl, hk', hlt⟩ := pe_plug_red hk hp₁ hr
      exact ⟨rfl, .lo h2 hk' hf, by simp only [μ]; omega⟩
  | hi h2 hk hf =>
    rcases plug_seqd_inv hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · obtain ⟨v, fp', g, rfl, -, rfl, rfl⟩ := red_cond_seqd hk.not_pend hr
      cases hk
      exact ⟨rfl, .fin, by simp [μ]⟩
    · obtain ⟨rfl, hk', hlt⟩ := hk.step hT hc h2 hn hres hp₁ hi hr
      exact ⟨rfl, .hi h2 hk' hf, by simp only [μ]; omega⟩
  | fin => obtain ⟨rfl, rfl⟩ := plug_val hp; cases hr

theorem FibS.redexes {r : RExpr} (h : FibS L u b bf n fnT pT ls₁ ls₂ l m r) (hn : n < 63) :
    Redexes L (actOf u b) m r := by
  cases h with
  | src => exact .src (by intros; simp)
  | cnd hk =>
    refine .op (.inl (inert_cond_op (fun st r he => by subst he; exact hk.not_pend) (hk.int_of_val (by simp [ptrVal]))
      (hk.not_loc' (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)))) (fun k hk' => ?_)
    simp at hk'; subst hk'; exact .pe hk
  | lo _ hk _ =>
    exact .seqd (.inl (inert_cond_seqd (fun st r he => by subst he; exact hk.not_pend) (hk.not_loc' (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp))))
      (.pe hk)
  | hi h2 hk _ => exact .seqd (.inl (inert_cond_seqd hk.not_pend hk.not_loc)) (hk.redexes h2 hn)
  | fin => exact .val

theorem FibS.reads {r : RExpr} (h : FibS L u b bf n fnT pT ls₁ ls₂ l m r) (hfin : ∀ fp, r = .val (.int (fib n)) fp → Reads fp) :
    Reads r.touched := by
  cases h with
  | src => exact reads_nil
  | cnd hk => simpa [RExpr.touched, touchedList] using hk.reads
  | lo _ hk hf => simpa [RExpr.touched] using reads_append hf hk.reads
  | hi _ hk hf => simpa [RExpr.touched] using reads_append hf hk.reads
  | fin => exact hfin _ rfl

theorem FibS.rmwOpen {r : RExpr} (h : FibS L u b bf n fnT pT ls₁ ls₂ l m r) : r.rmwOpen = false := by
  cases h with
  | src => rfl
  | cnd hk => simp [RExpr.rmwOpen, heldRead, rmwOpenList, hk.rmwOpen]
  | lo _ hk _ => simp [RExpr.rmwOpen, hk.rmwOpen]
  | hi _ hk _ => simp [RExpr.rmwOpen, hk.rmwOpen]
  | fin => rfl

theorem FibS.alike {r : RExpr} (hm : ReadsAlike (ctx L u b) m' m) (h : FibS L u b bf n fnT pT ls₁ ls₂ l m r) :
    FibS L u b bf n fnT pT ls₁ ls₂ l m' r := by
  cases h with
  | src => exact .src
  | cnd hk => exact .cnd (hk.alike hm)
  | lo h2 hk hf => exact .lo h2 (hk.alike hm) hf
  | hi h2 hk hf => exact .hi h2 (hk.alike hm) hf
  | fin => exact .fin

theorem FibS.done {r : RExpr} {fp : Footprint} (h : FibS L u b bf n fnT pT ls₁ ls₂ l m r) (hd : r.done = some fp) :
    r = .val (.int (fib n)) fp := by
  cases h <;> simp_all [RExpr.done]

/-- A ready call in the return expression is in the sum. -/
theorem FibS.call_pos {r x r' : RExpr} {fn args fty gen ty kids} (h : FibS L u b bf n fnT pT ls₁ ls₂ l m r)
    (hp : Plug r (.op (.call fn args fty gen) ty kids) x r') :
    2 ≤ n ∧ ∃ fp k k', Reads fp ∧ AddF L u b bf n fnT pT ls₁ ls₂ l m k ∧
      r = .seqd (condN fnT pT ls₁ ls₂ l) tLong fp k ∧ r' = .seqd (condN fnT pT ls₁ ls₂ l) tLong fp k' ∧
      Plug k (.op (.call fn args fty gen) ty kids) x k' := by
  cases h with
  | src => cases (plug_src hp).1
  | cnd hk =>
    rcases plug_single hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hk; cases he₀
  | lo _ hk _ =>
    rcases plug_seqd_inv hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hk; cases he₀
  | hi h2 hk hf =>
    rcases plug_seqd_inv hp with ⟨he, -⟩ | ⟨k₁, hp₁, rfl⟩
    · cases he
    · exact ⟨h2, _, _, _, hf, hk, rfl, rfl, hp₁⟩
  | fin => cases (plug_val hp).1

/-- The return expression not yet a value has a step, or a ready call. -/
theorem FibS.progress {r : RExpr} (h : FibS L u b bf n fnT pT ls₁ ls₂ l m r)
    (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 4 true 4 = some (n : Int)) (hn : n < 63)
    (hd : r.done = none) :
    (∃ r₀ x r', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red (ctx L u b) r₀ m x m) ∨
      ∃ j ls fpa x r', Plug r (readyCall bf n fnT pT j ls fpa) x r' := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @cnd k hk =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, k', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hk hdk
      exact .inl ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀.not_builtin, hr⟩
    | some _ =>
      obtain ⟨v, fp, hv, -, rfl⟩ := hk.done_val (by simp [hdk]) (by rw [pureVal_condC hT hc]; rfl)
      exact .inl ⟨_, _, _, .here, rfl, .condL rfl⟩
  | @lo fp k _ hk _ =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, k', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hk hdk
      exact .inl ⟨r₀, x, _, .seqd hp, he₀.not_builtin, hr⟩
    | some _ =>
      obtain ⟨v, fp', hv, -, rfl⟩ := hk.done_val (by simp [hdk]) (by rw [pureVal_condT hT hc hn]; rfl)
      by_cases ha : ArrIn (L.comps (actOf u b).unit) tLong.ty
      · exact .inl ⟨_, _, _, .here, rfl, .valR (.inl ⟨_, _, _, rfl⟩) (.inl ⟨ha, rfl⟩)⟩
      · exact .inl ⟨_, _, _, .here, rfl, .valR (.inl ⟨_, _, _, rfl⟩) (.inr ⟨ha, rfl⟩)⟩
  | @hi fp k h2 hk _ =>
    cases hdk : k.done with
    | none =>
      rcases hk.progress hT hc h2 hn hdk with ⟨r₀, x, k', hp, hb, hr⟩ | ⟨j, ls, fpa, x, k', hp⟩
      · exact .inl ⟨r₀, x, _, .seqd hp, hb, hr⟩
      · exact .inr ⟨j, ls, fpa, x, _, .seqd hp⟩
    | some _ =>
      cases hk with
      | val _ =>
        by_cases ha : ArrIn (L.comps (actOf u b).unit) tLong.ty
        · exact .inl ⟨_, _, _, .here, rfl, .valR (.inl ⟨_, _, _, rfl⟩) (.inl ⟨ha, rfl⟩)⟩
        · exact .inl ⟨_, _, _, .here, rfl, .valR (.inl ⟨_, _, _, rfl⟩) (.inr ⟨ha, rfl⟩)⟩
      | _ => simp [RExpr.done] at hdk
  | fin => simp [RExpr.done] at hd
end

end TrackerTheorems.Fib
