/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbState

/-!
# Loads, stores and lvalues of a real redex against its view

The redex obligations `RedSim` and `RedProg` (`AmbState.lean`) for the
`Red` rules of variables, `*`, `&`, loads, assignments, compound
assignments, `++`/`--` and deferred stores.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

section
variable {K : List Nat} {X : Ctx}

/-! ### Small facts -/

theorem ERels.srcs (K : List Nat) (M : Mem) (es : List Ast.Expr) : ERels K M (es.map .src) (es.map .src) := by
  induction es with
  | nil => exact .nil
  | cons e es ih => exact .cons (.src e) ih

theorem PRel.blk (K : List Nat) (M : Mem) (b o : Nat) (s : PtrSub) : PRel K M (.blk b o s) (.blk b o s) :=
  .inl ⟨rfl, notK_blk b o s⟩

/-- A related value that is a real pointer is a related pointer. -/
theorem VRel.ptr_left {M : Mem} {p : Ptr} {vv : Val} (h : VRel K M (.ptr p) vv) :
    ∃ pv, vv = .ptr pv ∧ PRel K M p pv := by
  rcases h with ⟨-, hn⟩ | ⟨p', pv, e, rfl, hp⟩
  · exact absurd rfl (hn.1 p)
  · cases e; exact ⟨pv, rfl, hp⟩

/-- A related value that is a view pointer is a related pointer. -/
theorem VRel.ptr_right {M : Mem} {v : Val} {pv : Ptr} (h : VRel K M v (.ptr pv)) :
    ∃ p, v = .ptr p ∧ PRel K M p pv := by
  rcases h with ⟨rfl, hn⟩ | ⟨p, pv', rfl, e, hp⟩
  · exact absurd rfl (hn.1 pv)
  · cases e; exact ⟨p, rfl, hp⟩

/-- A related value that is no pointer is the same. -/
theorem VRel.eq_of_left {M : Mem} {v vv : Val} (h : VRel K M v vv) (hv : ∀ p, v ≠ .ptr p) : vv = v := by
  rcases h with ⟨rfl, -⟩ | ⟨p, pv, rfl, -, -⟩
  · rfl
  · exact absurd rfl (hv p)

theorem VRel.eq_of_right {M : Mem} {v vv : Val} (h : VRel K M v vv) (hv : ∀ p, vv ≠ .ptr p) : v = vv := by
  rcases h with ⟨rfl, -⟩ | ⟨p, pv, -, rfl, -⟩
  · rfl
  · exact absurd rfl (hv pv)

theorem VRel.int (K : List Nat) (M : Mem) (z : Int) : VRel K M (.int z) (.int z) :=
  .inl ⟨rfl, .of_ne (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)⟩

/-! ### Variables, `unfold`, `*` and `&` -/

theorem RedSim.localVar {x ty cat loc b m} (h : X.act.locals x = some b) :
    RedSim K X (.src (.mk (.var (.local x)) ty cat loc)) m (.loc (.blk b 0 .whole) []) m := by
  intro V rv hM hE _ _ _
  cases hE
  exact ⟨_, _, .localVar h, hM, .loc [] (PRel.blk K m b 0 .whole), PKeep.refl _ _⟩

theorem RedProg.localVar {x ty cat loc b m} (h : X.act.locals x = some b) :
    RedProg K X (.src (.mk (.var (.local x)) ty cat loc)) m := by
  intro M r _ hE _
  cases hE
  exact ⟨_, _, .localVar h⟩

theorem RedSim.globalVar {s ty cat loc b m} (h : X.L.resolve X.act.unit s = some b) :
    RedSim K X (.src (.mk (.var (.global s none)) ty cat loc)) m (.loc (.blk b 0 .whole) []) m := by
  intro V rv hM hE _ _ _
  cases hE
  exact ⟨_, _, .globalVar h, hM, .loc [] (PRel.blk K m b 0 .whole), PKeep.refl _ _⟩

theorem RedProg.globalVar {s ty cat loc b m} (h : X.L.resolve X.act.unit s = some b) :
    RedProg K X (.src (.mk (.var (.global s none)) ty cat loc)) m := by
  intro M r _ hE _
  cases hE
  exact ⟨_, _, .globalVar h⟩

theorem RedSim.unfold {n ty cat loc es m} (h : kidsOf n = some es) :
    RedSim K X (.src (.mk n ty cat loc)) m (.op n ty (es.map .src)) m := by
  intro V rv hM hE _ _ _
  cases hE
  exact ⟨_, _, .unfold h, hM, .op n ty (ERels.srcs K m es), PKeep.refl _ _⟩

theorem RedProg.unfold {n ty cat loc es m} (h : kidsOf n = some es) :
    RedProg K X (.src (.mk n ty cat loc)) m := by
  intro M r _ hE _
  cases hE
  exact ⟨_, _, .unfold h⟩

theorem RedSim.deref {e sb ty p fp m} :
    RedSim K X (.op (.deref e sb) ty [.val (.ptr p) fp]) m (.loc p fp) m := by
  intro V rv hM hE _ _ _
  rcases hE with _ | _ | _ | @⟨_, _, _, _, hs⟩
  rcases hs with _ | @⟨_, _, _, _, hk, hs⟩
  cases hs
  rcases hk with _ | @⟨_, vv, _, hv⟩
  obtain ⟨pv, rfl, hp⟩ := hv.ptr_left
  exact ⟨_, _, .deref, hM, .loc fp hp, PKeep.refl _ _⟩

theorem RedProg.deref {e sb ty p fp m} : RedProg K X (.op (.deref e sb) ty [.val (.ptr p) fp]) m := by
  intro M r _ hE _
  rcases hE with _ | _ | _ | @⟨_, _, _, _, hs⟩
  rcases hs with _ | @⟨_, _, _, _, hk, hs⟩
  cases hs
  rcases hk with _ | @⟨v, _, _, hv⟩
  obtain ⟨q, rfl, -⟩ := hv.ptr_right
  exact ⟨_, _, .deref⟩

theorem RedSim.addrOf {e ty p fp m} : RedSim K X (.op (.addrOf e) ty [.loc p fp]) m (.val (.ptr p) fp) m := by
  intro V rv hM hE _ _ _
  rcases hE with _ | _ | _ | @⟨_, _, _, _, hs⟩
  rcases hs with _ | @⟨_, _, _, _, hk, hs⟩
  cases hs
  rcases hk with _ | _ | @⟨_, pv, _, hp⟩
  exact ⟨_, _, .addrOf, hM, .val fp (.inr ⟨p, pv, rfl, rfl, hp⟩), PKeep.refl _ _⟩

theorem RedProg.addrOf {e ty p fp m} : RedProg K X (.op (.addrOf e) ty [.loc p fp]) m := by
  intro M r _ hE _
  rcases hE with _ | _ | _ | @⟨_, _, _, _, hs⟩
  rcases hs with _ | @⟨_, _, _, _, hk, hs⟩
  cases hs
  rcases hk with _ | _ | @⟨q, _, _, -⟩
  exact ⟨_, _, .addrOf⟩

end

/-! ### View to real: reveals, exposures and conversions -/

section
variable {K : List Nat} {M V : Mem}

theorem MRel.validAddr' (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b : BlockId}
    {blk : Block} {cs : Nat → AByte} {a : Nat} (hv : ValidAddr V b { blk with contents := cs } a) :
    ValidAddr M b blk a := by
  obtain ⟨h₁, h₂, h₃, h₄, pl, hp, hpb⟩ := hv
  refine ⟨h₁, h₂, h₃, fun b' blk' a' hne hb' ha' hlt => ?_, pl, (hpl pl).mpr hp, hpb⟩
  obtain ⟨cs', hv', -⟩ := h.blocks_some hb'
  exact h₄ b' { blk' with contents := cs' } a' hne hv' ha' hlt

theorem MRel.reveal' (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b : BlockId}
    {V' : Mem} {a : Nat} (hr : Reveal V b V' a) : ∃ M', Reveal M b M' a ∧ MRel K M' V' := by
  cases hr with
  | known hb ha hadr =>
    obtain ⟨blk, cs, hb', rfl, -⟩ := h.blocks_some' hb
    exact ⟨M, .known hb' ha hadr, h⟩
  | fresh hb ha hadr hv =>
    obtain ⟨blk, cs, hb', rfl, -⟩ := h.blocks_some' hb
    exact ⟨_, .fresh hb' ha hadr (h.validAddr' hpl hv),
      h.update_meta hb' hb (some a) blk.exposed blk.shared (fun h' => absurd (show blk.addr = none from hadr) h') id⟩

theorem MRel.expose' (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b : BlockId}
    {V' : Mem} {a : Nat} (hr : Expose V b V' a) : ∃ M', Expose M b M' a ∧ MRel K M' V' := by
  cases hr with
  | mk hrv hb₁ =>
    obtain ⟨M₁, hrv', h₁⟩ := h.reveal' hpl hrv
    obtain ⟨blk₁, cs, hb₁', rfl, -⟩ := h₁.blocks_some' hb₁
    exact ⟨_, .mk hrv' hb₁', h₁.update_meta hb₁' hb₁ blk₁.addr true blk₁.shared (fun _ => rfl) (fun _ => rfl)⟩

theorem MRel.ptrToInt' (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {q : Ptr} {V' : Mem}
    {v : BitVec 64} (hr : PtrToInt V q V' v) : ∃ M', PtrToInt M q M' v ∧ MRel K M' V' := by
  cases hr with
  | blk hb ho he =>
    obtain ⟨blk, cs, hb', rfl, -⟩ := h.blocks_some' hb
    obtain ⟨M', he', h'⟩ := h.expose' hpl he
    exact ⟨M', .blk hb' ho he', h'⟩
  | addr => exact ⟨M, .addr, h⟩
  | amb he =>
    obtain ⟨M', he', h'⟩ := h.expose' hpl he
    exact ⟨M', .amb he', h'⟩

theorem MRel.revealPtr' (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {q : Ptr} {V' : Mem}
    (hr : RevealPtr V q V') : ∃ M', RevealPtr M q M' ∧ MRel K M' V' := by
  cases hr with
  | blk hr =>
    obtain ⟨M', hr', h'⟩ := h.reveal' hpl hr
    exact ⟨M', .blk hr', h'⟩
  | addr => exact ⟨M, .addr, h⟩
  | amb hr =>
    obtain ⟨M', hr', h'⟩ := h.reveal' hpl hr
    exact ⟨M', .amb hr', h'⟩

theorem MRel.revealDead' (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {q : Ptr} {V' : Mem}
    (hr : RevealDead V q V') : ∃ M', RevealDead M q M' ∧ MRel K M' V' := by
  cases hr with
  | known hb ha hadr =>
    obtain ⟨blk, cs, hb', rfl, -⟩ := h.blocks_some' hb
    exact ⟨M, .known hb' ha hadr, h⟩
  | fresh hb ha hadr hd =>
    obtain ⟨blk, cs, hb', rfl, -⟩ := h.blocks_some' hb
    obtain ⟨h₁, h₂, h₃, pl, hp, hpb⟩ := hd
    exact ⟨_, .fresh hb' ha hadr ⟨h₁, h₂, h₃, pl, (hpl pl).mpr hp, hpb⟩,
      h.update_meta hb' hb (some _) blk.exposed blk.shared (fun h' => absurd (show blk.addr = none from hadr) h') id⟩
  | none hb => exact ⟨M, .none (h.blocks_none.mp hb), h⟩
  | other ho => exact ⟨M, .other ho, h⟩

/-- An exposed block revealed already, exposed again: no change. -/
theorem expose_self {m : Mem} {b : BlockId} {blk : Block} {a : Nat} (hb : m.blocks b = some blk)
    (hl : blk.alive = true) (ha : blk.addr = some a) (he : blk.exposed = true) : Expose m b m a := by
  have e := Expose.mk (Reveal.known hb hl ha) hb
  have : { blk with exposed := true } = blk := by cases blk; simp_all
  rwa [this, update_self hb] at e

/-- **The real side of a view's integer read of an ambiguity's fragment
with its upper candidate dead**: the lower candidate's end, live or not,
changes nothing. -/
theorem dead_low {M : Mem} {b₁ b₂ : BlockId} (hadj : Adj M b₁ b₂) :
    (M.LivePtr (.blk b₁ (M.blockSize b₁) .whole) ∧ ∃ v, PtrToInt M (.blk b₁ (M.blockSize b₁) .whole) M v ∧
        RevealPtr M (.blk b₁ (M.blockSize b₁) .whole) M) ∨
      (¬ M.LivePtr (.blk b₁ (M.blockSize b₁) .whole) ∧ RevealDead M (.blk b₁ (M.blockSize b₁) .whole) M) := by
  obtain ⟨-, blk₁, blk₂, a₁, h₁, h₂, ha₁, he₁, -, -⟩ := hadj
  cases hl : blk₁.alive
  · refine .inr ⟨?_, .known h₁ hl ha₁⟩
    rintro ⟨blk, hb, ha⟩
    rw [h₁] at hb; cases hb; simp [hl] at ha
  · refine .inl ⟨⟨blk₁, h₁, hl⟩, BitVec.ofNat 64 (a₁ + M.blockSize b₁), ?_, .blk (.known h₁ hl ha₁)⟩
    exact .blk h₁ (by simp [Mem.blockSize, h₁]) (expose_self h₁ hl ha₁ he₁)

/-- The view's upper candidate of an ambiguity of `K`, dead in `M`: dead
and revealed in the view, so its reveal changes nothing. -/
theorem MRel.dead_up' (h : MRel K M V) {b₁ b₂ : BlockId} {s : PtrSub} (hadj : Adj M b₁ b₂)
    (hd : M.aliveB b₂ = false) {V' : Mem} (hr : RevealDead V (.blk b₂ 0 s) V') : V' = V := by
  obtain ⟨-, blk₁, blk₂, a₁, h₁, h₂, -, -, ha₂, -⟩ := hadj
  obtain ⟨cs, hv₂, -⟩ := h.blocks_some h₂
  exact revealDead_revealed hv₂ ha₂ hr

theorem MRel.exposeFrags' (hpl : PlIff K) {bsv : List AByte} {V' : Mem} (he : ExposeFrags V bsv V') :
    ∀ {M bs}, MRel K M V → BytesRel K M bs bsv → ∃ M', ExposeFrags M bs M' ∧ MRel K M' V' ∧ MemKeep M M' := by
  induction he with
  | nil => intro M bs h hb; cases hb; exact ⟨M, .nil, h, MemKeep.refl _⟩
  | @fragLive m m₁ m₂ pv i bs v hl hpi _ ih =>
    intro M bs h hb
    cases hb with
    | @cons o _ bs' _ ho hb' =>
    rcases ho with ⟨rfl, hnf⟩ | ⟨p, pv', k, rfl, he₁, hp⟩
    · exact absurd rfl (hnf pv i)
    cases he₁
    rcases h.norm_cases hp with hn | ⟨b₁, b₂, j, s, rfl, hadj, rfl, -, ⟨ha₂, -, hn⟩ | ⟨hd, hn⟩⟩
    · rw [← hn] at hl hpi
      obtain ⟨M₁, hpi', h₁⟩ := h.ptrToInt' (hpl _ _ h) hpi
      have hk₁ := memKeep_ptrToInt hpi'
      obtain ⟨M₂, he', h₂, hk₂⟩ := ih h₁ (hb'.mono hk₁)
      exact ⟨M₂, .fragLive ((h.livePtr _).mp hl) hpi' he', h₂, hk₁.trans hk₂⟩
    · have hvn : m.norm (.blk b₂ 0 s) = .blk b₂ 0 s := rfl
      rw [hvn] at hpi
      cases hpi with
      | blk hb₂ _ hx =>
        obtain ⟨M₁, hx', h₁⟩ := h.expose' (hpl _ _ h) hx
        have hk₁ := memKeep_expose hx'
        obtain ⟨M₂, he', h₂, hk₂⟩ := ih h₁ (hb'.mono hk₁)
        refine ⟨M₂, .fragLive (by rw [hn]; exact isAlive_of_aliveB ha₂) (by rw [hn]; exact .amb hx') ?_, h₂, hk₁.trans hk₂⟩
        simpa using he'
    · exfalso
      exact (h.dead_up (s := s) hadj hd).1 hl
  | @fragDead m m₁ m₂ pv i bs hl hrd _ ih =>
    intro M bs h hb
    cases hb with
    | @cons o _ bs' _ ho hb' =>
    rcases ho with ⟨rfl, hnf⟩ | ⟨p, pv', k, rfl, he₁, hp⟩
    · exact absurd rfl (hnf pv i)
    cases he₁
    rcases h.norm_cases hp with hn | ⟨b₁, b₂, j, s, rfl, hadj, rfl, -, ⟨ha₂, -, hn⟩ | ⟨hd, hn⟩⟩
    · rw [← hn] at hl hrd
      obtain ⟨M₁, hrd', h₁⟩ := h.revealDead' (hpl _ _ h) hrd
      have hk₁ := memKeep_revealDead hrd'
      obtain ⟨M₂, he', h₂, hk₂⟩ := ih h₁ (hb'.mono hk₁)
      exact ⟨M₂, .fragDead (fun h' => hl ((h.livePtr _).mpr h')) hrd' he', h₂, hk₁.trans hk₂⟩
    · exact absurd ((h.isAlive b₂).mpr (isAlive_of_aliveB ha₂)) hl
    · obtain rfl := h.dead_up' hadj hd hrd
      obtain ⟨M₂, he', h₂, hk₂⟩ := ih h hb'
      rcases dead_low hadj with ⟨hl', v, hpi, -⟩ | ⟨hl', hrd'⟩
      · exact ⟨M₂, .fragLive (by rw [hn]; exact hl') (by rw [hn]; exact hpi) he', h₂, hk₂⟩
      · exact ⟨M₂, .fragDead (by rw [hn]; exact hl') (by rw [hn]; exact hrd') he', h₂, hk₂⟩
  | @other m m' o bs hnf _ ih =>
    intro M bs h hb
    cases hb with
    | @cons o' _ bs' _ ho hb' =>
    rcases ho with ⟨rfl, -⟩ | ⟨p', pv, k, -, he₁, -⟩
    · obtain ⟨M₂, he', h₂, hk₂⟩ := ih h hb'
      exact ⟨M₂, .other hnf he', h₂, hk₂⟩
    · exact absurd he₁ (hnf pv k)

theorem MRel.revealFrags' (hpl : PlIff K) {bsv : List AByte} {V' : Mem} (he : RevealFrags V bsv V') :
    ∀ {M bs}, MRel K M V → BytesRel K M bs bsv → ∃ M', RevealFrags M bs M' ∧ MRel K M' V' ∧ MemKeep M M' := by
  induction he with
  | nil => intro M bs h hb; cases hb; exact ⟨M, .nil, h, MemKeep.refl _⟩
  | @fragLive m m₁ m₂ pv i bs hl hpi _ ih =>
    intro M bs h hb
    cases hb with
    | @cons o _ bs' _ ho hb' =>
    rcases ho with ⟨rfl, hnf⟩ | ⟨p, pv', k, rfl, he₁, hp⟩
    · exact absurd rfl (hnf pv i)
    cases he₁
    rcases h.norm_cases hp with hn | ⟨b₁, b₂, j, s, rfl, hadj, rfl, -, ⟨ha₂, -, hn⟩ | ⟨hd, hn⟩⟩
    · rw [← hn] at hl hpi
      obtain ⟨M₁, hpi', h₁⟩ := h.revealPtr' (hpl _ _ h) hpi
      have hk₁ := memKeep_revealPtr hpi'
      obtain ⟨M₂, he', h₂, hk₂⟩ := ih h₁ (hb'.mono hk₁)
      exact ⟨M₂, .fragLive ((h.livePtr _).mp hl) hpi' he', h₂, hk₁.trans hk₂⟩
    · have hvn : m.norm (.blk b₂ 0 s) = .blk b₂ 0 s := rfl
      rw [hvn] at hpi
      cases hpi with
      | blk hx =>
        obtain ⟨M₁, hx', h₁⟩ := h.reveal' (hpl _ _ h) hx
        have hk₁ := memKeep_reveal hx'
        obtain ⟨M₂, he', h₂, hk₂⟩ := ih h₁ (hb'.mono hk₁)
        exact ⟨M₂, .fragLive (by rw [hn]; exact isAlive_of_aliveB ha₂) (by rw [hn]; exact .amb hx') he', h₂, hk₁.trans hk₂⟩
    · exact absurd hl (h.dead_up (s := s) hadj hd).1
  | @fragDead m m₁ m₂ pv i bs hl hrd _ ih =>
    intro M bs h hb
    cases hb with
    | @cons o _ bs' _ ho hb' =>
    rcases ho with ⟨rfl, hnf⟩ | ⟨p, pv', k, rfl, he₁, hp⟩
    · exact absurd rfl (hnf pv i)
    cases he₁
    rcases h.norm_cases hp with hn | ⟨b₁, b₂, j, s, rfl, hadj, rfl, -, ⟨ha₂, -, hn⟩ | ⟨hd, hn⟩⟩
    · rw [← hn] at hl hrd
      obtain ⟨M₁, hrd', h₁⟩ := h.revealDead' (hpl _ _ h) hrd
      have hk₁ := memKeep_revealDead hrd'
      obtain ⟨M₂, he', h₂, hk₂⟩ := ih h₁ (hb'.mono hk₁)
      exact ⟨M₂, .fragDead (fun h' => hl ((h.livePtr _).mpr h')) hrd' he', h₂, hk₁.trans hk₂⟩
    · exact absurd ((h.isAlive b₂).mpr (isAlive_of_aliveB ha₂)) hl
    · obtain rfl := h.dead_up' hadj hd hrd
      obtain ⟨M₂, he', h₂, hk₂⟩ := ih h hb'
      rcases dead_low hadj with ⟨hl', -, -, hpi⟩ | ⟨hl', hrd'⟩
      · exact ⟨M₂, .fragLive (by rw [hn]; exact hl') (by rw [hn]; exact hpi) he', h₂, hk₂⟩
      · exact ⟨M₂, .fragDead (by rw [hn]; exact hl') (by rw [hn]; exact hrd') he', h₂, hk₂⟩
  | @other m m' o bs hnf _ ih =>
    intro M bs h hb
    cases hb with
    | @cons o' _ bs' _ ho hb' =>
    rcases ho with ⟨rfl, -⟩ | ⟨p', pv, k, -, he₁, -⟩
    · obtain ⟨M₂, he', h₂, hk₂⟩ := ih h hb'
      exact ⟨M₂, .other hnf he', h₂, hk₂⟩
    · exact absurd he₁ (hnf pv k)

theorem MRel.intToPtr' (h : MRel K M V) {x : BitVec 64} {p : Ptr} (hi : IntToPtr V x p) : IntToPtr M x p := by
  cases hi with
  | none hn =>
    exact .none fun b blk a hc => by obtain ⟨cs, hc'⟩ := h.cand' hc; exact hn b _ a hc'
  | one hc hu =>
    obtain ⟨blk, hc', hs⟩ := h.cand hc
    exact .one hc' fun b' blk' a' hc₂ => by obtain ⟨cs, hc₀⟩ := h.cand' hc₂; exact hu b' _ a' hc₀
  | two hne hc₁ hc₂ he₁ he₂ =>
    obtain ⟨blk₁, hc₁', hs₁⟩ := h.cand hc₁
    obtain ⟨blk₂, hc₂', -⟩ := h.cand hc₂
    rw [h.ambNext]
    exact .two hne hc₁' hc₂' (by rw [hs₁]; exact he₁) he₂

theorem MRel.intToFunPtr' (h : MRel K M V) {x : BitVec 64} {p : Ptr} (hi : IntToFunPtr V x p) :
    IntToFunPtr M x p := by
  cases hi with
  | none hn => exact .none fun b hc => hn b (h.funCand.mpr hc)
  | one hc hu => exact .one (h.funCand.mp hc) fun b' hc' => hu b' (h.funCand.mpr hc')

end

end VerifiedCC.Logic.VCG
