/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbConv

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

/-! ### Inversions of `ERel` -/

theorem ERel.op_l {M : Mem} {n ty ks rv} (h : ERel K M (.op n ty ks) rv) :
    ∃ ksv, rv = .op n ty ksv ∧ ERels K M ks ksv := by
  cases h with
  | op _ _ hs => exact ⟨_, rfl, hs⟩

theorem ERel.op_r {M : Mem} {n ty ksv r} (h : ERel K M r (.op n ty ksv)) :
    ∃ ks, r = .op n ty ks ∧ ERels K M ks ksv := by
  cases h with
  | op _ _ hs => exact ⟨_, rfl, hs⟩

theorem ERel.loc_l {M : Mem} {p fp rv} (h : ERel K M (.loc p fp) rv) : ∃ pv, rv = .loc pv fp ∧ PRel K M p pv := by
  cases h with
  | loc _ hp => exact ⟨_, rfl, hp⟩

theorem ERel.loc_r {M : Mem} {pv fp r} (h : ERel K M r (.loc pv fp)) : ∃ p, r = .loc p fp ∧ PRel K M p pv := by
  cases h with
  | loc _ hp => exact ⟨_, rfl, hp⟩

theorem ERel.val_l {M : Mem} {v fp rv} (h : ERel K M (.val v fp) rv) :
    (∃ vv, rv = .val vv fp ∧ VRel K M v vv) ∨
      ∃ bs bsv, v = .agg bs ∧ rv = .val (.agg bsv) fp ∧ StoreBytes K M bs bsv := by
  cases h with
  | val _ hv => exact .inl ⟨_, rfl, hv⟩
  | held _ hs => exact .inr ⟨_, _, rfl, rfl, hs⟩

theorem ERel.val_r {M : Mem} {vv fp r} (h : ERel K M r (.val vv fp)) :
    (∃ v, r = .val v fp ∧ VRel K M v vv) ∨
      ∃ bs bsv, r = .val (.agg bs) fp ∧ vv = .agg bsv ∧ StoreBytes K M bs bsv := by
  cases h with
  | val _ hv => exact .inl ⟨_, rfl, hv⟩
  | held _ hs => exact .inr ⟨_, _, rfl, rfl, hs⟩

/-- A related value that is no aggregate. -/
theorem ERel.val_l' {M : Mem} {v fp rv} (h : ERel K M (.val v fp) rv) (hv : ∀ bs, v ≠ .agg bs) :
    ∃ vv, rv = .val vv fp ∧ VRel K M v vv := by
  rcases h.val_l with h | ⟨bs, -, rfl, -, -⟩
  · exact h
  · exact absurd rfl (hv bs)

theorem ERel.val_r' {M : Mem} {vv fp r} (h : ERel K M r (.val vv fp)) (hv : ∀ bs, vv ≠ .agg bs) :
    ∃ v, r = .val v fp ∧ VRel K M v vv := by
  rcases h.val_r with h | ⟨-, bsv, -, rfl, -⟩
  · exact h
  · exact absurd rfl (hv bsv)

theorem ERels.nil_l {M : Mem} {ksv} (h : ERels K M [] ksv) : ksv = [] := by cases h; rfl
theorem ERels.nil_r {M : Mem} {ks} (h : ERels K M ks []) : ks = [] := by cases h; rfl

theorem ERels.cons_l {M : Mem} {k ks ksv} (h : ERels K M (k :: ks) ksv) :
    ∃ kv ksv', ksv = kv :: ksv' ∧ ERel K M k kv ∧ ERels K M ks ksv' := by
  cases h with
  | cons h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩

theorem ERels.cons_r {M : Mem} {kv ks ksv} (h : ERels K M ks (kv :: ksv)) :
    ∃ k ks', ks = k :: ks' ∧ ERel K M k kv ∧ ERels K M ks' ksv := by
  cases h with
  | cons h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩

/-- A one-operand redex, real to view. -/
theorem ERel.op1_l {M : Mem} {n ty k rv} (h : ERel K M (.op n ty [k]) rv) :
    ∃ kv, rv = .op n ty [kv] ∧ ERel K M k kv := by
  obtain ⟨ksv, rfl, hs⟩ := h.op_l
  obtain ⟨kv, ksv', rfl, hk, hs'⟩ := hs.cons_l
  rw [hs'.nil_l]; exact ⟨kv, rfl, hk⟩

theorem ERel.op1_r {M : Mem} {n ty kv r} (h : ERel K M r (.op n ty [kv])) :
    ∃ k, r = .op n ty [k] ∧ ERel K M k kv := by
  obtain ⟨ks, rfl, hs⟩ := h.op_r
  obtain ⟨k, ks', rfl, hk, hs'⟩ := hs.cons_r
  rw [hs'.nil_r]; exact ⟨k, rfl, hk⟩

theorem ERel.op2_l {M : Mem} {n ty k₁ k₂ rv} (h : ERel K M (.op n ty [k₁, k₂]) rv) :
    ∃ kv₁ kv₂, rv = .op n ty [kv₁, kv₂] ∧ ERel K M k₁ kv₁ ∧ ERel K M k₂ kv₂ := by
  obtain ⟨ksv, rfl, hs⟩ := h.op_l
  obtain ⟨kv, ksv', rfl, hk, hs'⟩ := hs.cons_l
  obtain ⟨kv', ksv'', rfl, hk', hs''⟩ := hs'.cons_l
  rw [hs''.nil_l]; exact ⟨kv, kv', rfl, hk, hk'⟩

theorem ERel.op2_r {M : Mem} {n ty kv₁ kv₂ r} (h : ERel K M r (.op n ty [kv₁, kv₂])) :
    ∃ k₁ k₂, r = .op n ty [k₁, k₂] ∧ ERel K M k₁ kv₁ ∧ ERel K M k₂ kv₂ := by
  obtain ⟨ks, rfl, hs⟩ := h.op_r
  obtain ⟨k, ks', rfl, hk, hs'⟩ := hs.cons_r
  obtain ⟨k', ks'', rfl, hk', hs''⟩ := hs'.cons_r
  rw [hs''.nil_r]; exact ⟨k, k', rfl, hk, hk'⟩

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
  obtain ⟨kv, rfl, hk⟩ := hE.op1_l
  obtain ⟨vv, rfl, hv⟩ := hk.val_l' (fun _ e => by cases e)
  obtain ⟨pv, rfl, hp⟩ := hv.ptr_left
  exact ⟨_, _, .deref, hM, .loc fp hp, PKeep.refl _ _⟩

theorem RedProg.deref {e sb ty p fp m} : RedProg K X (.op (.deref e sb) ty [.val (.ptr p) fp]) m := by
  intro M r _ hE _
  obtain ⟨k, rfl, hk⟩ := hE.op1_r
  obtain ⟨v, rfl, hv⟩ := hk.val_r' (fun _ e => by cases e)
  obtain ⟨q, rfl, -⟩ := hv.ptr_right
  exact ⟨_, _, .deref⟩

theorem RedSim.addrOf {e ty p fp m} : RedSim K X (.op (.addrOf e) ty [.loc p fp]) m (.val (.ptr p) fp) m := by
  intro V rv hM hE _ _ _
  obtain ⟨kv, rfl, hk⟩ := hE.op1_l
  obtain ⟨pv, rfl, hp⟩ := hk.loc_l
  exact ⟨_, _, .addrOf, hM, .val fp (.inr ⟨p, pv, rfl, rfl, hp⟩), PKeep.refl _ _⟩

theorem RedProg.addrOf {e ty p fp m} : RedProg K X (.op (.addrOf e) ty [.loc p fp]) m := by
  intro M r _ hE _
  obtain ⟨k, rfl, hk⟩ := hE.op1_r
  obtain ⟨q, rfl, -⟩ := hk.loc_r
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
    (_hd : M.aliveB b₂ = false) {V' : Mem} (hr : RevealDead V (.blk b₂ 0 s) V') : V' = V := by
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

/-! ### Accesses of any width, real to view -/

section
variable {K : List Nat} {M V : Mem}

/-- `MRel.resolve` for any width: a `K` ambiguity's upper block is live
(`Adj`). -/
theorem MRel.resolve0 (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {p pv : Ptr}
    (hp : PRel K M p pv) {n al b' off' : Nat} (hr : M.Resolve (M.norm p) n al b' off') :
    V.Resolve (V.norm pv) n al b' off' := by
  rcases hp with ⟨rfl, hnk⟩ | ⟨b₁, b₂, i, s, rfl, hk, hadj, rfl⟩
  · cases p with
    | blk b off s => exact h.resolve_blk hpl hr
    | addr a => cases hr
    | amb b₁ b₂ i s =>
      by_cases hk : InK M K i
      · exact absurd hk (hnk _ _ _ _ rfl)
      · rw [h.norm_amb_eq (h.choice i hk)]
        generalize hq : M.norm (.amb b₁ b₂ i s) = q at hr
        cases q with
        | blk => exact h.resolve_blk hpl hr
        | addr => cases hr
        | amb => cases hr with
          | amb hb ha ho hn' hA =>
            obtain ⟨cs, hv, -⟩ := h.blocks_some hb
            exact .amb hv ha ho hn' ((aligned_iff hpl).mp hA)
  · obtain ⟨-, -, blk₂, -, -, h₂, -, -, -, -, hl₂, -⟩ := hadj
    have ha₂ : M.aliveB b₂ = true := by simp [Mem.aliveB, h₂, hl₂]
    rcases h.choiceK' hk with ⟨-, hmc | hmc⟩
    · simp only [Mem.norm, hmc, ha₂, ↓reduceIte] at hr
      split at hr
      · exact h.resolve_amb_up hpl hr
      · exact h.resolve_blk hpl hr
    · simp only [Mem.norm, hmc] at hr
      exact h.resolve_blk hpl hr

theorem MRel.load0 (hpl : PlIff K) (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) {c : Chunk} {al : Nat}
    {b off : Nat} {M' : Mem} {v : Val} (hl : Load M c al p b off M' v) :
    ∃ V' v', Load V c al pv b off V' v' ∧ MRel K M' V' ∧ VRel K M' v v' ∧ MemKeep M M' := by
  cases hl with
  | mk hr hb hd =>
    have hr' := h.resolve0 (hpl _ _ h) hp hr
    obtain ⟨cs, hv, hcs, hw⟩ := h.blocks_some hb
    have hk₁ := memKeep_commit M p true
    obtain ⟨V', v', hd', h', hvr, hk⟩ := (h.commit hp).decode hpl ((BlkRel.getBytes hcs off c.size).mono hk₁)
      (fun hcp => by rcases hcp with rfl | rfl <;> exact (hw off).mono hk₁) hd
    exact ⟨V', v', .mk hr' hv hd', h', hvr, hk₁.trans hk⟩

theorem MRel.store0 (hpl : PlIff K) (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) {v vv : Val}
    (hv : VRel K M v vv) {c : Chunk} {al : Nat} {b off : Nat} {M' : Mem}
    (hs : Store M c al p v b off M') : ∃ V', Store V c al pv vv b off V' ∧ MRel K M' V' ∧ MemKeep M M' := by
  cases hs with
  | @mk blk bs hr hb hwr he =>
    have hr' := h.resolve0 (hpl _ _ h) hp hr
    obtain ⟨cs, hvb, hcs, hw⟩ := h.blocks_some hb
    obtain ⟨bsv, he', hsb⟩ := hv.encode he
    have hk₁ := memKeep_commit M p true
    have h₁ := h.commit hp
    have hb₁ : (M.commit p true).blocks b = some blk := by rw [PtrTo.commit_blocks]; exact hb
    have hrel := BlkRel.setBytes (fun j => (hcs j).mono hk₁) (fun o => (hw o).mono hk₁) (off := off) (hsb.mono hk₁)
    exact ⟨_, .mk hr' hvb hwr he', h₁.update_blk hb₁ rfl rfl rfl rfl rfl hrel,
      hk₁.trans (MemKeep.update hb₁ rfl (fun _ => rfl) id (fun a o => ⟨a, o⟩))⟩

/-! ### Accesses, view to real -/

theorem MRel.decode' (hpl : PlIff K) (h : MRel K M V) {c : Chunk} {bs bsv : List AByte} {V' : Mem} {v' : Val}
    (hb : BytesRel K M bs bsv) (hw : c = .ptr ∨ c = .fnPtr → WholeRel K M bs bsv) (hd : Decode V c bsv V' v') :
    ∃ M' v, Decode M c bs M' v ∧ MRel K M' V' ∧ VRel K M' v v' ∧ MemKeep M M' := by
  have nf : ∀ {x : Val}, (∀ p, x ≠ .ptr p) → (∀ bs, x ≠ .mixed bs) → (∀ bs, x ≠ .agg bs) → NoFragVal x :=
    fun a b c => .of_ne a b c
  cases hd with
  | ptrWhole hwp =>
    rcases hw (.inl rfl) with ⟨-, hn⟩ | ⟨p, pv, h₁, h₂, hp⟩
    · rw [hn] at hwp; cases hwp
    · rw [hwp] at h₂; cases h₂
      exact ⟨M, _, .ptrWhole h₁, h, .inr ⟨p, _, rfl, rfl, hp⟩, MemKeep.refl _⟩
  | ptrInts hwp hr hi hp =>
    rcases hw (.inl rfl) with ⟨hn, -⟩ | ⟨p, pv, -, h₂, -⟩
    · obtain ⟨M₂, hr', h₂, hk⟩ := h.revealFrags' hpl hr hb
      refine ⟨M₂.bumpAmb, _, .ptrInts hn hr' (by rw [← h₂.intBytes (hb.mono hk)]; exact hi) (h₂.intToPtr' hp),
        h₂.bumpAmb, .inr ⟨_, _, rfl, rfl, .inl ⟨rfl, h₂.notK_intToPtr (h₂.intToPtr' hp)⟩⟩,
        hk.trans ⟨rfl, fun x blk hb => ⟨blk, hb, rfl, fun _ => rfl, id, fun a o => ⟨a, o⟩⟩⟩⟩
    · rw [hwp] at h₂; cases h₂
  | int he hi =>
    obtain ⟨M₂, he', h₂, hk⟩ := h.exposeFrags' hpl he hb
    exact ⟨M₂, _, .int he' (by rw [← h₂.intBytes (hb.mono hk)]; exact hi), h₂,
      .inl ⟨rfl, nf (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)⟩, hk⟩
  | bool he hi hv =>
    obtain ⟨M₂, he', h₂, hk⟩ := h.exposeFrags' hpl he hb
    exact ⟨M₂, _, .bool he' (by rw [← h₂.intBytes (hb.mono hk)]; exact hi) hv, h₂,
      .inl ⟨rfl, nf (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)⟩, hk⟩
  | @flt f _ _ _ he hi =>
    obtain ⟨M₂, he', h₂, hk⟩ := h.exposeFrags' hpl he hb
    exact ⟨M₂, _, .flt he' (by rw [← h₂.intBytes (hb.mono hk)]; exact hi), h₂,
      .inl ⟨rfl, nf (fun _ e => by cases f <;> simp [fltOfBytes] at e) (fun _ e => by cases f <;> simp [fltOfBytes] at e)
        (fun _ e => by cases f <;> simp [fltOfBytes] at e)⟩, hk⟩
  | @cplx f _ _ _ he hi =>
    obtain ⟨M₂, he', h₂, hk⟩ := h.exposeFrags' hpl he hb
    exact ⟨M₂, _, .cplx he' (by rw [← h₂.intBytes (hb.mono hk)]; exact hi), h₂,
      .inl ⟨rfl, nf (fun _ e => by cases f <;> simp [cplxOfBytes] at e) (fun _ e => by cases f <;> simp [cplxOfBytes] at e)
        (fun _ e => by cases f <;> simp [cplxOfBytes] at e)⟩, hk⟩
  | @indet _ _ m₂ hc₁ hc₂ he hi =>
    obtain ⟨M₂, he', h₂, hk⟩ := h.exposeFrags' hpl he hb
    refine ⟨M₂, _, .indet hc₁ hc₂ he' (by rw [← h₂.intBytes (hb.mono hk)]; exact hi), h₂, .inl ⟨?_, ?_⟩, hk⟩
    · rw [h₂.intABytes (hb.mono hk)]
    · split
      · exact nf (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)
      · exact .intABytes _ _
  | @ptrIndet _ m₂ hwp hr hi =>
    rcases hw (.inl rfl) with ⟨hn, -⟩ | ⟨p, pv, -, h₂, -⟩
    · obtain ⟨M₂, hr', h₂, hk⟩ := h.revealFrags' hpl hr hb
      refine ⟨M₂, _, .ptrIndet hn hr' (by rw [← h₂.intBytes (hb.mono hk)]; exact hi), h₂, .inl ⟨?_, ?_⟩, hk⟩
      · rw [h₂.intABytes (hb.mono hk)]
      · exact .intABytes _ _
    · rw [hwp] at h₂; cases h₂
  | fnWhole hwp =>
    rcases hw (.inr rfl) with ⟨-, hn⟩ | ⟨p, pv, h₁, h₂, hp⟩
    · rw [hn] at hwp; cases hwp
    · rw [hwp] at h₂; cases h₂
      exact ⟨M, _, .fnWhole h₁, h, .inr ⟨p, _, rfl, rfl, hp⟩, MemKeep.refl _⟩
  | fnInts hwp hr hi hp =>
    rcases hw (.inr rfl) with ⟨hn, -⟩ | ⟨p, pv, -, h₂, -⟩
    · obtain ⟨M₂, hr', h₂, hk⟩ := h.revealFrags' hpl hr hb
      refine ⟨M₂, _, .fnInts hn hr' (by rw [← h₂.intBytes (hb.mono hk)]; exact hi) (h₂.intToFunPtr' hp), h₂,
        .inr ⟨_, _, rfl, rfl, .inl ⟨rfl, ?_⟩⟩, hk⟩
      intro b₁ b₂ i s he; cases h₂.intToFunPtr' hp <;> cases he
    · rw [hwp] at h₂; cases h₂
  | @fnIndet _ m₂ hwp hr hi =>
    rcases hw (.inr rfl) with ⟨hn, -⟩ | ⟨p, pv, -, h₂, -⟩
    · obtain ⟨M₂, hr', h₂, hk⟩ := h.revealFrags' hpl hr hb
      refine ⟨M₂, _, .fnIndet hn hr' (by rw [← h₂.intBytes (hb.mono hk)]; exact hi), h₂, .inl ⟨?_, ?_⟩, hk⟩
      · rw [h₂.intABytes (hb.mono hk)]
      · exact .intABytes _ _
    · rw [hwp] at h₂; cases h₂

theorem MRel.load' (hpl : PlIff K) (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) {c : Chunk} {al : Nat}
    {b off : Nat} {V' : Mem} {v' : Val} (hl : Load V c al pv b off V' v') :
    ∃ M' v, Load M c al p b off M' v ∧ MRel K M' V' ∧ VRel K M' v v' ∧ MemKeep M M' := by
  cases hl with
  | mk hr hb hd =>
    have hr' := h.resolve' (hpl _ _ h) hp hr
    obtain ⟨blk, cs, hb', rfl, hcs, hw⟩ := h.blocks_some' hb
    have hk₁ := memKeep_commit M p true
    obtain ⟨M', v, hd', h', hvr, hk⟩ := (h.commit hp).decode' hpl ((BlkRel.getBytes hcs off c.size).mono hk₁)
      (fun hcp => by rcases hcp with rfl | rfl <;> exact (hw off).mono hk₁) hd
    exact ⟨M', v, .mk hr' hb' hd', h', hvr, hk₁.trans hk⟩

theorem VRel.encode' {c : Chunk} {v vv : Val} {bsv : List AByte} (hv : VRel K M v vv) (he : Mem.encode c vv = some bsv) :
    ∃ bs, Mem.encode c v = some bs ∧ StoreBytes K M bs bsv := by
  rcases hv with ⟨rfl, hn⟩ | ⟨p, pv, rfl, rfl, hp⟩
  · exact ⟨bsv, he, .inl ⟨rfl, encode_noFrag hn he⟩⟩
  · have hc : (c = .ptr ∨ c = .fnPtr) ∧ bsv = (List.range 8).map (fun i => .frag pv i) := by
      unfold Mem.encode at he; split at he <;> simp_all
    obtain ⟨hc | hc, rfl⟩ := hc <;> subst hc <;> exact ⟨_, rfl, .inr ⟨p, pv, hp, rfl, rfl⟩⟩

theorem MRel.store' (hpl : PlIff K) (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) {v vv : Val}
    (hv : VRel K M v vv) {c : Chunk} {al : Nat} {b off : Nat} {V' : Mem}
    (hs : Store V c al pv vv b off V') : ∃ M', Store M c al p v b off M' ∧ MRel K M' V' ∧ MemKeep M M' := by
  cases hs with
  | @mk blkv bsv hr hb hwr he =>
    have hr' := h.resolve' (hpl _ _ h) hp hr
    obtain ⟨blk, cs, hb', rfl, hcs, hw⟩ := h.blocks_some' hb
    obtain ⟨bs, he', hsb⟩ := hv.encode' he
    have hk₁ := memKeep_commit M p true
    have h₁ := h.commit hp
    have hb₁ : (M.commit p true).blocks b = some blk := by rw [PtrTo.commit_blocks]; exact hb'
    have hrel := BlkRel.setBytes (fun j => (hcs j).mono hk₁) (fun o => (hw o).mono hk₁) (off := off) (hsb.mono hk₁)
    exact ⟨_, .mk hr' hb' hwr he', h₁.update_blk hb₁ rfl rfl rfl rfl rfl hrel,
      hk₁.trans (MemKeep.update hb₁ rfl (fun _ => rfl) id (fun a o => ⟨a, o⟩))⟩

end

/-! ### Picks of indeterminate bytes -/

section
variable {K : List Nat} {M V : Mem}

theorem ByteRel.undef_iff {o ov : AByte} (h : ByteRel K M o ov) : o = .undef ↔ ov = .undef := by
  rcases h with ⟨rfl, -⟩ | ⟨p, pv, k, rfl, rfl, -⟩ <;> simp

/-- The contents `c` with the indeterminate bytes of `[off, off + xs.length)`
picked as `xs` (`PickAt`). -/
def fillAt (c : Nat → AByte) (off : Nat) (xs : List (BitVec 8)) : Nat → AByte := fun j =>
  if off ≤ j ∧ j < off + xs.length ∧ c j = .undef then .int (xs.getD (j - off) 0) else c j

theorem fillUndef_length : ∀ (bs : List AByte) (xs : List (BitVec 8)), xs.length = bs.length →
    (fillUndef bs xs).length = bs.length
  | [], [], _ => rfl
  | b :: bs, x :: xs, h => by
    have ih := fillUndef_length bs xs (by simpa using h)
    cases b <;> simp [fillUndef, ih]

theorem fillUndef_getD : ∀ (bs : List AByte) (xs : List (BitVec 8)), xs.length = bs.length →
    ∀ i, i < bs.length → (fillUndef bs xs).getD i .undef =
      if bs.getD i .undef = .undef then .int (xs.getD i 0) else bs.getD i .undef
  | [], [], _, i, hi => by simp at hi
  | b :: bs, x :: xs, h, i, hi => by
    have ih := fillUndef_getD bs xs (by simpa using h)
    cases i with
    | zero => cases b <;> simp [fillUndef]
    | succ i =>
      have hi' : i < bs.length := by simpa using hi
      have e := ih i hi'
      cases b <;> simp only [fillUndef, List.getD_cons_succ] <;> exact e

theorem setBytes_fill (B : Block) (off : Nat) (xs : List (BitVec 8)) :
    setBytes B off (fillUndef (getBytes B off xs.length) xs) = { B with contents := fillAt B.contents off xs } := by
  have hl : (getBytes B off xs.length).length = xs.length := by simp [getBytes]
  have hl' := fillUndef_length _ xs hl.symm
  simp only [setBytes]
  congr 1
  funext j
  simp only [fillAt, hl', hl]
  by_cases hj : off ≤ j ∧ j < off + xs.length
  · rw [ite_eq_left hj, fillUndef_getD _ xs hl.symm _ (by rw [hl]; omega)]
    have e : (getBytes B off xs.length).getD (j - off) .undef = B.contents j := by
      simp only [getBytes, List.getD_eq_getElem?_getD]
      rw [List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some]
      congr 1; omega
    rw [e]
    by_cases hu : B.contents j = .undef
    · simp [hu, hj]
    · simp [hu]
  · rw [ite_eq_right hj, ite_eq_right (fun h' => hj ⟨h'.1, h'.2.1⟩)]

/-- A pick changes only indeterminate bytes, to integer bytes. -/
theorem fillAt_cases (c : Nat → AByte) (off : Nat) (xs : List (BitVec 8)) (j : Nat) :
    fillAt c off xs j = c j ∨ (c j = .undef ∧ ∃ x, fillAt c off xs j = .int x) := by
  unfold fillAt
  split
  · rename_i h; exact .inr ⟨h.2.2, _, rfl⟩
  · exact .inl rfl

theorem frags_get {c : Nat → AByte} {o : Nat} {q : Ptr}
    (h : (List.range 8).map (fun i => c (o + i)) = (List.range 8).map (fun i => (.frag q i : AByte))) {i : Nat}
    (hi : i < 8) : c (o + i) = .frag q i := by
  have e := congrArg (fun l => l[i]?) h
  simpa [List.getElem?_map, List.getElem?_range hi] using e

/-- A change of indeterminate bytes to integer bytes reads alike as a
whole pointer. -/
theorem wholePtr_fill {c c' : Nat → AByte} (hc : ∀ j, c' j = c j ∨ (c j = .undef ∧ ∃ x, c' j = .int x))
    (o : Nat) : wholePtr ((List.range 8).map (fun i => c' (o + i))) = wholePtr ((List.range 8).map (fun i => c (o + i))) := by
  cases e : wholePtr ((List.range 8).map (fun i => c (o + i))) with
  | some q =>
    have hq := wholePtr_some e
    have : (List.range 8).map (fun i => c' (o + i)) = (List.range 8).map (fun i => c (o + i)) := by
      apply List.map_congr_left
      intro i hi
      have hf := frags_get hq (List.mem_range.mp hi)
      rcases hc (o + i) with e' | ⟨e', -⟩
      · exact e'
      · rw [hf] at e'; cases e'
    rw [this, e]
  | none =>
    cases e' : wholePtr ((List.range 8).map (fun i => c' (o + i))) with
    | none => rfl
    | some q =>
      have hq := wholePtr_some e'
      have : (List.range 8).map (fun i => c (o + i)) = (List.range 8).map (fun i => c' (o + i)) := by
        apply List.map_congr_left
        intro i hi
        have hf := frags_get hq (List.mem_range.mp hi)
        rcases hc (o + i) with e'' | ⟨-, x, e''⟩
        · exact e''.symm
        · rw [hf] at e''; cases e''
      rw [this, e'] at e; cases e

theorem WholeRel.congr {bs bs' bsv bsv' : List AByte} (e₁ : wholePtr bs' = wholePtr bs) (e₂ : wholePtr bsv' = wholePtr bsv)
    (h : WholeRel K M bs bsv) : WholeRel K M bs' bsv' := by
  rcases h with ⟨h₁, h₂⟩ | ⟨p, pv, h₁, h₂, hp⟩
  · exact .inl ⟨e₁.trans h₁, e₂.trans h₂⟩
  · exact .inr ⟨p, pv, e₁.trans h₁, e₂.trans h₂, hp⟩

/-- **A pick made alike keeps blocks related.** -/
theorem BlkRel.fill {B : Block} {cs : Nat → AByte} (hcs : ∀ j, ByteRel K M (B.contents j) (cs j))
    (hw : ∀ o, WholeRel K M (Mem.getBytes B o 8) (Mem.getBytes { B with contents := cs } o 8)) (off : Nat)
    (xs : List (BitVec 8)) :
    BlkRel K M { B with contents := fillAt B.contents off xs } { B with contents := fillAt cs off xs } := by
  refine ⟨fillAt cs off xs, rfl, fun j => ?_, fun o => ?_⟩
  · have hu := (hcs j).undef_iff
    simp only [fillAt]
    by_cases hj : off ≤ j ∧ j < off + xs.length ∧ B.contents j = .undef
    · rw [ite_eq_left hj, ite_eq_left ⟨hj.1, hj.2.1, hu.mp hj.2.2⟩]
      exact .inl ⟨rfl, fun p k e => by cases e⟩
    · rw [ite_eq_right hj, ite_eq_right (fun h' => hj ⟨h'.1, h'.2.1, hu.mpr h'.2.2⟩)]
      exact hcs j
  · exact (hw o).congr (wholePtr_fill (fillAt_cases _ off xs) o) (wholePtr_fill (fillAt_cases _ off xs) o)

theorem MRel.pickAt (h : MRel K M V) {b off : Nat} {xs : List (BitVec 8)} {M₀ : Mem} (hp : PickAt M b off xs M₀) :
    ∃ V₀, PickAt V b off xs V₀ ∧ MRel K M₀ V₀ ∧ MemKeep M M₀ := by
  cases hp with
  | @mk blk hb ha hr hu =>
    obtain ⟨cs, hv, hcs, hw⟩ := h.blocks_some hb
    obtain ⟨i, hi, hiu⟩ := hu
    refine ⟨_, .mk hv ha hr ⟨i, hi, ((hcs _).undef_iff).mp hiu⟩, ?_, ?_⟩
    · rw [setBytes_fill, setBytes_fill]
      exact h.update_blk hb rfl rfl rfl rfl rfl (BlkRel.fill hcs hw off xs)
    · rw [setBytes_fill]
      exact MemKeep.update hb rfl (fun _ => rfl) id (fun a o => ⟨a, o⟩)

theorem MRel.pickAt' (h : MRel K M V) {b off : Nat} {xs : List (BitVec 8)} {V₀ : Mem} (hp : PickAt V b off xs V₀) :
    ∃ M₀, PickAt M b off xs M₀ ∧ MRel K M₀ V₀ ∧ MemKeep M M₀ := by
  cases hp with
  | mk hb ha hr hu =>
    obtain ⟨blk, cs, hb', rfl, hcs, hw⟩ := h.blocks_some' hb
    obtain ⟨i, hi, hiu⟩ := hu
    refine ⟨_, .mk hb' ha hr ⟨i, hi, ((hcs _).undef_iff).mpr hiu⟩, ?_, ?_⟩
    · rw [setBytes_fill, setBytes_fill]
      exact h.update_blk hb' rfl rfl rfl rfl rfl (BlkRel.fill hcs hw off xs)
    · rw [setBytes_fill]
      exact MemKeep.update hb' rfl (fun _ => rfl) id (fun a o => ⟨a, o⟩)

end

/-! ### Scalar reads (`LoadChar`, `LoadV`) -/

section
variable {K : List Nat} {M V : Mem}

/-- A character read of an indeterminate byte changes memory only by its
commit. -/
theorem load_undef1 {m m' : Mem} {s : Bool} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (hl : Load m (.int 1 s) al p b off m' v) {blk : Block} (hb : m.blocks b = some blk)
    (hu : blk.contents off = .undef) : m' = m.commit p true := by
  cases hl with
  | mk hr hb' hd =>
    rw [hb] at hb'; cases hb'
    have e : getBytes blk off (Chunk.int 1 s).size = [.undef] := by simp [getBytes, Chunk.size, hu]
    rw [e] at hd
    cases hd with
    | int he _ =>
      cases he with
      | other _ hn => cases hn; rfl
    | indet _ _ he _ =>
      cases he with
      | other _ hn => cases hn; rfl

theorem MRel.loadChar (hpl : PlIff K) (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) {s : Bool} {al : Nat}
    {b off : Nat} {M' : Mem} {v : Val} (hl : LoadChar M s al p b off M' v) :
    ∃ V' v', LoadChar V s al pv b off V' v' ∧ MRel K M' V' ∧ VRel K M' v v' ∧ MemKeep M M' := by
  cases hl with
  | load hl hv =>
    obtain ⟨V', v', hl', h', hvr, hk⟩ := h.load0 hpl hp hl
    refine ⟨V', v', .load hl' ?_, h', hvr, hk⟩
    rintro rfl; exact hv (hvr.eq_of_right (fun _ e => by cases e))
  | regLike hl hb hrl =>
    obtain ⟨V', v', hl', h', hvr, hk⟩ := h.load0 hpl hp hl
    obtain rfl := hvr.eq_of_left (fun _ e => by cases e)
    obtain ⟨cs, hv, -⟩ := h.blocks_some hb
    exact ⟨_, _, .regLike hl' hv hrl, h', hvr, hk⟩
  | undef hl hb hne =>
    obtain ⟨V', v', hl', h', hvr, hk⟩ := h.load0 hpl hp hl
    obtain rfl := hvr.eq_of_left (fun _ e => by cases e)
    obtain ⟨cs, hv, hcs, -⟩ := h.blocks_some hb
    exact ⟨_, _, .undef hl' hv (fun e => hne (((hcs _).undef_iff).mpr e)), h', hvr, hk⟩
  | @pick blk _ x hl hb hrl hu =>
    obtain ⟨V', v', hl', -, hvr, -⟩ := h.load0 hpl hp hl
    obtain rfl := hvr.eq_of_left (fun _ e => by cases e)
    obtain ⟨cs, hv, hcs, hw⟩ := h.blocks_some hb
    have hu' : cs off = .undef := ((hcs off).undef_iff).mp hu
    have e₁ := load_undef1 hl hb hu
    have e₂ := load_undef1 hl' hv hu'
    subst e₁ e₂
    have hk₁ := memKeep_commit M p true
    have hb₁ : (M.commit p true).blocks b = some blk := by rw [PtrTo.commit_blocks]; exact hb
    refine ⟨_, _, .pick (x := x) hl' hv hrl hu', ?_, VRel.int _ _ _, ?_⟩
    · exact (h.commit hp).update_blk hb₁ rfl rfl rfl rfl rfl
        (BlkRel.setBytes (fun j => (hcs j).mono hk₁) (fun o => (hw o).mono hk₁) (.inl ⟨rfl, by simp⟩))
    · exact hk₁.trans (MemKeep.update hb₁ rfl (fun _ => rfl) id (fun a o => ⟨a, o⟩))

theorem MRel.loadChar' (hpl : PlIff K) (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) {s : Bool} {al : Nat}
    {b off : Nat} {V' : Mem} {v' : Val} (hl : LoadChar V s al pv b off V' v') :
    ∃ M' v, LoadChar M s al p b off M' v ∧ MRel K M' V' ∧ VRel K M' v v' ∧ MemKeep M M' := by
  cases hl with
  | load hl hv =>
    obtain ⟨M', v, hl', h', hvr, hk⟩ := h.load' hpl hp hl
    refine ⟨M', v, .load hl' ?_, h', hvr, hk⟩
    rintro rfl; exact hv (hvr.eq_of_left (fun _ e => by cases e))
  | regLike hl hb hrl =>
    obtain ⟨M', v, hl', h', hvr, hk⟩ := h.load' hpl hp hl
    obtain rfl := hvr.eq_of_right (fun _ e => by cases e)
    obtain ⟨blk, cs, hb', rfl, -⟩ := h.blocks_some' hb
    exact ⟨_, _, .regLike hl' hb' hrl, h', hvr, hk⟩
  | undef hl hb hne =>
    obtain ⟨M', v, hl', h', hvr, hk⟩ := h.load' hpl hp hl
    obtain rfl := hvr.eq_of_right (fun _ e => by cases e)
    obtain ⟨blk, cs, hb', rfl, hcs, -⟩ := h.blocks_some' hb
    exact ⟨_, _, .undef hl' hb' (fun e => hne (((hcs _).undef_iff).mp e)), h', hvr, hk⟩
  | @pick blkv _ x hl hb hrl hu =>
    obtain ⟨M', v, hl', -, hvr, -⟩ := h.load' hpl hp hl
    obtain rfl := hvr.eq_of_right (fun _ e => by cases e)
    obtain ⟨blk, cs, hb', rfl, hcs, hw⟩ := h.blocks_some' hb
    have hu' : blk.contents off = .undef := ((hcs off).undef_iff).mpr hu
    have e₁ := load_undef1 hl' hb' hu'
    have e₂ := load_undef1 hl hb hu
    subst e₁ e₂
    have hk₁ := memKeep_commit M p true
    have hb₁ : (M.commit p true).blocks b = some blk := by rw [PtrTo.commit_blocks]; exact hb'
    refine ⟨_, _, .pick (x := x) hl' hb' hrl hu', ?_, VRel.int _ _ _, ?_⟩
    · exact (h.commit hp).update_blk hb₁ rfl rfl rfl rfl rfl
        (BlkRel.setBytes (fun j => (hcs j).mono hk₁) (fun o => (hw o).mono hk₁) (.inl ⟨rfl, by simp⟩))
    · exact hk₁.trans (MemKeep.update hb₁ rfl (fun _ => rfl) id (fun a o => ⟨a, o⟩))

theorem VRel.indet_iff {v vv : Val} (h : VRel K M v vv) : v.Indet ↔ vv.Indet := by
  rcases h with ⟨rfl, -⟩ | ⟨p, pv, rfl, rfl, -⟩
  · exact Iff.rfl
  · exact ⟨fun h => h.elim, fun h => h.elim⟩

/-- **A scalar read through related pointers, made alike in the view.** -/
theorem MRel.loadV (hpl : PlIff K) (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) {c : Chunk} {al : Nat}
    {b off : Nat} {M' : Mem} {v : Val} (hl : LoadV M c al p b off M' v) :
    ∃ V' v', LoadV V c al pv b off V' v' ∧ MRel K M' V' ∧ VRel K M' v v' ∧ MemKeep M M' := by
  cases hl with
  | char hl =>
    obtain ⟨V', v', hl', h', hvr, hk⟩ := h.loadChar hpl hp hl
    exact ⟨V', v', .char hl', h', hvr, hk⟩
  | wide hw hl₁ hlen hpk hl₂ =>
    obtain ⟨V₁, v₁', hl₁', -, -, -⟩ := h.load0 hpl hp hl₁
    obtain ⟨V₀, hpk', h₀, hk₀⟩ := h.pickAt hpk
    obtain ⟨V', v', hl₂', h', hvr, hk⟩ := h₀.load0 hpl (hp.mono hk₀) hl₂
    exact ⟨V', v', .wide hw hl₁' hlen hpk' hl₂', h', hvr, hk₀.trans hk⟩
  | other hc hl hcond =>
    obtain ⟨V', v', hl', h', hvr, hk⟩ := h.load0 hpl hp hl
    refine ⟨V', v', .other hc hl' (fun hw hi => ?_), h', hvr, hk⟩
    obtain ⟨blk, hb, hor⟩ := hcond hw (hvr.indet_iff.mpr hi)
    obtain ⟨cs, hv, hcs, -⟩ := h.blocks_some hb
    refine ⟨_, hv, ?_⟩
    rcases hor with hr | hn
    · exact .inl hr
    · exact .inr fun i hi e => hn i hi (((hcs _).undef_iff).mpr e)

/-- **A scalar read in the view has a real one**, related. -/
theorem MRel.loadV' (hpl : PlIff K) (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) {c : Chunk} {al : Nat}
    {b off : Nat} {V' : Mem} {v' : Val} (hl : LoadV V c al pv b off V' v') :
    ∃ M' v, LoadV M c al p b off M' v ∧ MRel K M' V' ∧ VRel K M' v v' ∧ MemKeep M M' := by
  cases hl with
  | char hl =>
    obtain ⟨M', v, hl', h', hvr, hk⟩ := h.loadChar' hpl hp hl
    exact ⟨M', v, .char hl', h', hvr, hk⟩
  | wide hw hl₁ hlen hpk hl₂ =>
    obtain ⟨M₁, v₁, hl₁', -, -, -⟩ := h.load' hpl hp hl₁
    obtain ⟨M₀, hpk', h₀, hk₀⟩ := h.pickAt' hpk
    obtain ⟨M', v, hl₂', h', hvr, hk⟩ := h₀.load' hpl (hp.mono hk₀) hl₂
    exact ⟨M', v, .wide hw hl₁' hlen hpk' hl₂', h', hvr, hk₀.trans hk⟩
  | other hc hl hcond =>
    obtain ⟨M', v, hl', h', hvr, hk⟩ := h.load' hpl hp hl
    refine ⟨M', v, .other hc hl' (fun hw hi => ?_), h', hvr, hk⟩
    obtain ⟨blkv, hb, hor⟩ := hcond hw (hvr.indet_iff.mp hi)
    obtain ⟨blk, cs, hb', rfl, hcs, -⟩ := h.blocks_some' hb
    refine ⟨_, hb', ?_⟩
    rcases hor with hr | hn
    · exact .inl hr
    · exact .inr fun i hi e => hn i hi (((hcs _).undef_iff).mp e)

/-! ### What a touch reads of a block -/

theorem MRel.memberRepr_eq (h : MRel K M V) (b off : Nat) (e : Ast.Expr) : MemberRepr V b off e = MemberRepr M b off e := by
  rcases h.blocks b with ⟨h₁, h₂⟩ | ⟨blk, blkv, h₁, h₂, cs, rfl, -⟩ <;> simp [MemberRepr, h₁, h₂]

theorem MRel.touchKindAt_eq (h : MRel K M V) (b off : Nat) (c : Chunk) (e : Ast.Expr) :
    touchKindAt V b off c e = touchKindAt M b off c e := by
  rcases h.blocks b with ⟨h₁, h₂⟩ | ⟨blk, blkv, h₁, h₂, cs, rfl, -⟩ <;> simp [touchKindAt, SharedBytes, h₁, h₂]

end


/-! ### The obligation without its undefined-behaviour premise -/

/-- `RedSim` without the premise that the view has no undefined
behaviour: what the rules below prove, so that a rule stepping by
another (`Red.defer`, `Red.compoundHeld`) can use them. -/
def RedSimC (K : List Nat) (X : Ctx) (r : RExpr) (M : Mem) (r' : RExpr) (M' : Mem) : Prop :=
  ∀ V rv, MRel K M V → ERel K M r rv → rfragOK r = true →
    (RedInSlice X.L.target (X.L.enums X.act.unit) rv → ∃ rv₀ V₀, Red X rv V rv₀ V₀) →
    ∃ rv' V', Red X rv V rv' V' ∧ MRel K M' V' ∧ ERel K M' r' rv' ∧ PKeep K M M'

theorem RedSimC.sim {K : List Nat} {X : Ctx} {r : RExpr} {M : Mem} {r' : RExpr} {M' : Mem}
    (h : RedSimC K X r M r' M') : RedSim K X r M r' M' :=
  fun V rv hM hE hf _ hs => h V rv hM hE hf hs

/-- `RedProg`, with a real step to a value: what a step under a held
read (`Red.compoundHeld`) needs of the step it makes. -/
def RedProgV (K : List Nat) (X : Ctx) (rv : RExpr) (V : Mem) : Prop :=
  ∀ M r, MRel K M V → ERel K M r rv → rfragOK r = true → ∃ v fp M', Red X r M (.val v fp) M'

theorem RedProgV.prog {K : List Nat} {X : Ctx} {rv : RExpr} {V : Mem} (h : RedProgV K X rv V) : RedProg K X rv V :=
  fun M r hM hE hf => let ⟨_, _, _, hs⟩ := h M r hM hE hf; ⟨_, _, hs⟩

/-! ### Loads, assignments and `++`/`--` of integers -/

section
variable {K : List Nat} {X : Ctx}

theorem store_agg {m : Mem} {c : Chunk} {al : Nat} {p : Ptr} {bs : List AByte} {b off : Nat} {m' : Mem}
    (h : Store m c al p (.agg bs) b off m') : False := by
  cases h with
  | mk _ _ _ he => cases c <;> simp [Mem.encode] at he

theorem nullVal_ptr {p : Ptr} (h : NullVal (.ptr p)) : p = .addr 0 := by
  unfold NullVal at h
  split at h
  · rename_i heq; cases heq
  · rename_i heq; cases heq; rfl
  · exact h.elim

theorem VRel.null_l {M : Mem} {v vv : Val} (h : VRel K M v vv) (hn : NullVal v) : vv = v := by
  rcases h with ⟨rfl, -⟩ | ⟨p, pv, rfl, rfl, hp⟩
  · rfl
  · have : p = .addr 0 := nullVal_ptr hn
    subst this
    rcases hp with ⟨rfl, -⟩ | ⟨_, _, _, _, e, -⟩
    · rfl
    · cases e

theorem VRel.null_r {M : Mem} {v vv : Val} (h : VRel K M v vv) (hn : NullVal vv) : v = vv := by
  rcases h with ⟨rfl, -⟩ | ⟨p, pv, rfl, rfl, hp⟩
  · rfl
  · have : pv = .addr 0 := nullVal_ptr hn
    subst this
    rcases hp with ⟨rfl, -⟩ | ⟨_, _, _, _, -, -, -, e⟩
    · rfl
    · cases e

theorem NullVal.not_agg {bs : List AByte} (h : NullVal (.agg bs)) : False := by simp [NullVal] at h

theorem RedSim.load {e cst fe ty p fp m c al b off m' v rp} (h₁ : e.ty.quals.volatile = false)
    (h₂ : accessOf X.L.target (X.L.enums X.act.unit) e.ty = some (c, al)) (h₃ : m.LoadV c al p b off m' v)
    (h₄ : ¬ WriteClash fp ⟨false, b, off, c.size, false, false, MemberRepr m b off e, touchKindAt m b off c e⟩) :
    RedSim K X (.op (.conv .lvalue e cst fe rp) ty [.loc p fp]) m
      (.val v (fp ++ [⟨false, b, off, c.size, false, false, MemberRepr m b off e, touchKindAt m b off c e⟩])) m' := by
  intro V rv hM hE _ _ _
  obtain ⟨kv, rfl, hk⟩ := hE.op1_l
  obtain ⟨pv, rfl, hp⟩ := hk.loc_l
  obtain ⟨V', v', hl', h', hvr, hk'⟩ := hM.loadV (plIff K) hp h₃
  have e₁ := hM.memberRepr_eq b off e
  have e₂ := hM.touchKindAt_eq b off c e
  refine ⟨_, _, .load h₁ h₂ hl' ?_, h', ?_, hk'.pkeep⟩
  · rw [e₁, e₂]; exact h₄
  · rw [e₁, e₂]; exact .val _ hvr

theorem RedProg.load {e cst fe ty p fp m c al b off m' v rp} (h₁ : e.ty.quals.volatile = false)
    (h₂ : accessOf X.L.target (X.L.enums X.act.unit) e.ty = some (c, al)) (h₃ : m.LoadV c al p b off m' v)
    (h₄ : ¬ WriteClash fp ⟨false, b, off, c.size, false, false, MemberRepr m b off e, touchKindAt m b off c e⟩) :
    RedProg K X (.op (.conv .lvalue e cst fe rp) ty [.loc p fp]) m := by
  intro M r₀ hM hE _
  obtain ⟨k, rfl, hk⟩ := hE.op1_r
  obtain ⟨q, rfl, hq⟩ := hk.loc_r
  obtain ⟨M', u, hl, -⟩ := hM.loadV' (plIff K) hq h₃
  have e₁ := hM.memberRepr_eq b off e
  have e₂ := hM.touchKindAt_eq b off c e
  exact ⟨_, _, .load h₁ h₂ hl (by rw [← e₁, ← e₂]; exact h₄)⟩

theorem RedSim.loadNullptr {e cst fe ty p fp m b off m' rp} (h₁ : e.ty.quals.volatile = false)
    (h₂ : e.ty.ty = .nullptr)
    (h₃ : m.Load (.int X.L.target.pointer.size false) X.L.target.pointer.align p b off m' (.int 0))
    (h₄ : ¬ WriteClash fp ⟨false, b, off, X.L.target.pointer.size, false, false, MemberRepr m b off e,
      touchKindAt m b off (.int X.L.target.pointer.size false) e⟩) :
    RedSim K X (.op (.conv .lvalue e cst fe rp) ty [.loc p fp]) m
      (.val (.int 0) (fp ++ [⟨false, b, off, X.L.target.pointer.size, false, false, MemberRepr m b off e,
        touchKindAt m b off (.int X.L.target.pointer.size false) e⟩])) m' := by
  intro V rv hM hE _ _ _
  obtain ⟨kv, rfl, hk⟩ := hE.op1_l
  obtain ⟨pv, rfl, hp⟩ := hk.loc_l
  obtain ⟨V', v', hl', h', hvr, hk'⟩ := hM.load0 (plIff K) hp h₃
  obtain rfl := hvr.eq_of_left (fun _ e => by cases e)
  have e₁ := hM.memberRepr_eq b off e
  have e₂ := hM.touchKindAt_eq b off (.int X.L.target.pointer.size false) e
  refine ⟨_, _, .loadNullptr h₁ h₂ hl' ?_, h', ?_, hk'.pkeep⟩
  · rw [e₁, e₂]; exact h₄
  · rw [e₁, e₂]; exact .val _ hvr

theorem RedProg.loadNullptr {e cst fe ty p fp m b off m' rp} (h₁ : e.ty.quals.volatile = false)
    (h₂ : e.ty.ty = .nullptr)
    (h₃ : m.Load (.int X.L.target.pointer.size false) X.L.target.pointer.align p b off m' (.int 0))
    (h₄ : ¬ WriteClash fp ⟨false, b, off, X.L.target.pointer.size, false, false, MemberRepr m b off e,
      touchKindAt m b off (.int X.L.target.pointer.size false) e⟩) :
    RedProg K X (.op (.conv .lvalue e cst fe rp) ty [.loc p fp]) m := by
  intro M r₀ hM hE _
  obtain ⟨k, rfl, hk⟩ := hE.op1_r
  obtain ⟨q, rfl, hq⟩ := hk.loc_r
  obtain ⟨M', u, hl, -, hvr, -⟩ := hM.load' (plIff K) hq h₃
  obtain rfl := hvr.eq_of_right (fun _ e => by cases e)
  have e₁ := hM.memberRepr_eq b off e
  have e₂ := hM.touchKindAt_eq b off (.int X.L.target.pointer.size false) e
  exact ⟨_, _, .loadNullptr h₁ h₂ hl (by rw [← e₁, ← e₂]; exact h₄)⟩

theorem RedSimC.assign {l r ty p v f₁ f₂ m c al b off m'} (h₁ : l.ty.quals.volatile = false)
    (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al)) (h₃ : NoConflict [f₁, f₂])
    (h₄ : m.Store c al p v b off m')
    (h₅ : ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩) :
    RedSimC K X (.op (.assign l r) ty [.loc p f₁, .val v f₂]) m
      (.val v (f₁ ++ f₂ ++ [⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩])) m' := by
  intro V rv hM hE _ _
  obtain ⟨kv₁, kv₂, rfl, hk₁, hk₂⟩ := hE.op2_l
  obtain ⟨pv, rfl, hp⟩ := hk₁.loc_l
  rcases hk₂.val_l with ⟨vv, rfl, hv⟩ | ⟨bs, -, rfl, -, -⟩
  · obtain ⟨V', hs', h', hk⟩ := hM.store0 (plIff K) hp hv h₄
    have e₁ := hM.memberRepr_eq b off l
    have e₂ := hM.touchKindAt_eq b off c l
    refine ⟨_, _, .assign h₁ h₂ h₃ hs' ?_, h', ?_, hk.pkeep⟩
    · rw [e₁, e₂]; exact h₅
    · rw [e₁, e₂]; exact .val _ (hv.mono hk)
  · exact (store_agg h₄).elim

theorem RedProg.assign {l r ty p v f₁ f₂ m c al b off m'} (h₁ : l.ty.quals.volatile = false)
    (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al)) (h₃ : NoConflict [f₁, f₂])
    (h₄ : m.Store c al p v b off m')
    (h₅ : ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩) :
    RedProg K X (.op (.assign l r) ty [.loc p f₁, .val v f₂]) m := by
  intro M r₀ hM hE _
  obtain ⟨k₁, k₂, rfl, hk₁, hk₂⟩ := hE.op2_r
  obtain ⟨q, rfl, hq⟩ := hk₁.loc_r
  rcases hk₂.val_r with ⟨u, rfl, hu⟩ | ⟨-, bsv, -, rfl, -⟩
  · obtain ⟨M', hs, -, -⟩ := hM.store' (plIff K) hq hu h₄
    have e₁ := hM.memberRepr_eq b off l
    have e₂ := hM.touchKindAt_eq b off c l
    exact ⟨_, _, .assign h₁ h₂ h₃ hs (by rw [← e₁, ← e₂]; exact h₅)⟩
  · exact (store_agg h₄).elim

theorem RedSimC.assignNullptr {l r ty p v f₁ f₂ m b off m'} (h₁ : l.ty.quals.volatile = false)
    (h₂ : l.ty.ty = .nullptr) (h₃ : NullVal v) (h₄ : NoConflict [f₁, f₂])
    (h₅ : m.Store .ptr X.L.target.pointer.align p (.ptr (.addr 0)) b off m')
    (h₆ : ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, Chunk.ptr.size, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩) :
    RedSimC K X (.op (.assign l r) ty [.loc p f₁, .val v f₂]) m
      (.val (.int 0) (f₁ ++ f₂ ++ [⟨true, b, off, Chunk.ptr.size, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩])) m' := by
  intro V rv hM hE _ _
  obtain ⟨kv₁, kv₂, rfl, hk₁, hk₂⟩ := hE.op2_l
  obtain ⟨pv, rfl, hp⟩ := hk₁.loc_l
  rcases hk₂.val_l with ⟨vv, rfl, hv⟩ | ⟨bs, -, rfl, -, -⟩
  · obtain rfl := hv.null_l h₃
    obtain ⟨V', hs', h', hk⟩ := hM.store0 (plIff K) hp (.inr ⟨_, _, rfl, rfl, .inl ⟨rfl, notK_addr 0⟩⟩) h₅
    have e₁ := hM.memberRepr_eq b off l
    have e₂ := hM.touchKindAt_eq b off .ptr l
    refine ⟨_, _, .assignNullptr h₁ h₂ h₃ h₄ hs' ?_, h', ?_, hk.pkeep⟩
    · rw [e₁, e₂]; exact h₆
    · rw [e₁, e₂]; exact .val _ (VRel.int _ _ _)
  · exact (show False from h₃).elim

theorem RedProg.assignNullptr {l r ty p v f₁ f₂ m b off m'} (h₁ : l.ty.quals.volatile = false)
    (h₂ : l.ty.ty = .nullptr) (h₃ : NullVal v) (h₄ : NoConflict [f₁, f₂])
    (h₅ : m.Store .ptr X.L.target.pointer.align p (.ptr (.addr 0)) b off m')
    (h₆ : ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, Chunk.ptr.size, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩) :
    RedProg K X (.op (.assign l r) ty [.loc p f₁, .val v f₂]) m := by
  intro M r₀ hM hE _
  obtain ⟨k₁, k₂, rfl, hk₁, hk₂⟩ := hE.op2_r
  obtain ⟨q, rfl, hq⟩ := hk₁.loc_r
  rcases hk₂.val_r with ⟨u, rfl, hu⟩ | ⟨-, bsv, -, rfl, -⟩
  · obtain rfl := hu.null_r h₃
    obtain ⟨M', hs, -, -⟩ := hM.store' (plIff K) hq (.inr ⟨_, _, rfl, rfl, .inl ⟨rfl, notK_addr 0⟩⟩) h₅
    have e₁ := hM.memberRepr_eq b off l
    have e₂ := hM.touchKindAt_eq b off .ptr l
    exact ⟨_, _, .assignNullptr h₁ h₂ h₃ h₄ hs (by rw [← e₁, ← e₂]; exact h₆)⟩
  · exact (show False from h₃).elim

theorem RedSimC.incDec {pre inc l k ct fe ty p fp m c al b off m₁ x kl kc s w r m₂}
    (h₁ : l.ty.quals.volatile = false) (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al))
    (h₃ : intKindIn (X.L.enums X.act.unit) l.ty.ty = some kl) (h₄ : ct.ty = .int kc) (h₅ : arithIntOf k = some (s, w))
    (h₆ : m.LoadV c al p b off m₁ (.int x))
    (h₇ : intArith (if inc then .add else .sub) s w (convInt X.L.target kc x) 1 = some r)
    (h₈ : m₁.Store c al p (.int (convInt X.L.target kl r)) b off m₂)
    (h₉ : ¬ WriteClash fp ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩) :
    RedSimC K X (.op (.incDec pre inc l k ct fe) ty [.loc p fp]) m
      (.val (.int (if pre then convInt X.L.target kl r else x)) (fp ++ [⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩, ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩])) m₂ := by
  intro V rv hM hE _ _
  obtain ⟨kv, rfl, hk⟩ := hE.op1_l
  obtain ⟨pv, rfl, hp⟩ := hk.loc_l
  obtain ⟨V₁, v', hl', h₁', hvr, hk₁⟩ := hM.loadV (plIff K) hp h₆
  obtain rfl := hvr.eq_of_left (fun _ e => by cases e)
  obtain ⟨V₂, hs', h₂', hk₂⟩ := h₁'.store0 (plIff K) (hp.mono hk₁) (VRel.int _ _ _) h₈
  have e₁ := hM.memberRepr_eq b off l
  have e₂ := hM.touchKindAt_eq b off c l
  refine ⟨_, _, .incDec h₁ h₂ h₃ h₄ h₅ hl' h₇ hs' ?_, h₂', ?_, (hk₁.trans hk₂).pkeep⟩
  · rw [e₁, e₂]; exact h₉
  · rw [e₁, e₂]; exact .val _ (VRel.int _ _ _)

theorem RedProg.incDec {pre inc l k ct fe ty p fp m c al b off m₁ x kl kc s w r m₂}
    (h₁ : l.ty.quals.volatile = false) (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al))
    (h₃ : intKindIn (X.L.enums X.act.unit) l.ty.ty = some kl) (h₄ : ct.ty = .int kc) (h₅ : arithIntOf k = some (s, w))
    (h₆ : m.LoadV c al p b off m₁ (.int x))
    (h₇ : intArith (if inc then .add else .sub) s w (convInt X.L.target kc x) 1 = some r)
    (h₈ : m₁.Store c al p (.int (convInt X.L.target kl r)) b off m₂)
    (h₉ : ¬ WriteClash fp ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩) :
    RedProg K X (.op (.incDec pre inc l k ct fe) ty [.loc p fp]) m := by
  intro M r₀ hM hE _
  obtain ⟨k₀, rfl, hk⟩ := hE.op1_r
  obtain ⟨q, rfl, hq⟩ := hk.loc_r
  obtain ⟨M₁, u, hl, h₁', hvr, hk₁⟩ := hM.loadV' (plIff K) hq h₆
  obtain rfl := hvr.eq_of_right (fun _ e => by cases e)
  obtain ⟨M₂, hs, -, -⟩ := h₁'.store' (plIff K) (hq.mono hk₁) (VRel.int _ _ _) h₈
  have e₁ := hM.memberRepr_eq b off l
  have e₂ := hM.touchKindAt_eq b off c l
  exact ⟨_, _, .incDec h₁ h₂ h₃ h₄ h₅ hl h₇ hs (by rw [← e₁, ← e₂]; exact h₉)⟩

end

/-! ### Compound assignment of integers -/

section
variable {K : List Nat} {X : Ctx}

/-- **A conversion of the fragment, view to real**, its result related. -/
theorem MRel.convR {M V : Mem} (h : MRel K M V) {T : Target} {P : Program} {V' : Mem} {k : ConvKind} {s d : CType}
    {v vv vv' : Val} (hk : ConvOK k = true) (hv : VRel K M v vv) (hc : Conv T P V k s d vv V' vv') :
    ∃ v', Conv T P M k s d v M v' ∧ VRel K M v' vv' := by
  rcases hv with ⟨rfl, hn⟩ | ⟨p, pv, rfl, rfl, hp⟩
  · exact ⟨_, (conv_nonptr hk hn.1 hc).2 M, conv_vself hk hn hc⟩
  · cases hc with
    | toBool ht =>
      exact ⟨_, .toBool (by rw [← truth_eq h (.inr ⟨_, _, rfl, rfl, hp⟩)]; exact ht), vrel_int_self _⟩
    | nullPtr => exact ⟨_, .nullPtr, .inr ⟨_, _, rfl, rfl, hp⟩⟩
    | ptrToInt => simp [ConvOK] at hk
    | ptrToBool => simp [ConvOK] at hk
    | ptrToPtr hd ha =>
      exact ⟨_, .ptrToPtr hd (ha.imp_right (Or.imp_right (h.aligned_norm hp _).mpr)), .inr ⟨_, _, rfl, rfl, hp⟩⟩
    | toVoid => exact ⟨_, .toVoid, .inl ⟨rfl, by nfv⟩⟩
    | fltToInt _ _ _ _ _ _ e => exact (fltToInt_ptr e).elim
    | fltToFlt _ _ _ _ _ e => exact (fltConv_ptr e).elim
    | fltToCplx _ _ _ _ _ e => exact (fltConv_ptr e).elim
    | cplxToCplx _ _ _ _ _ e => exact (cplxRe_ptr e).elim
    | cplxToFlt _ _ _ _ _ e => exact (cplxRe_ptr e).elim
    | cplxToInt _ _ _ _ _ _ e => exact (cplxRe_ptr e).elim
    | cplxToWide _ _ _ _ _ e => exact (cplxRe_ptr e).elim
    | castPtr a b => exact ⟨_, .castPtr a b, .inr ⟨_, _, rfl, rfl, hp⟩⟩
    | fltToWide _ _ _ _ _ e => exact (fltToInt_ptr e).elim
    | toBoolEnum a b c d e f =>
      exact ⟨_, .toBoolEnum a b c d (by rw [← truth_eq h (.inr ⟨_, _, rfl, rfl, hp⟩)]; exact e) f, vrel_int_self _⟩

/-- A conversion of the fragment leaves memory as it is. -/
theorem conv_mem {T : Target} {P : Program} {m m' : Mem} {k : ConvKind} {s d : CType} {v v' : Val}
    (hk : ConvOK k = true) (h : Conv T P m k s d v m' v') : m' = m := by
  cases h <;> first | rfl | simp [ConvOK] at hk

theorem compound_convOK {o k l r ct tc fc fe ty ks} (hf : rfragOK (.op (.compoundAssign o k l r ct tc fc fe) ty ks) = true) :
    ConvOK tc = true ∧ ConvOK fc = true := by
  have := nodeOK_of_frag hf
  simp only [NodeOK, Bool.and_eq_true] at this
  exact ⟨this.1.2, this.2⟩

theorem RedSimC.compound {o k l r ct tc fc fe ty p y f₁ f₂ m c al b off m₁ x m₂ a s w z m₃ m₄ z'}
    (h₁ : l.ty.quals.volatile = false) (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al))
    (h₃ : CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ f₂)
    (h₄ : m.LoadV c al p b off m₁ x)
    (h₅ : Conv X.L.target (X.L.prog X.act.unit) m₁ tc l.ty.ty ct.ty x m₂ (.int a)) (h₆ : arithIntOf k = some (s, w))
    (h₇ : intArith o s w a y = some z)
    (h₈ : Conv X.L.target (X.L.prog X.act.unit) m₂ fc ct.ty l.ty.ty (.int z) m₃ z')
    (h₉ : m₃.Store c al p z' b off m₄)
    (h₁₀ : ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩) :
    RedSimC K X (.op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val (.int y) f₂]) m
      (.val z' (f₁ ++ f₂ ++ [⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩, ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩])) m₄ := by
  intro V rv hM hE hf _
  obtain ⟨htc, hfc⟩ := compound_convOK hf
  obtain ⟨kv₁, kv₂, rfl, hk₁, hk₂⟩ := hE.op2_l
  obtain ⟨pv, rfl, hp⟩ := hk₁.loc_l
  obtain ⟨vv, rfl, hv⟩ := hk₂.val_l' (fun _ e => by cases e)
  obtain rfl := hv.eq_of_left (fun _ e => by cases e)
  obtain ⟨V₁, x', hl', h₁', hvr, hk₁⟩ := hM.loadV (plIff K) hp h₄
  obtain ⟨rfl, av, hc₁, hav⟩ := h₁'.conv htc hvr h₅
  obtain rfl := hav.eq_of_left (fun _ e => by cases e)
  obtain ⟨rfl, zv, hc₂, hzv⟩ := h₁'.conv hfc (VRel.int _ _ _) h₈
  obtain ⟨V₄, hs', h₄', hk₄⟩ := h₁'.store0 (plIff K) (hp.mono hk₁) hzv h₉
  have e₁ := hM.memberRepr_eq b off l
  have e₂ := hM.touchKindAt_eq b off c l
  refine ⟨_, _, .compound h₁ h₂ ?_ hl' hc₁ h₆ h₇ hc₂ hs' ?_, h₄', ?_, (hk₁.trans hk₄).pkeep⟩
  · rw [e₁, e₂]; exact h₃
  · rw [e₁, e₂]; exact h₁₀
  · rw [e₁, e₂]; exact .val _ (hzv.mono hk₄)

theorem RedProgV.compound {o k l r ct tc fc fe ty p y f₁ f₂ m c al b off m₁ x m₂ a s w z m₃ m₄ z'}
    (h₁ : l.ty.quals.volatile = false) (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al))
    (h₃ : CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ f₂)
    (h₄ : m.LoadV c al p b off m₁ x)
    (h₅ : Conv X.L.target (X.L.prog X.act.unit) m₁ tc l.ty.ty ct.ty x m₂ (.int a)) (h₆ : arithIntOf k = some (s, w))
    (h₇ : intArith o s w a y = some z)
    (h₈ : Conv X.L.target (X.L.prog X.act.unit) m₂ fc ct.ty l.ty.ty (.int z) m₃ z')
    (h₉ : m₃.Store c al p z' b off m₄)
    (h₁₀ : ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩) :
    RedProgV K X (.op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val (.int y) f₂]) m := by
  intro M r₀ hM hE hf
  obtain ⟨k₁, k₂, rfl, hk₁, hk₂⟩ := hE.op2_r
  obtain ⟨htc, hfc⟩ := compound_convOK hf
  obtain ⟨q, rfl, hq⟩ := hk₁.loc_r
  obtain ⟨u, rfl, hu⟩ := hk₂.val_r' (fun _ e => by cases e)
  obtain rfl := hu.eq_of_right (fun _ e => by cases e)
  obtain ⟨M₁, xr, hl, h₁', hvr, hk₁⟩ := hM.loadV' (plIff K) hq h₄
  obtain ⟨ar, hc₁, har⟩ := h₁'.convR htc hvr h₅
  obtain rfl := har.eq_of_right (fun _ e => by cases e)
  have hm₂ := conv_mem htc h₅
  subst hm₂
  obtain ⟨zr, hc₂, hzr⟩ := h₁'.convR hfc (VRel.int _ _ _) h₈
  have hm₃ := conv_mem hfc h₈
  subst hm₃
  obtain ⟨M₄, hs, -, -⟩ := h₁'.store' (plIff K) (hq.mono hk₁) hzr h₉
  have e₁ := hM.memberRepr_eq b off l
  have e₂ := hM.touchKindAt_eq b off c l
  exact ⟨_, _, _, .compound h₁ h₂ (by rw [← e₁, ← e₂]; exact h₃) hl hc₁ h₆ h₇ hc₂ hs (by rw [← e₁, ← e₂]; exact h₁₀)⟩

theorem RedProg.compound {o k l r ct tc fc fe ty p y f₁ f₂ m c al b off m₁ x m₂ a s w z m₃ m₄ z'}
    (h₁ : l.ty.quals.volatile = false) (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al))
    (h₃ : CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ f₂)
    (h₄ : m.LoadV c al p b off m₁ x)
    (h₅ : Conv X.L.target (X.L.prog X.act.unit) m₁ tc l.ty.ty ct.ty x m₂ (.int a)) (h₆ : arithIntOf k = some (s, w))
    (h₇ : intArith o s w a y = some z)
    (h₈ : Conv X.L.target (X.L.prog X.act.unit) m₂ fc ct.ty l.ty.ty (.int z) m₃ z')
    (h₉ : m₃.Store c al p z' b off m₄)
    (h₁₀ : ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩) :
    RedProg K X (.op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val (.int y) f₂]) m :=
  (RedProgV.compound h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀).prog

end

/-! ### Pointer read-modify-writes (`+=`, `-=`, `++`, `--` on a pointer) -/

section
variable {K : List Nat} {X : Ctx} {M V : Mem}

theorem resolve_det {m : Mem} {p : Ptr} {n al b off b' off' : Nat} (h₁ : m.Resolve p n al b off)
    (h₂ : m.Resolve p n al b' off') : b = b' ∧ off = off' := by
  cases h₁ <;> cases h₂ <;> exact ⟨rfl, rfl⟩

theorem reveal_ambNext {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) : m'.ambNext = m.ambNext := by
  cases h <;> rfl

theorem revealPtr_ambNext {m m' : Mem} {q : Ptr} (h : RevealPtr m q m') : m'.ambNext = m.ambNext := by
  cases h with
  | blk h => exact reveal_ambNext h
  | addr => rfl
  | amb h => exact reveal_ambNext h

theorem revealDead_ambNext {m m' : Mem} {q : Ptr} (h : RevealDead m q m') : m'.ambNext = m.ambNext := by
  cases h <;> rfl

theorem revealFrags_ambNext {m m' : Mem} {bs : List AByte} (h : RevealFrags m bs m') : m'.ambNext = m.ambNext := by
  induction h with
  | nil => rfl
  | fragLive _ h₁ _ ih => rw [ih, revealPtr_ambNext h₁]
  | fragDead _ h₁ _ ih => rw [ih, revealDead_ambNext h₁]
  | other _ _ ih => exact ih

/-- **A real pointer read as a `K` ambiguity** was copied whole: the read
changes memory only by its commit (no pick, no conversion, whose
ambiguities are fresh). -/
theorem MRel.loadV_ptrK (h : MRel K M V) {al : Nat} {p : Ptr} {b off : Nat} {M₁ : Mem} {b₁ b₂ i : Nat} {s : PtrSub}
    (hl : M.LoadV .ptr al p b off M₁ (.ptr (.amb b₁ b₂ i s))) (hk : InK M K i) :
    M₁ = M.commit p true ∧ ∃ blk, M.blocks b = some blk ∧ wholePtr (getBytes blk off 8) = some (.amb b₁ b₂ i s) := by
  have fresh : ∀ (m' : Mem), m'.ambNext = M.ambNext → ∀ x, IntToPtr m' x (.amb b₁ b₂ i s) → False := by
    intro m' e x hx
    cases hx with
    | two => exact h.fresh _ (by rw [e]; exact Nat.le_refl _) hk
  cases hl with
  | wide _ _ hlen hpk hl₂ =>
    exfalso
    cases hpk with
    | @mk blk hb _ _ hu =>
      cases hl₂ with
      | mk _ hb₀ hd =>
        simp only [Mem.update, ↓reduceIte, Option.some.injEq] at hb₀
        subst hb₀
        cases hd with
        | ptrWhole hwp =>
          rw [setBytes_fill] at hwp
          obtain ⟨j, hj, hju⟩ := hu
          have hq := wholePtr_some hwp
          simp only [getBytes] at hq
          have e := frags_get hq (show j < 8 by simp [Chunk.size] at hlen; omega)
          simp only [fillAt] at e
          rw [ite_eq_left ⟨by omega, by omega, hju⟩] at e
          cases e
        | ptrInts _ hrf _ hp =>
          exact fresh _ (by rw [revealFrags_ambNext hrf, commit_ambNext]; rfl) _ hp
  | other _ hl _ =>
    cases hl with
    | mk _ hb hd =>
      cases hd with
      | ptrWhole hwp => exact ⟨rfl, _, hb, hwp⟩
      | ptrInts _ hrf _ hp =>
        exact (fresh _ (by rw [revealFrags_ambNext hrf, commit_ambNext]) _ hp).elim

/-- A pointer read of a pointer copied whole is that pointer, and changes
memory only by its commit. -/
theorem loadV_ptr_whole {m m₁ : Mem} {al : Nat} {p : Ptr} {b off : Nat} {q q₀ : Ptr} {blk : Block}
    (hl : m.LoadV .ptr al p b off m₁ (.ptr q)) (hb : m.blocks b = some blk)
    (hw : wholePtr (getBytes blk off 8) = some q₀) : m₁ = m.commit p true ∧ q = q₀ := by
  have hq := wholePtr_some hw
  simp only [getBytes] at hq
  cases hl with
  | wide _ _ hlen hpk _ =>
    exfalso
    cases hpk with
    | mk hb' _ _ hu =>
      rw [hb] at hb'; cases hb'
      obtain ⟨j, hj, hju⟩ := hu
      have e := frags_get hq (show j < 8 by simp [Chunk.size] at hlen; omega)
      rw [e] at hju; cases hju
  | other _ hl _ =>
    cases hl with
    | mk _ hb' hd =>
      rw [hb] at hb'; cases hb'
      cases hd with
      | ptrWhole hwp =>
        have hw' : wholePtr (getBytes blk off Chunk.ptr.size) = some q₀ := hw
        rw [hw'] at hwp; cases hwp; exact ⟨rfl, rfl⟩
      | ptrInts hwp =>
        have hw' : wholePtr (getBytes blk off Chunk.ptr.size) = some q₀ := hw
        rw [hw'] at hwp; cases hwp

theorem MRel.ptrAdd_same (h : MRel K M V) {x r : Ptr} {k : Int} (hr : M.PtrAdd x k r) : V.PtrAdd x k r := by
  cases hr with
  | blk hb ha ho hle h0 h1 =>
    obtain ⟨blkv, hbv, hsz, hal, hob⟩ := h.blk_fwd hb
    exact .blk hbv (by rw [hal]; exact ha) (by rw [hob]; exact ho) (by rw [hsz]; exact hle) h0 (by rw [hsz]; exact h1)
  | ambZero ha => exact .ambZero ((h.isAlive _).mpr ha)
  | ambUp hb ha hk hle =>
    obtain ⟨blkv, hbv, hsz, hal, -⟩ := h.blk_fwd hb
    exact .ambUp hbv (by rw [hal]; exact ha) hk (by rw [hsz]; exact hle)
  | @ambDown b₁ b₂ i s _ blk hb ha hk hle =>
    obtain ⟨blkv, hbv, hsz, hal, -⟩ := h.blk_fwd hb
    have := PtrAdd.ambDown (m := V) (b₂ := b₂) (i := i) (s := s) hbv (by rw [hal]; exact ha) hk (by rw [hsz]; exact hle)
    rwa [hsz] at this

theorem MRel.norm_notK_eq (h : MRel K M V) {q : Ptr} (hn : NotK K M q) : V.norm q = M.norm q := by
  cases q with
  | amb b₁ b₂ i s => exact h.norm_amb_eq (h.choice i (hn _ _ _ _ rfl))
  | _ => rfl

/-- No view step from a `K` ambiguity's upper block start goes down. -/
theorem ptrAdd_blk0 {m : Mem} {b : BlockId} {s : PtrSub} {k : Int} {r : Ptr} (h : m.PtrAdd (m.norm (.blk b 0 s)) k r) :
    0 ≤ k := by
  cases h with
  | blk _ _ _ _ h0 _ => simpa using h0

theorem PRel.notK_of_neg {M V : Mem} {q qv r : Ptr} {k : Int} (hq : PRel K M q qv) (hr : V.PtrAdd (V.norm qv) k r)
    (hk : k < 0) : NotK K M q := by
  rcases hq with ⟨-, hn⟩ | ⟨b₁, b₂, i, s, -, -, -, rfl⟩
  · exact hn
  · have := ptrAdd_blk0 hr; omega

theorem memKeep_commitAdd (m : Mem) (q : Ptr) (k : Int) : MemKeep m (m.commitAdd q k) := by
  unfold Mem.commitAdd; split
  · exact MemKeep.refl _
  · exact memKeep_commit _ _ _

/-- **The commits of pointer arithmetic, made alike**: a `K` ambiguity
goes up (or stays), as the view's upper block start can only. -/
theorem MRel.commitAdd_rel (h : MRel K M V) {q qv : Ptr} (hq : PRel K M q qv) {k : Int}
    (hk : k < 0 → NotK K M q) : MRel K (M.commitAdd q k) (V.commitAdd qv k) := by
  unfold Mem.commitAdd
  split
  · exact h
  · rename_i hk0
    rcases hq with ⟨rfl, hn⟩ | ⟨b₁, b₂, i, s, rfl, hi, -, rfl⟩
    · cases q with
      | amb b₁ b₂ i s => exact h.commit_out (hn _ _ _ _ rfl) _
      | _ => exact h
    · have hpos : 0 < k := by
        rcases Int.lt_or_gt_of_ne hk0 with h' | h'
        · exact absurd hi (hk h' _ _ _ _ rfl)
        · exact h'
      rw [decide_eq_true hpos]
      exact h.commit_K hi

/-- **A pointer read-modify-write, real to view**, given the view's own
step (`hv`), which rules out a real ambiguity of `K` going down. -/
theorem MRel.ptrRMW (hpl : PlIff K) (hM : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) {k : Int}
    {al b off : Nat} {M₁ M₂ : Mem} {q q' : Ptr}
    (h₄ : M.LoadV .ptr al p b off M₁ (.ptr q)) (h₅ : M₁.PtrAdd (M₁.norm q) k q')
    (h₆ : (M₁.commitAdd q k).Store .ptr al p (.ptr q') b off M₂)
    (hv : ∃ b' off' V₁ qv q'v, V.LoadV .ptr al pv b' off' V₁ (.ptr qv) ∧ V₁.PtrAdd (V₁.norm qv) k q'v) :
    ∃ V₁ qv q'v V₂, V.LoadV .ptr al pv b off V₁ (.ptr qv) ∧ V₁.PtrAdd (V₁.norm qv) k q'v ∧
      (V₁.commitAdd qv k).Store .ptr al pv (.ptr q'v) b off V₂ ∧ MRel K M₂ V₂ ∧ PRel K M₂ q qv ∧
      PRel K M₂ q' q'v ∧ MemKeep M M₂ := by
  by_cases hK : ∃ b₁ b₂ i s, q = .amb b₁ b₂ i s ∧ InK M K i
  · obtain ⟨b₁, b₂, i, s, rfl, hi⟩ := hK
    obtain ⟨rfl, blk, hb, hw⟩ := hM.loadV_ptrK h₄ hi
    obtain ⟨b', off', V₁, qv, q'v, hlv, hav⟩ := hv
    -- the view reads the same object
    obtain ⟨_, _, hlr⟩ := LoadV.toLoad h₄
    obtain ⟨_, _, hlvr⟩ := LoadV.toLoad hlv
    have hrb : M.Resolve (M.norm p) Chunk.ptr.size al b off := by cases hlr; assumption
    have hrb' : V.Resolve (V.norm pv) Chunk.ptr.size al b' off' := by cases hlvr; assumption
    obtain ⟨rfl, rfl⟩ := resolve_det (hM.resolve0 (hpl _ _ hM) hp hrb) hrb'
    obtain ⟨cs, hbv, -, hwr⟩ := hM.blocks_some hb
    have hw8 := hwr off
    rcases hw8 with ⟨hn, -⟩ | ⟨q₀, qv₀, e₁, e₂, hq₀⟩
    · rw [hw] at hn; cases hn
    rw [hw] at e₁; cases e₁
    have hqv₀ : qv₀ = .blk b₂ 0 s := by
      rcases hq₀ with ⟨-, hn⟩ | ⟨_, _, _, _, e, -, -, rfl⟩
      · exact absurd hi (hn _ _ _ _ rfl)
      · cases e; rfl
    subst hqv₀
    obtain ⟨rfl, rfl⟩ := loadV_ptr_whole hlv hbv e₂
    have hM₁ := hM.commit hp
    have hk₁ := memKeep_commit M p true
    have hq : PRel K (M.commit p true) (.amb b₁ b₂ i s) (.blk b₂ 0 s) := hq₀.mono hk₁
    have hn := hM₁.norm_rel hq (ptrAdd_live hav)
    have hq' := hn.ptrAdd hM₁ h₅ hav
    have hM₂ := hM₁.commitAdd_rel hq (fun hneg => hq.notK_of_neg hav hneg)
    have hk₂ := memKeep_commitAdd (M.commit p true) (.amb b₁ b₂ i s) k
    obtain ⟨V₂, hs', h₂', hk₃⟩ := hM₂.store0 hpl ((hp.mono hk₁).mono hk₂) (.inr ⟨_, _, rfl, rfl, hq'.mono hk₂⟩) h₆
    exact ⟨_, _, _, V₂, hlv, hav, hs', h₂', (hq.mono hk₂).mono hk₃, (hq'.mono hk₂).mono hk₃, hk₁.trans (hk₂.trans hk₃)⟩
  · obtain ⟨V₁, v', hl', hM₁, hvr, hk₁⟩ := hM.loadV hpl hp h₄
    obtain ⟨qv, rfl, hq⟩ := hvr.ptr_left
    have hn : NotK K M₁ q := fun b₁ b₂ i s e hi => hK ⟨b₁, b₂, i, s, e, (InK.congr hk₁.rep).mp hi⟩
    obtain rfl : q = qv := by
      rcases hq with ⟨rfl, -⟩ | ⟨_, _, _, _, e, hi, -, -⟩
      · rfl
      · exact absurd hi (hn _ _ _ _ e)
    have hav : V₁.PtrAdd (V₁.norm q) k q' := by rw [hM₁.norm_notK_eq hn]; exact hM₁.ptrAdd_same h₅
    have hq' : PRel K M₁ q' q' := .inl ⟨rfl, ptrAdd_notK (norm_notK hn) h₅⟩
    have hM₂ := hM₁.commitAdd_rel hq (k := k) (fun _ => hn)
    have hk₂ := memKeep_commitAdd M₁ q k
    obtain ⟨V₂, hs', h₂', hk₃⟩ := hM₂.store0 hpl ((hp.mono hk₁).mono hk₂) (.inr ⟨_, _, rfl, rfl, hq'.mono hk₂⟩) h₆
    exact ⟨_, _, _, V₂, hl', hav, hs', h₂', (hq.mono hk₂).mono hk₃, (hq'.mono hk₂).mono hk₃, hk₁.trans (hk₂.trans hk₃)⟩

/-- **A pointer read-modify-write in the view has a real one.** -/
theorem MRel.ptrRMW' (hpl : PlIff K) (hM : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) {k : Int}
    {al b off : Nat} {V₁ V₂ : Mem} {qv q'v : Ptr}
    (h₄ : V.LoadV .ptr al pv b off V₁ (.ptr qv)) (h₅ : V₁.PtrAdd (V₁.norm qv) k q'v)
    (h₆ : (V₁.commitAdd qv k).Store .ptr al pv (.ptr q'v) b off V₂) :
    ∃ M₁ q q' M₂, M.LoadV .ptr al p b off M₁ (.ptr q) ∧ M₁.PtrAdd (M₁.norm q) k q' ∧
      (M₁.commitAdd q k).Store .ptr al p (.ptr q') b off M₂ := by
  obtain ⟨M₁, v, hl, hM₁, hvr, hk₁⟩ := hM.loadV' hpl hp h₄
  obtain ⟨q, rfl, hq⟩ := hvr.ptr_right
  obtain ⟨q', ha, hq'⟩ := hM₁.ptrAdd_norm' hq h₅
  have hM₂ := hM₁.commitAdd_rel hq (fun hneg => hq.notK_of_neg h₅ hneg)
  have hk₂ := memKeep_commitAdd M₁ q k
  obtain ⟨M₂, hs, -, -⟩ := hM₂.store' hpl ((hp.mono hk₁).mono hk₂) (.inr ⟨_, _, rfl, rfl, hq'.mono hk₂⟩) h₆
  exact ⟨M₁, q, q', M₂, hl, ha, hs⟩

end

/-! ### `+=`, `-=`, `++`, `--` on a pointer -/

section
variable {K : List Nat} {X : Ctx}

theorem no_pend_loc1 {p : Ptr} {f : Footprint} {i : Nat} {st : PendStore} {k : RExpr} :
    ([.loc p f] : List RExpr)[i]? ≠ some (.pend st k) := by
  cases i <;> simp

theorem no_pend_loc2 {p : Ptr} {v : Val} {f₁ f₂ : Footprint} {i : Nat} {st : PendStore} {k : RExpr} :
    ([.loc p f₁, .val v f₂] : List RExpr)[i]? ≠ some (.pend st k) := by
  rcases i with _ | _ | i <;> simp

/-- What any step of a pointer `+=` or `-=` with its operands evaluated
reads and adds (`Red.ptrCompound`, or its store deferred). -/
theorem view_ptrCompound {l i : Ast.Expr} {sz : Nat} {sub : Bool} {ty : QualType} {pv : Ptr} {n : Int}
    {f₁ f₂ : Footprint} {V V' : Mem} {r' : RExpr}
    (hr : Red X (.op (.ptrCompoundAssign l i sz sub) ty [.loc pv f₁, .val (.int n) f₂]) V r' V') :
    ∃ al b off V₁ qv q'v, accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (.ptr, al) ∧
      V.LoadV .ptr al pv b off V₁ (.ptr qv) ∧ V₁.PtrAdd (V₁.norm qv) ((if sub then -n else n) * sz) q'v := by
  cases hr with
  | ptrCompound _ h₂ _ h₄ h₅ => exact ⟨_, _, _, _, _, _, h₂, h₄, h₅⟩
  | defer _ _ hr' =>
    cases hr' with
    | ptrCompound _ h₂ _ h₄ h₅ => exact ⟨_, _, _, _, _, _, h₂, h₄, h₅⟩
  | pendLift _ hk => exact (no_pend_loc2 hk).elim
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd

theorem view_ptrIncDec {pre inc : Bool} {l : Ast.Expr} {sz : Nat} {ty : QualType} {pv : Ptr}
    {fp : Footprint} {V V' : Mem} {r' : RExpr}
    (hr : Red X (.op (.ptrIncDec pre inc l sz) ty [.loc pv fp]) V r' V') :
    ∃ al b off V₁ qv q'v, accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (.ptr, al) ∧
      V.LoadV .ptr al pv b off V₁ (.ptr qv) ∧ V₁.PtrAdd (V₁.norm qv) ((if inc then 1 else -1) * sz) q'v := by
  cases hr with
  | ptrIncDec _ h₂ h₃ h₄ => exact ⟨_, _, _, _, _, _, h₂, h₃, h₄⟩
  | defer _ _ hr' =>
    cases hr' with
    | ptrIncDec _ h₂ h₃ h₄ => exact ⟨_, _, _, _, _, _, h₂, h₃, h₄⟩
  | pendLift _ hk => exact (no_pend_loc1 hk).elim

theorem RedSimC.ptrCompound {l i} {sz : Nat} {sub ty p n f₁ f₂ m al b off m₁ q q' m₂}
    (h₁ : l.ty.quals.volatile = false) (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (.ptr, al))
    (h₃ : CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ f₂)
    (h₄ : m.LoadV .ptr al p b off m₁ (.ptr q)) (h₅ : m₁.PtrAdd (m₁.norm q) ((if sub then -n else n) * sz) q')
    (h₆ : (m₁.commitAdd q ((if sub then -n else n) * sz)).Store .ptr al p (.ptr q') b off m₂)
    (h₇ : ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩) :
    RedSimC K X (.op (.ptrCompoundAssign l i sz sub) ty [.loc p f₁, .val (.int n) f₂]) m
      (.val (.ptr q') (f₁ ++ f₂ ++ [⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩, ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩])) m₂ := by
  intro V rv hM hE _ hsl
  obtain ⟨kv₁, kv₂, rfl, hk₁, hk₂⟩ := hE.op2_l
  obtain ⟨pv, rfl, hp⟩ := hk₁.loc_l
  obtain ⟨vv, rfl, hv⟩ := hk₂.val_l' (fun _ e => by cases e)
  obtain rfl := hv.eq_of_left (fun _ e => by cases e)
  obtain ⟨rv₀, V₀, hr₀⟩ := hsl (by
    refine ⟨fun k hk => ?_, h₁, by simp [h₂]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> rfl)
  obtain ⟨al', b', off', V₁', qv', q'v', ha', hlv, hav⟩ := view_ptrCompound hr₀
  rw [h₂] at ha'; cases ha'
  obtain ⟨V₁, qv, q'v, V₂, hl', hpa', hs', hM₂, -, hq', hk⟩ :=
    hM.ptrRMW (plIff K) hp h₄ h₅ h₆ ⟨_, _, _, _, _, hlv, hav⟩
  have e₁ := hM.memberRepr_eq b off l
  have e₂ := hM.touchKindAt_eq b off .ptr l
  refine ⟨_, _, .ptrCompound h₁ h₂ ?_ hl' hpa' hs' ?_, hM₂, ?_, hk.pkeep⟩
  · rw [e₁, e₂]; exact h₃
  · rw [e₁, e₂]; exact h₇
  · rw [e₁, e₂]; exact .val _ (.inr ⟨_, _, rfl, rfl, hq'⟩)

theorem RedProgV.ptrCompound {l i} {sz : Nat} {sub ty p n f₁ f₂ m al b off m₁ q q' m₂}
    (h₁ : l.ty.quals.volatile = false) (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (.ptr, al))
    (h₃ : CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ f₂)
    (h₄ : m.LoadV .ptr al p b off m₁ (.ptr q)) (h₅ : m₁.PtrAdd (m₁.norm q) ((if sub then -n else n) * sz) q')
    (h₆ : (m₁.commitAdd q ((if sub then -n else n) * sz)).Store .ptr al p (.ptr q') b off m₂)
    (h₇ : ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩) :
    RedProgV K X (.op (.ptrCompoundAssign l i sz sub) ty [.loc p f₁, .val (.int n) f₂]) m := by
  intro M r₀ hM hE _
  obtain ⟨k₁, k₂, rfl, hk₁, hk₂⟩ := hE.op2_r
  obtain ⟨u, rfl, hu⟩ := hk₁.loc_r
  obtain ⟨w, rfl, hw⟩ := hk₂.val_r' (fun _ e => by cases e)
  obtain rfl := hw.eq_of_right (fun _ e => by cases e)
  obtain ⟨M₁, qr, q'r, M₂, hl, ha, hs⟩ := hM.ptrRMW' (plIff K) hu h₄ h₅ h₆
  have e₁ := hM.memberRepr_eq b off l
  have e₂ := hM.touchKindAt_eq b off .ptr l
  exact ⟨_, _, _, .ptrCompound h₁ h₂ (by rw [← e₁, ← e₂]; exact h₃) hl ha hs (by rw [← e₁, ← e₂]; exact h₇)⟩

theorem RedProg.ptrCompound {l i} {sz : Nat} {sub ty p n f₁ f₂ m al b off m₁ q q' m₂}
    (h₁ : l.ty.quals.volatile = false) (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (.ptr, al))
    (h₃ : CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ f₂)
    (h₄ : m.LoadV .ptr al p b off m₁ (.ptr q)) (h₅ : m₁.PtrAdd (m₁.norm q) ((if sub then -n else n) * sz) q')
    (h₆ : (m₁.commitAdd q ((if sub then -n else n) * sz)).Store .ptr al p (.ptr q') b off m₂)
    (h₇ : ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩) :
    RedProg K X (.op (.ptrCompoundAssign l i sz sub) ty [.loc p f₁, .val (.int n) f₂]) m :=
  (RedProgV.ptrCompound h₁ h₂ h₃ h₄ h₅ h₆ h₇).prog

theorem RedSimC.ptrIncDec {pre inc l sz ty p fp m al b off m₁ q q' m₂}
    (h₁ : l.ty.quals.volatile = false) (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (.ptr, al))
    (h₃ : m.LoadV .ptr al p b off m₁ (.ptr q)) (h₄ : m₁.PtrAdd (m₁.norm q) ((if inc then 1 else -1) * sz) q')
    (h₅ : (m₁.commitAdd q ((if inc then 1 else -1) * sz)).Store .ptr al p (.ptr q') b off m₂)
    (h₆ : ¬ WriteClash fp ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩) :
    RedSimC K X (.op (.ptrIncDec pre inc l sz) ty [.loc p fp]) m
      (.val (.ptr (if pre then q' else q)) (fp ++ [⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩, ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩])) m₂ := by
  intro V rv hM hE _ hsl
  obtain ⟨kv, rfl, hk⟩ := hE.op1_l
  obtain ⟨pv, rfl, hp⟩ := hk.loc_l
  obtain ⟨rv₀, V₀, hr₀⟩ := hsl (by
    refine ⟨fun k hk => ?_, h₁, by simp [h₂]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> rfl)
  obtain ⟨al', b', off', V₁', qv', q'v', ha', hlv, hav⟩ := view_ptrIncDec hr₀
  rw [h₂] at ha'; cases ha'
  obtain ⟨V₁, qv, q'v, V₂, hl', hpa', hs', hM₂, hq, hq', hk⟩ :=
    hM.ptrRMW (plIff K) hp h₃ h₄ h₅ ⟨_, _, _, _, _, hlv, hav⟩
  have e₁ := hM.memberRepr_eq b off l
  have e₂ := hM.touchKindAt_eq b off .ptr l
  refine ⟨_, _, .ptrIncDec h₁ h₂ hl' hpa' hs' ?_, hM₂, ?_, hk.pkeep⟩
  · rw [e₁, e₂]; exact h₆
  · rw [e₁, e₂]
    cases pre <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact .val _ (.inr ⟨_, _, rfl, rfl, hq⟩)
    · exact .val _ (.inr ⟨_, _, rfl, rfl, hq'⟩)

theorem RedProg.ptrIncDec {pre inc l sz ty p fp m al b off m₁ q q' m₂}
    (h₁ : l.ty.quals.volatile = false) (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (.ptr, al))
    (h₃ : m.LoadV .ptr al p b off m₁ (.ptr q)) (h₄ : m₁.PtrAdd (m₁.norm q) ((if inc then 1 else -1) * sz) q')
    (h₅ : (m₁.commitAdd q ((if inc then 1 else -1) * sz)).Store .ptr al p (.ptr q') b off m₂)
    (h₆ : ¬ WriteClash fp ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩) :
    RedProg K X (.op (.ptrIncDec pre inc l sz) ty [.loc p fp]) m := by
  intro M r₀ hM hE _
  obtain ⟨k₀, rfl, hk⟩ := hE.op1_r
  obtain ⟨u, rfl, hu⟩ := hk.loc_r
  obtain ⟨M₁, qr, q'r, M₂, hl, ha, hs⟩ := hM.ptrRMW' (plIff K) hu h₃ h₄ h₅
  have e₁ := hM.memberRepr_eq b off l
  have e₂ := hM.touchKindAt_eq b off .ptr l
  exact ⟨_, _, .ptrIncDec h₁ h₂ hl ha hs (by rw [← e₁, ← e₂]; exact h₆)⟩

end

/-! ### Shapes kept by related expressions -/

section
variable {K : List Nat} {X : Ctx}

theorem ERels.nth_l {M : Mem} {ks ksv : List RExpr} (h : ERels K M ks ksv) :
    ∀ {i : Nat} {k : RExpr}, ks[i]? = some k → ∃ kv, ksv[i]? = some kv ∧ ERel K M k kv := by
  intro i k hk
  induction ks generalizing ksv i with
  | nil => simp at hk
  | cons e es ih =>
    cases h with
    | cons he hs =>
      cases i with
      | zero => simp at hk; subst hk; exact ⟨_, rfl, he⟩
      | succ i => exact ih hs (by simpa using hk)

theorem ERels.nth_r {M : Mem} {ks ksv : List RExpr} (h : ERels K M ks ksv) :
    ∀ {i : Nat} {kv : RExpr}, ksv[i]? = some kv → ∃ k, ks[i]? = some k ∧ ERel K M k kv := by
  intro i kv hk
  induction ks generalizing ksv i with
  | nil => cases h; simp at hk
  | cons e es ih =>
    cases h with
    | cons he hs =>
      cases i with
      | zero => simp at hk; subst hk; exact ⟨_, rfl, he⟩
      | succ i => exact ih hs (by simpa using hk)

theorem ERels.set_at {M M' : Mem} (hk : PKeep K M M') {ks ksv : List RExpr} (h : ERels K M ks ksv) {k kv : RExpr}
    (he : ERel K M' k kv) : ∀ i, ERels K M' (ks.set i k) (ksv.set i kv) := by
  induction ks generalizing ksv with
  | nil => intro i; cases h; exact .nil
  | cons e es ih =>
    cases h with
    | cons he' hs =>
      intro i
      cases i with
      | zero => exact .cons he (hs.pkeep hk)
      | succ i => exact .cons (he'.pkeep hk) (ih hs i)

mutual
theorem ERel.rfragOK_eq {M : Mem} {e ev : RExpr} : ERel K M e ev → rfragOK ev = rfragOK e
  | .src _ => rfl
  | .val _ _ => by simp [rfragOK]
  | .loc _ _ => by simp [rfragOK]
  | .held _ _ => by simp [rfragOK]
  | .op _ _ hs => by simp only [rfragOK, ERels.rfragList_eq hs]
  | .seqd _ _ _ h => by simp only [rfragOK, ERel.rfragOK_eq h]
  | .hole _ => by simp [rfragOK]
  | .pend _ h => by simp only [rfragOK, ERel.rfragOK_eq h]

theorem ERels.rfragList_eq {M : Mem} {es esv : List RExpr} : ERels K M es esv → rfragList esv = rfragList es
  | .nil => rfl
  | .cons h hs => by simp only [rfragList, ERel.rfragOK_eq h, ERels.rfragList_eq hs]
end

theorem rfragList_getA : ∀ {ks : List RExpr} {i : Nat} {k : RExpr}, rfragList ks = true → ks[i]? = some k →
    rfragOK k = true
  | [], _, _, _, e => by simp at e
  | _ :: _, 0, _, h, e => by
    simp only [rfragList, Bool.and_eq_true] at h; simp at e; subst e; exact h.1
  | _ :: _, _ + 1, _, h, e => by
    simp only [rfragList, Bool.and_eq_true] at h; exact rfragList_getA h.2 (by simpa using e)

/-- An evaluation position of an expression of the fragment is of the fragment. -/
theorem rfragOK_plug {e r r' e' : RExpr} (hp : Plug e r r' e') (h : rfragOK e = true) : rfragOK r = true := by
  induction hp with
  | here => exact h
  | kid hi _ ih =>
    simp only [rfragOK, Bool.and_eq_true] at h; exact ih (rfragList_getA h.2 hi)
  | seqd _ ih => simp only [rfragOK, Bool.and_eq_true] at h; exact ih h.2
  | pend _ ih => simp only [rfragOK] at h; exact ih h

/-- **No call is ready in the fragment**: it has no call nor builtin. -/
theorem not_callReadyIn {r : RExpr} (h : rfragOK r = true) : ¬ CallReadyIn r := by
  rintro (⟨f, args, fty, gen, ty, kids, x, e', hp, -⟩ | ⟨b, args, nm, fe, ty, kids, x, e', -, hp, -⟩)
  · have := rfragOK_plug hp h; simp [rfragOK, NodeOK', NodeOK] at this
  · have := rfragOK_plug hp h; simp [rfragOK, NodeOK', NodeOK] at this

end

/-! ### Pending stores -/

section
variable {K : List Nat} {X : Ctx}

theorem RedSim.pendFire {st e m blk} (h₁ : m.blocks st.blk = some blk) (h₂ : blk.alive) :
    RedSim K X (.pend st e) m e (m.update st.blk (Mem.setBytes blk st.off st.bytes)) := by
  intro V rv hM hE _ _ _
  cases hE with
  | pend hs he =>
    obtain ⟨e₁, e₂, -, hsb⟩ := hs
    obtain ⟨cs, hvb, hcs, hw⟩ := hM.blocks_some h₁
    have hk : MemKeep m (m.update st.blk (Mem.setBytes blk st.off st.bytes)) :=
      MemKeep.update h₁ rfl (fun _ => rfl) id (fun a o => ⟨a, o⟩)
    refine ⟨_, _, .pendFire (blk := { blk with contents := cs }) (by rw [e₁]; exact hvb) h₂, ?_, he.pkeep hk.pkeep, hk.pkeep⟩
    rw [e₁, e₂]
    exact hM.update_blk h₁ rfl rfl rfl rfl rfl (BlkRel.setBytes hcs hw hsb)

theorem RedProg.pendFire {st e m blk} (h₁ : m.blocks st.blk = some blk) (h₂ : blk.alive) :
    RedProg K X (.pend st e) m := by
  intro M r hM hE _
  cases hE with
  | pend hs _ =>
    obtain ⟨e₁, -, -, -⟩ := hs
    rw [e₁] at h₁
    obtain ⟨blk', cs, hb', rfl, -, -⟩ := hM.blocks_some' h₁
    exact ⟨_, _, .pendFire hb' h₂⟩

theorem RedSim.pendLift {n ty} {kids : List RExpr} {i : Nat} {st k m} (h₁ : liftThrough n = true) (h₂ : kids[i]? = some (.pend st k)) :
    RedSim K X (.op n ty kids) m (.pend st (.op n ty (kids.set i k))) m := by
  intro V rv hM hE _ _ _
  obtain ⟨ksv, rfl, hs⟩ := hE.op_l
  obtain ⟨kv, hkv, hk⟩ := hs.nth_l h₂
  cases hk with
  | pend hp hk' =>
    exact ⟨_, _, .pendLift h₁ hkv, hM, ERel.pend hp (.op n ty (hs.set_at (PKeep.refl K m) hk' i)), PKeep.refl K m⟩

theorem RedProg.pendLift {n ty} {kids : List RExpr} {i : Nat} {st k m} (h₁ : liftThrough n = true) (h₂ : kids[i]? = some (.pend st k)) :
    RedProg K X (.op n ty kids) m := by
  intro M r hM hE _
  obtain ⟨ks, rfl, hs⟩ := hE.op_r
  obtain ⟨k', hk', hk⟩ := hs.nth_r h₂
  cases hk with
  | pend _ _ => exact ⟨_, _, .pendLift h₁ hk'⟩

theorem RedSim.pendLiftSeqd {n ty fp st e m} (h₁ : liftSeqd n = true) :
    RedSim K X (.seqd n ty fp (.pend st e)) m (.pend st (.seqd n ty fp e)) m := by
  intro V rv hM hE _ _ _
  cases hE with
  | seqd _ _ _ hk =>
    cases hk with
    | pend hp hk' => exact ⟨_, _, .pendLiftSeqd h₁, hM, ERel.pend hp (.seqd n ty fp hk'), PKeep.refl K m⟩

theorem RedProg.pendLiftSeqd {n ty fp st e m} (h₁ : liftSeqd n = true) :
    RedProg K X (.seqd n ty fp (.pend st e)) m := by
  intro M r hM hE _
  cases hE with
  | seqd _ _ _ hk =>
    cases hk with
    | pend _ _ => exact ⟨_, _, .pendLiftSeqd h₁⟩

/-! ### A held read given up: never in the fragment, which has no call -/

theorem RedSim.compoundDrop {n ty k₀ r bs m l} (_h₁ : compoundLhs n = some l) (h₂ : CallReadyIn r) :
    RedSim K X (.op n ty [k₀, r, .val (.agg bs) []]) m (.op n ty [k₀, r]) m := by
  intro V rv _ _ hf _ _
  simp only [rfragOK, rfragList, Bool.and_eq_true] at hf
  exact absurd h₂ (not_callReadyIn hf.2.2.1)

theorem RedProg.compoundDrop {n ty k₀ r bs m l} (_h₁ : compoundLhs n = some l) (h₂ : CallReadyIn r) :
    RedProg K X (.op n ty [k₀, r, .val (.agg bs) []]) m := by
  intro M r₀ _ hE hf
  have hf' := (ERel.rfragOK_eq hE).trans hf
  simp only [rfragOK, rfragList, Bool.and_eq_true] at hf'
  exact absurd h₂ (not_callReadyIn hf'.2.2.1)

end

/-! ### Reads that leave the memory as it is (`Red.compoundRead`) -/

section
variable {K : List Nat} {X : Ctx}

/-- `m'` has every block of `m`, with the same contents. -/
def CKeep (m m' : Mem) : Prop :=
  ∀ x blk, m.blocks x = some blk → ∃ blk', m'.blocks x = some blk' ∧ blk'.contents = blk.contents

theorem CKeep.refl (m : Mem) : CKeep m m := fun _ blk h => ⟨blk, h, rfl⟩

theorem CKeep.trans {m₁ m₂ m₃ : Mem} (h₁ : CKeep m₁ m₂) (h₂ : CKeep m₂ m₃) : CKeep m₁ m₃ := by
  intro x blk h
  obtain ⟨b₂, h₂', e₂⟩ := h₁ x blk h
  obtain ⟨b₃, h₃', e₃⟩ := h₂ x b₂ h₂'
  exact ⟨b₃, h₃', e₃.trans e₂⟩

theorem ckeep_update {m : Mem} {x : BlockId} {blk blk' : Block} (hx : m.blocks x = some blk)
    (hc : blk'.contents = blk.contents) : CKeep m (m.update x blk') := by
  intro y B hy
  by_cases e : y = x
  · subst e; rw [hx] at hy; cases hy; exact ⟨blk', by simp [Mem.update], hc⟩
  · exact ⟨B, by simp [Mem.update, e, hy], rfl⟩

theorem ckeep_of_blocks {m m' : Mem} (h : m'.blocks = m.blocks) : CKeep m m' :=
  fun _ blk hb => ⟨blk, by rw [h]; exact hb, rfl⟩

theorem ckeep_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) : CKeep m m' := by
  cases h with
  | known => exact CKeep.refl m
  | fresh hb _ _ _ => exact ckeep_update hb rfl

theorem ckeep_revealDead {m m' : Mem} {q : Ptr} (h : RevealDead m q m') : CKeep m m' := by
  cases h with
  | known => exact CKeep.refl m
  | fresh hb _ _ _ => exact ckeep_update hb rfl
  | none => exact CKeep.refl m
  | other => exact CKeep.refl m

theorem ckeep_expose {m m' : Mem} {b : BlockId} {a : Nat} (h : Expose m b m' a) : CKeep m m' := by
  cases h with
  | mk hr hb => exact (ckeep_reveal hr).trans (ckeep_update hb rfl)

theorem ckeep_ptrToInt {m m' : Mem} {q : Ptr} {v : BitVec 64} (h : PtrToInt m q m' v) : CKeep m m' := by
  cases h with
  | blk _ _ he => exact ckeep_expose he
  | addr => exact CKeep.refl m
  | amb he => exact ckeep_expose he

theorem ckeep_revealPtr {m m' : Mem} {q : Ptr} (h : RevealPtr m q m') : CKeep m m' := by
  cases h with
  | blk hr => exact ckeep_reveal hr
  | addr => exact CKeep.refl m
  | amb hr => exact ckeep_reveal hr

theorem ckeep_exposeFrags {m m' : Mem} {bs : List AByte} (h : ExposeFrags m bs m') : CKeep m m' := by
  induction h with
  | nil => exact CKeep.refl _
  | fragLive _ hp _ ih => exact (ckeep_ptrToInt hp).trans ih
  | fragDead _ hd _ ih => exact (ckeep_revealDead hd).trans ih
  | other _ _ ih => exact ih

theorem ckeep_revealFrags {m m' : Mem} {bs : List AByte} (h : RevealFrags m bs m') : CKeep m m' := by
  induction h with
  | nil => exact CKeep.refl _
  | fragLive _ hp _ ih => exact (ckeep_revealPtr hp).trans ih
  | fragDead _ hd _ ih => exact (ckeep_revealDead hd).trans ih
  | other _ _ ih => exact ih

theorem ckeep_decode {m m' : Mem} {c : Chunk} {bs : List AByte} {v : Val} (h : Decode m c bs m' v) : CKeep m m' := by
  cases h with
  | ptrWhole => exact CKeep.refl m
  | ptrInts _ hr => exact (ckeep_revealFrags hr).trans (ckeep_of_blocks rfl)
  | int he => exact ckeep_exposeFrags he
  | bool he => exact ckeep_exposeFrags he
  | flt he => exact ckeep_exposeFrags he
  | cplx he => exact ckeep_exposeFrags he
  | indet _ _ he => exact ckeep_exposeFrags he
  | ptrIndet _ hr => exact ckeep_revealFrags hr
  | fnWhole => exact CKeep.refl m
  | fnInts _ hr => exact ckeep_revealFrags hr
  | fnIndet _ hr => exact ckeep_revealFrags hr

theorem ckeep_load {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : Load m c al p b off m' v) : CKeep m m' := by
  cases h with
  | mk _ _ hd => exact (ckeep_of_blocks (PtrTo.commit_blocks m p true)).trans (ckeep_decode hd)

/-- Fragment-free bytes read as anything but a pointer: no change of memory, and the same value in any memory. -/
theorem exposeFrags_nofrag {m m' : Mem} {bs : List AByte} (h : ExposeFrags m bs m')
    (hn : ∀ o ∈ bs, ∀ p k, o ≠ .frag p k) : m' = m := by
  induction h with
  | nil => rfl
  | fragLive _ _ _ _ => exact absurd rfl (hn _ List.mem_cons_self _ _)
  | fragDead _ _ _ _ => exact absurd rfl (hn _ List.mem_cons_self _ _)
  | other _ _ ih => exact ih (fun o ho => hn o (List.mem_cons_of_mem _ ho))

theorem exposeFrags_self (m : Mem) : ∀ (bs : List AByte), (∀ o ∈ bs, ∀ p k, o ≠ .frag p k) → ExposeFrags m bs m
  | [], _ => .nil
  | o :: bs, hn => .other (fun p i e => hn o List.mem_cons_self p i e)
      (exposeFrags_self m bs (fun o' ho => hn o' (List.mem_cons_of_mem _ ho)))

theorem intByte_nofrag {o : AByte} (hn : ∀ p k, o ≠ .frag p k) (m m' : Mem) : intByte m o = intByte m' o := by
  cases o with
  | frag p k => exact absurd rfl (hn p k)
  | _ => rfl

theorem intBytes_nofrag (m m' : Mem) : ∀ {bs : List AByte}, (∀ o ∈ bs, ∀ p k, o ≠ .frag p k) →
    intBytes m bs = intBytes m' bs
  | [], _ => rfl
  | o :: bs, hn => by
    have ih := intBytes_nofrag m m' (bs := bs) (fun o' ho => hn o' (List.mem_cons_of_mem _ ho))
    simp only [intBytes, List.mapM_cons] at ih ⊢
    rw [intByte_nofrag (hn o List.mem_cons_self) m m', ih]

theorem intAByte_nofrag (m m' : Mem) {bs : List AByte} (hn : ∀ o ∈ bs, ∀ p k, o ≠ .frag p k) :
    bs.map m.intAByte = bs.map m'.intAByte := by
  apply List.map_congr_left
  intro o ho
  simp only [intAByte, intByte_nofrag (hn o ho) m m']

theorem decode_nofrag {m m₁ : Mem} {c : Chunk} {bs : List AByte} {v : Val} (hd : Decode m c bs m₁ v)
    (h₁ : c ≠ .ptr) (h₂ : c ≠ .fnPtr) (hn : ∀ o ∈ bs, ∀ p k, o ≠ .frag p k) :
    m₁ = m ∧ ∀ n : Mem, Decode n c bs n v := by
  cases hd with
  | ptrWhole => exact absurd rfl h₁
  | ptrInts => exact absurd rfl h₁
  | int he hi =>
    obtain rfl := exposeFrags_nofrag he hn
    exact ⟨rfl, fun n => .int (exposeFrags_self n _ hn) (by rw [intBytes_nofrag n m₁ hn]; exact hi)⟩
  | bool he hi hv =>
    obtain rfl := exposeFrags_nofrag he hn
    exact ⟨rfl, fun n => .bool (exposeFrags_self n _ hn) (by rw [intBytes_nofrag n m₁ hn]; exact hi) hv⟩
  | flt he hi =>
    obtain rfl := exposeFrags_nofrag he hn
    exact ⟨rfl, fun n => .flt (exposeFrags_self n _ hn) (by rw [intBytes_nofrag n m₁ hn]; exact hi)⟩
  | cplx he hi =>
    obtain rfl := exposeFrags_nofrag he hn
    exact ⟨rfl, fun n => .cplx (exposeFrags_self n _ hn) (by rw [intBytes_nofrag n m₁ hn]; exact hi)⟩
  | indet hc hc' he hi =>
    obtain rfl := exposeFrags_nofrag he hn
    refine ⟨rfl, fun n => ?_⟩
    rw [← intAByte_nofrag n m₁ hn]
    exact .indet hc hc' (exposeFrags_self n _ hn) (by rw [intBytes_nofrag n m₁ hn]; exact hi)
  | ptrIndet => exact absurd rfl h₁
  | fnWhole => exact absurd rfl h₂
  | fnInts => exact absurd rfl h₂
  | fnIndet => exact absurd rfl h₂

theorem decode_whole {m m₁ : Mem} {c : Chunk} {bs : List AByte} {v : Val} {q : Ptr} (hd : Decode m c bs m₁ v)
    (hc : c = .ptr ∨ c = .fnPtr) (hw : wholePtr bs = some q) : m₁ = m ∧ v = .ptr q := by
  cases hd with
  | ptrWhole h => rw [hw] at h; cases h; exact ⟨rfl, rfl⟩
  | fnWhole h => rw [hw] at h; cases h; exact ⟨rfl, rfl⟩
  | ptrInts h => rw [hw] at h; cases h
  | ptrIndet h => rw [hw] at h; cases h
  | fnInts h => rw [hw] at h; cases h
  | fnIndet h => rw [hw] at h; cases h
  | int => simp at hc
  | bool => simp at hc
  | flt => simp at hc
  | cplx => simp at hc
  | indet h₁ h₂ => rcases hc with rfl | rfl <;> contradiction

/-- **A commitment that changes nothing changes nothing in the view.** -/
theorem MRel.commit_fix {M V : Mem} (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) (e : M.commit p true = M) :
    V.commit pv true = V := by
  rcases hp with ⟨rfl, hnk⟩ | ⟨b₁, b₂, i, s, rfl, -, -, rfl⟩
  · cases p with
    | amb b₁ b₂ i s =>
      have hk : ¬ InK M K i := hnk _ _ _ _ rfl
      have hc : M.choiceOf i ≠ none := by
        intro hn
        simp only [Mem.commit, hn, ite_true] at e
        have e' := congrArg (fun m : Mem => m.ambChoice (M.ambRep i)) e
        simp only [ite_true] at e'
        rw [show M.ambChoice (M.ambRep i) = M.choiceOf i from rfl, hn] at e'
        cases e'
      show (if V.choiceOf i = none then _ else V) = V
      rw [h.choice i hk, ite_eq_right hc]
    | _ => rfl
  · rfl

theorem bytes_nofrag_eq {M : Mem} {blk : Block} {cs : Nat → AByte} (hcs : ∀ j, ByteRel K M (blk.contents j) (cs j))
    {off n : Nat} (hn : ∀ o ∈ getBytes blk off n, ∀ p k, o ≠ .frag p k) :
    getBytes { blk with contents := cs } off n = getBytes blk off n := by
  simp only [getBytes]
  apply List.map_congr_left
  intro i hi
  have hm : blk.contents (off + i) ∈ getBytes blk off n := List.mem_map.2 ⟨i, hi, rfl⟩
  rcases hcs (off + i) with ⟨e, -⟩ | ⟨p, pv, k, e₁, -, -⟩
  · exact e.symm
  · exact absurd e₁ (hn _ hm p k)

/-- A `Load` that leaves the memory as it is, of bytes held as they are
(`heldBytes`: a pointer copied whole, or none a fragment), is one in the
view that leaves it as it is. -/
theorem MRel.load_fix (hpl : PlIff K) {M V : Mem} (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv)
    {c : Chunk} {al b off : Nat} {M₁ : Mem} {x : Val} {blk : Block}
    (hL : Load M c al p b off M₁ x) (e : M₁ = M) (hb : M.blocks b = some blk)
    (hd : c = .ptr ∨ c = .fnPtr → ∃ q, wholePtr (getBytes blk off c.size) = some q)
    (hn : c ≠ .ptr → c ≠ .fnPtr → ∀ o ∈ getBytes blk off c.size, ∀ p k, o ≠ .frag p k) :
    ∃ xv, Load V c al pv b off V xv ∧ (xv = x ∨ ∃ q qv, x = .ptr q ∧ xv = .ptr qv) := by
  cases hL with
  | mk hr hb' hdec =>
    rw [hb] at hb'; cases hb'
    have hr' := h.resolve0 (hpl _ _ h) hp hr
    obtain ⟨cs, hvb, hcs, hw⟩ := h.blocks_some hb
    by_cases hc : c = .ptr ∨ c = .fnPtr
    · obtain ⟨q, hq⟩ := hd hc
      obtain ⟨e₁, rfl⟩ := decode_whole hdec hc hq
      have hfix := h.commit_fix hp (e₁.symm.trans e)
      have hq8 : wholePtr (getBytes blk off 8) = some q := by
        rcases hc with rfl | rfl <;> exact hq
      obtain ⟨qv, hqv⟩ : ∃ qv, wholePtr (getBytes { blk with contents := cs } off 8) = some qv := by
        rcases hw off with ⟨h₁, -⟩ | ⟨q', qv, -, h₂, -⟩
        · rw [hq8] at h₁; cases h₁
        · exact ⟨qv, h₂⟩
      rcases hc with rfl | rfl
      · exact ⟨_, .mk (m' := V) hr' hvb (by rw [hfix]; exact .ptrWhole hqv), .inr ⟨_, _, rfl, rfl⟩⟩
      · exact ⟨_, .mk (m' := V) hr' hvb (by rw [hfix]; exact .fnWhole hqv), .inr ⟨_, _, rfl, rfl⟩⟩
    · have h₁ : c ≠ .ptr := fun e' => hc (.inl e')
      have h₂ : c ≠ .fnPtr := fun e' => hc (.inr e')
      obtain ⟨e₁, hall⟩ := decode_nofrag hdec h₁ h₂ (hn h₁ h₂)
      have hfix := h.commit_fix hp (e₁.symm.trans e)
      refine ⟨x, .mk (m' := V) hr' hvb ?_, .inl rfl⟩
      rw [hfix, bytes_nofrag_eq hcs (hn h₁ h₂)]
      exact hall V

theorem LoadV.not_pick_fix {M M₁ : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {x : Val}
    {xs : List (BitVec 8)} {m₀ : Mem} (hpk : PickAt M b off xs m₀) (hL : Load m₀ c al p b off M₁ x)
    (e : M₁ = M) : False := by
  cases hpk with
  | @mk blk hb _ _ hu =>
    obtain ⟨i, hi, hu⟩ := hu
    obtain ⟨B, hB, hBc⟩ := ckeep_load hL b (setBytes blk off (fillUndef (getBytes blk off xs.length) xs)) (by simp [Mem.update])
    subst e
    rw [hb] at hB; cases hB
    rw [setBytes_fill] at hBc
    have e' := congrFun hBc (off + i)
    simp only [fillAt] at e'
    rw [ite_eq_left ⟨by omega, by omega, hu⟩] at e'
    rw [hu] at e'
    cases e'

/-- **A scalar read that leaves the memory as it is, in the view**
(`Red.compoundRead`'s `m₁ = m`). -/
theorem MRel.loadV_fix (hpl : PlIff K) {M V : Mem} (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv)
    {c : Chunk} {al b off : Nat} {M₁ : Mem} {x : Val} {blk : Block}
    (hl : M.LoadV c al p b off M₁ x) (e : M₁ = M) (hb : M.blocks b = some blk)
    (hd : c = .ptr ∨ c = .fnPtr → ∃ q, wholePtr (getBytes blk off c.size) = some q)
    (hn : c ≠ .ptr → c ≠ .fnPtr → ∀ o ∈ getBytes blk off c.size, ∀ p k, o ≠ .frag p k) :
    ∃ xv, V.LoadV c al pv b off V xv := by
  obtain ⟨cs, hvb, hcs, -⟩ := h.blocks_some hb
  cases hl with
  | char hc =>
    cases hc with
    | load hL hv =>
      obtain ⟨xv, hL', hx⟩ := h.load_fix hpl hp hL e hb hd hn
      refine ⟨xv, .char (.load hL' ?_)⟩
      rcases hx with rfl | ⟨q, qv, -, rfl⟩
      · exact hv
      · simp
    | regLike hL hb' hrl =>
      rw [hb] at hb'; cases hb'
      obtain ⟨xv, hL', hx⟩ := h.load_fix hpl hp hL e hb hd hn
      rcases hx with rfl | ⟨q, qv, h₁, -⟩
      · exact ⟨_, .char (.regLike hL' hvb hrl)⟩
      · cases h₁
    | undef hL hb' hu =>
      rw [hb] at hb'; cases hb'
      obtain ⟨xv, hL', hx⟩ := h.load_fix hpl hp hL e hb hd hn
      rcases hx with rfl | ⟨q, qv, h₁, -⟩
      · exact ⟨_, .char (.undef hL' hvb (fun h' => hu ((ByteRel.undef_iff (hcs off)).2 h')))⟩
      · cases h₁
    | pick _ hb' _ hu =>
      rename_i blk₀ m' x₀
      exfalso
      have e' := congrArg (fun m : Mem => m.blocks b) e
      simp only [Mem.update, ite_true, hb'] at e'
      have := congrArg (fun B : Block => B.contents off) (Option.some.inj e')
      rw [setBytes_contents_in (Nat.le_refl _) (by simp), hu] at this
      simp at this
  | wide _ _ _ hpk hL => exact (LoadV.not_pick_fix hpk hL e).elim
  | other hc hL hw =>
    obtain ⟨xv, hL', hx⟩ := h.load_fix hpl hp hL e hb hd hn
    refine ⟨xv, .other hc hL' fun hwd hind => ?_⟩
    rcases hx with rfl | ⟨q, qv, -, rfl⟩
    · obtain ⟨blk', hb', hr⟩ := hw hwd hind
      rw [hb] at hb'; cases hb'
      refine ⟨_, hvb, ?_⟩
      rcases hr with hr | hr
      · exact .inl hr
      · exact .inr fun i hi h' => hr i hi ((ByteRel.undef_iff (hcs _)).2 h')
    · simp [Val.Indet] at hind

/-- **Related operands of the fragment are both evaluated or neither.** -/
theorem ERel.done_none {M : Mem} {e ev : RExpr} (h : ERel K M e ev) (hd : e.done = none) : ev.done = none := by
  cases h <;> simp_all [RExpr.done]

theorem earlyOk_op_frag {n : ExprNode} (hn : NodeOK n = true) (c : Bool) (ty : QualType) (ks : List RExpr) :
    RExpr.earlyOk c (.op n ty ks) = ((liftThrough n || liftSeqd n && seqRestEarlyOk c n) && earlyOkList c ks) := by
  cases n <;> (try simp [NodeOK] at hn) <;> simp [RExpr.earlyOk, vmKids, vmStride, liftThrough, liftSeqd]

mutual
/-- **Related expressions of the fragment are alike for `RExpr.earlyOk`.** -/
theorem ERel.earlyOk_eq {M : Mem} (c : Bool) {e ev : RExpr} : ERel K M e ev → rfragOK e = true →
    ev.earlyOk c = e.earlyOk c
  | .src _, _ => rfl
  | .val _ _, _ => by simp [RExpr.earlyOk]
  | .loc _ _, _ => by simp [RExpr.earlyOk]
  | .held _ _, _ => by simp [RExpr.earlyOk]
  | .op n ty hs, hf => by
    simp only [rfragOK, Bool.and_eq_true, NodeOK'] at hf
    rw [earlyOk_op_frag hf.1.1, earlyOk_op_frag hf.1.1, ERels.earlyOkList_eq c hs hf.2]
  | .seqd _ _ _ h, hf => by
    simp only [rfragOK, Bool.and_eq_true] at hf
    simp only [RExpr.earlyOk]; exact ERel.earlyOk_eq c h hf.2
  | .hole _, _ => rfl
  | .pend _ h, hf => by
    simp only [rfragOK] at hf
    simp only [RExpr.earlyOk]; exact ERel.earlyOk_eq c h hf

theorem ERels.earlyOkList_eq {M : Mem} (c : Bool) {es esv : List RExpr} : ERels K M es esv → rfragList es = true →
    earlyOkList c esv = earlyOkList c es
  | .nil, _ => rfl
  | .cons h hs, hf => by
    simp only [rfragList, Bool.and_eq_true] at hf
    simp only [earlyOkList, ERel.earlyOk_eq c h hf.1, ERels.earlyOkList_eq c hs hf.2]
end

/-- The bytes a compound assignment holds, real against the view's. -/
theorem heldBytes_rel {M : Mem} {blk : Block} {cs : Nat → AByte} (hcs : ∀ j, ByteRel K M (blk.contents j) (cs j))
    (hw : ∀ o, WholeRel K M (getBytes blk o 8) (getBytes { blk with contents := cs } o 8))
    {c : Chunk} {off : Nat} {bs : List AByte} (hh : heldBytes c (getBytes blk off c.size) = some bs)
    (hn : c ≠ .ptr → c ≠ .fnPtr → ∀ o ∈ getBytes blk off c.size, ∀ p k, o ≠ .frag p k) :
    ∃ bsv, heldBytes c (getBytes { blk with contents := cs } off c.size) = some bsv ∧ StoreBytes K M bs bsv := by
  by_cases hc : c = .ptr ∨ c = .fnPtr
  · have hq : ∃ q, wholePtr (getBytes blk off 8) = some q ∧ bs = getBytes blk off 8 := by
      rcases hc with rfl | rfl <;>
      · simp only [heldBytes, Option.map_eq_some_iff] at hh
        obtain ⟨q, hq, rfl⟩ := hh
        exact ⟨q, hq, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hq
    rcases hw off with ⟨h₁, -⟩ | ⟨q', qv, h₁, h₂, hpq⟩
    · rw [hq] at h₁; cases h₁
    rw [hq] at h₁; cases h₁
    refine ⟨getBytes { blk with contents := cs } off 8, ?_, .inr ⟨q, qv, hpq, wholePtr_some hq, wholePtr_some h₂⟩⟩
    rcases hc with rfl | rfl <;> simp [heldBytes, Chunk.size, h₂]
  · have h₁ : c ≠ .ptr := fun e' => hc (.inl e')
    have h₂ : c ≠ .fnPtr := fun e' => hc (.inr e')
    rw [bytes_nofrag_eq hcs (hn h₁ h₂)]
    refine ⟨bs, hh, .inl ⟨rfl, ?_⟩⟩
    have : heldBytes c (getBytes blk off c.size) = some (getBytes blk off c.size) := by
      cases c <;> first | rfl | exact absurd rfl h₁ | exact absurd rfl h₂
    rw [this] at hh; cases hh
    exact hn h₁ h₂

/-- `Red.compoundRead`, real to view. `hnofrag`: the bytes read as
anything but a pointer are none a pointer's fragment (a pointer chunk
holds only a pointer copied whole, `heldBytes`). -/
theorem RedSim.compoundRead {n ty p f₁ r m l c al b off m₁ x blk bs} (h₁ : compoundLhs n = some l)
    (h₂ : l.ty.quals.volatile = false) (h₃ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al))
    (h₄ : r.done = none) (h₅ : r.earlyOk true = true) (_h₆ : ¬ CallReadyIn r) (h₇ : m.LoadV c al p b off m₁ x)
    (h₈ : m₁ = m) (h₉ : m.blocks b = some blk) (h₁₀ : heldBytes c (Mem.getBytes blk off c.size) = some bs)
    (hnofrag : c ≠ .ptr → c ≠ .fnPtr → ∀ o ∈ Mem.getBytes blk off c.size, ∀ p k, o ≠ .frag p k) :
    RedSim K X (.op n ty [.loc p f₁, r]) m (.op n ty [.loc p f₁, r, .val (.agg bs) []]) m := by
  intro V rv hM hE hf _ _
  obtain ⟨kv₁, kv₂, rfl, hk₁, hk₂⟩ := hE.op2_l
  obtain ⟨pv, rfl, hp⟩ := hk₁.loc_l
  have hfr : rfragOK r = true := by
    simp only [rfragOK, rfragList, Bool.and_eq_true] at hf; exact hf.2.2.1
  obtain ⟨cs, hvb, hcs, hw⟩ := hM.blocks_some h₉
  have hd : c = .ptr ∨ c = .fnPtr → ∃ q, wholePtr (getBytes blk off c.size) = some q := by
    intro hc
    rcases hc with rfl | rfl <;>
    · simp only [heldBytes, Option.map_eq_some_iff] at h₁₀
      obtain ⟨q, hq, -⟩ := h₁₀
      exact ⟨q, hq⟩
  obtain ⟨xv, hl'⟩ := hM.loadV_fix (plIff K) hp h₇ h₈ h₉ hd hnofrag
  obtain ⟨bsv, hbv, hsb⟩ := heldBytes_rel hcs hw h₁₀ hnofrag
  refine ⟨_, _, .compoundRead h₁ h₂ h₃ (hk₂.done_none h₄) (by rw [hk₂.earlyOk_eq true hfr]; exact h₅)
    (not_callReadyIn (by rw [hk₂.rfragOK_eq]; exact hfr)) hl' rfl hvb hbv, hM,
    .op n ty (.cons (.loc f₁ hp) (.cons hk₂ (.cons (.held [] hsb) .nil))), PKeep.refl K m⟩

end

/-! ### A compound assignment with its read held -/

section
variable {K : List Nat} {X : Ctx}

theorem arithFltOf_int {T : Target} {k : ArithKind} (hk : IntArith k = true) : arithFltOf T k = none := by
  cases k <;> simp_all [IntArith, arithFltOf]

/-- The step of a compound assignment of the fragment with its operands evaluated, real to view. -/
theorem simC_compound2 {n ty p f₁ y f₂ m v fp m' l} (hl : compoundLhs n = some l) (hn : NodeOK n = true)
    (h : Red X (.op n ty [.loc p f₁, .val y f₂]) m (.val v fp) m') :
    RedSimC K X (.op n ty [.loc p f₁, .val y f₂]) m (.val v fp) m' := by
  cases n <;> simp [compoundLhs] at hl <;> simp [NodeOK] at hn
  · cases h with
    | compound h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => exact RedSimC.compound h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    | fcompound _ _ _ _ _ h₆ => rw [arithFltOf_int (by simp_all)] at h₆; cases h₆
  · cases h with
    | ptrCompound h₁ h₂ h₃ h₄ h₅ h₆ h₇ => exact RedSimC.ptrCompound h₁ h₂ h₃ h₄ h₅ h₆ h₇

end


section
variable {K : List Nat} {X : Ctx}

theorem progV_compound2 {n ty p f₁ y f₂ m v fp m' l} (hl : compoundLhs n = some l) (hn : NodeOK n = true)
    (h : Red X (.op n ty [.loc p f₁, .val y f₂]) m (.val v fp) m') :
    RedProgV K X (.op n ty [.loc p f₁, .val y f₂]) m := by
  cases n <;> simp [compoundLhs] at hl <;> simp [NodeOK] at hn
  · cases h with
    | compound h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => exact RedProgV.compound h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    | fcompound _ _ _ _ _ h₆ => rw [arithFltOf_int (by simp_all)] at h₆; cases h₆
  · cases h with
    | ptrCompound h₁ h₂ h₃ h₄ h₅ h₆ h₇ => exact RedProgV.ptrCompound h₁ h₂ h₃ h₄ h₅ h₆ h₇

/-- What any step of a compound assignment with its read held makes first: the step
under the held read (`Red.compoundHeld`, or its store deferred). -/
theorem no_pend_held {p : Ptr} {y : Val} {bs : List AByte} {f₁ f₂ : Footprint} {i : Nat} {st : PendStore} {k : RExpr} :
    ([.loc p f₁, .val y f₂, .val (.agg bs) []] : List RExpr)[i]? ≠ some (.pend st k) := by
  rcases i with _ | _ | _ | i <;> simp

theorem view_held {n ty pv f₁ yv f₂ bsv V r₀ V₀} (hn : NodeOK n = true)
    (hr : Red X (.op n ty [.loc pv f₁, .val yv f₂, .val (.agg bsv) []]) V r₀ V₀) :
    ∃ l c al b off blkv r₁ V₁, compoundLhs n = some l ∧ accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) ∧
      V.Resolve (V.norm pv) c.size al b off ∧ V.blocks b = some blkv ∧
      Red X (.op n ty [.loc pv f₁, .val yv f₂]) (V.update b (Mem.setBytes blkv off bsv)) r₁ V₁ := by
  cases hr with
  | compoundHeld h₁ h₂ h₃ h₄ h₅ => exact ⟨_, _, _, _, _, _, _, _, h₁, h₂, h₃, h₄, h₅⟩
  | defer _ _ hr' =>
    cases hr' with
    | compoundHeld h₁ h₂ h₃ h₄ h₅ => exact ⟨_, _, _, _, _, _, _, _, h₁, h₂, h₃, h₄, h₅⟩
  | pendLift _ hk => exact (no_pend_held hk).elim
  | compoundDrop _ hc => exact absurd hc (not_callReadyIn (by simp [rfragOK]))
  | vmCompoundStrideHeld => simp [NodeOK] at hn

end


section
variable {K : List Nat} {X : Ctx}

theorem RedSimC.compoundHeld {n ty p f₁ y f₂ bs m l c al b off blk v fp m'} (h₁ : compoundLhs n = some l)
    (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al)) (h₃ : m.Resolve (m.norm p) c.size al b off)
    (h₄ : m.blocks b = some blk)
    (h₅ : Red X (.op n ty [.loc p f₁, .val y f₂]) (m.update b (Mem.setBytes blk off bs)) (.val v fp) m') :
    RedSimC K X (.op n ty [.loc p f₁, .val y f₂, .val (.agg bs) []]) m (.val v fp) m' := by
  intro V rv hM hE hf hsl
  obtain ⟨ksv, rfl, hs⟩ := hE.op_l
  obtain ⟨k₁, ksv, rfl, hk₁, hs⟩ := hs.cons_l
  obtain ⟨k₂, ksv, rfl, hk₂, hs⟩ := hs.cons_l
  obtain ⟨k₃, ksv, rfl, hk₃, hs⟩ := hs.cons_l
  obtain rfl := hs.nil_l
  obtain ⟨pv, rfl, hp⟩ := hk₁.loc_l
  obtain ⟨bsv, rfl, hsb⟩ : ∃ bsv, k₃ = .val (.agg bsv) [] ∧ StoreBytes K m bs bsv := by
    rcases hk₃.val_l with ⟨vv, rfl, hv⟩ | ⟨bs', bsv, e, rfl, hsb⟩
    · rcases hv with ⟨rfl, hn⟩ | ⟨q, qv, e, -, -⟩
      · exact ⟨bs, rfl, .inl ⟨rfl, hn.2.2 bs rfl⟩⟩
      · cases e
    · cases e; exact ⟨bsv, rfl, hsb⟩
  obtain ⟨yv, rfl⟩ : ∃ yv, k₂ = .val yv f₂ := by
    rcases hk₂.val_l with ⟨vv, rfl, -⟩ | ⟨bs', bsv', -, rfl, -⟩ <;> exact ⟨_, rfl⟩
  have hnode : NodeOK n = true := by
    simp only [rfragOK, NodeOK', Bool.and_eq_true] at hf; exact hf.1.1
  have hfs : rfragOK (.op n ty [.loc p f₁, .val y f₂]) = true := by simpa [rfragOK, rfragList] using hf
  obtain ⟨cs, hvb, hcs, hw⟩ := hM.blocks_some h₄
  have hr' := hM.resolve0 (plIff K _ _ hM) hp h₃
  have hkm : MemKeep m (m.update b (Mem.setBytes blk off bs)) :=
    MemKeep.update h₄ rfl (fun _ => rfl) id (fun a o => ⟨a, o⟩)
  have hMs := hM.update_blk (blk' := Mem.setBytes blk off bs) h₄ rfl rfl rfl rfl rfl (BlkRel.setBytes hcs hw (off := off) hsb)
  have hEs : ERel K (m.update b (Mem.setBytes blk off bs)) (.op n ty [.loc p f₁, .val y f₂])
      (.op n ty [.loc pv f₁, .val yv f₂]) :=
    ERel.pkeep hkm.pkeep (.op n ty (.cons (.loc f₁ hp) (.cons hk₂ .nil)))
  have hsl' : RedInSlice X.L.target (X.L.enums X.act.unit) (.op n ty [.loc pv f₁, .val yv f₂]) → ∃ rv₀ V₀,
      Red X (.op n ty [.loc pv f₁, .val yv f₂]) (V.update b (Mem.setBytes { blk with contents := cs } off bsv)) rv₀ V₀ := by
    intro hin
    simp only [RedInSlice] at hin
    obtain ⟨_, _, hst⟩ := hsl (by
      refine ⟨fun k hk => ?_, hin.2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> rfl)
    obtain ⟨l', c', al', b', off', blkv', r₁, V₁, hl', ha', hr'', hb', hst'⟩ := view_held hnode hst
    rw [h₁] at hl'; cases hl'
    rw [h₂] at ha'; cases ha'
    obtain ⟨rfl, rfl⟩ := resolve_det hr' hr''
    rw [hvb] at hb'; cases hb'
    exact ⟨_, _, hst'⟩
  obtain ⟨rv', V', hst, hM', hE', hk'⟩ := simC_compound2 h₁ hnode h₅ _ _ hMs hEs hfs hsl'
  obtain ⟨vv, rfl⟩ : ∃ vv, rv' = .val vv fp := by
    rcases hE'.val_l with ⟨vv, rfl, -⟩ | ⟨_, _, -, rfl, -⟩ <;> exact ⟨_, rfl⟩
  exact ⟨_, V', .compoundHeld h₁ h₂ hr' hvb hst, hM', hE', hkm.pkeep.trans hk'⟩

theorem RedSim.compoundHeld {n ty p f₁ y f₂ bs m l c al b off blk v fp m'} (h₁ : compoundLhs n = some l)
    (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al)) (h₃ : m.Resolve (m.norm p) c.size al b off)
    (h₄ : m.blocks b = some blk)
    (h₅ : Red X (.op n ty [.loc p f₁, .val y f₂]) (m.update b (Mem.setBytes blk off bs)) (.val v fp) m') :
    RedSim K X (.op n ty [.loc p f₁, .val y f₂, .val (.agg bs) []]) m (.val v fp) m' :=
  (RedSimC.compoundHeld h₁ h₂ h₃ h₄ h₅).sim

theorem RedProgV.compoundHeld {n ty p f₁ y f₂ bs m l c al b off blk v fp m'} (h₁ : compoundLhs n = some l)
    (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al)) (h₃ : m.Resolve (m.norm p) c.size al b off)
    (h₄ : m.blocks b = some blk)
    (h₅ : Red X (.op n ty [.loc p f₁, .val y f₂]) (m.update b (Mem.setBytes blk off bs)) (.val v fp) m') :
    RedProgV K X (.op n ty [.loc p f₁, .val y f₂, .val (.agg bs) []]) m := by
  intro M r hM hE hf
  obtain ⟨ks, rfl, hs⟩ := hE.op_r
  obtain ⟨k₁, ks, rfl, hk₁, hs⟩ := hs.cons_r
  obtain ⟨k₂, ks, rfl, hk₂, hs⟩ := hs.cons_r
  obtain ⟨k₃, ks, rfl, hk₃, hs⟩ := hs.cons_r
  obtain rfl := hs.nil_r
  obtain ⟨q, rfl, hq⟩ := hk₁.loc_r
  obtain ⟨bsr, rfl, hsb⟩ : ∃ bsr, k₃ = .val (.agg bsr) [] ∧ StoreBytes K M bsr bs := by
    rcases hk₃.val_r with ⟨u, rfl, hv⟩ | ⟨bs', bsv', rfl, e, hsb⟩
    · rcases hv with ⟨rfl, hn⟩ | ⟨q, qv, -, e, -⟩
      · exact ⟨bs, rfl, .inl ⟨rfl, hn.2.2 bs rfl⟩⟩
      · cases e
    · cases e; exact ⟨bs', rfl, hsb⟩
  obtain ⟨yr, rfl⟩ : ∃ yr, k₂ = .val yr f₂ := by
    rcases hk₂.val_r with ⟨u, rfl, -⟩ | ⟨bs', bsv', rfl, -, -⟩ <;> exact ⟨_, rfl⟩
  have hnode : NodeOK n = true := by
    simp only [rfragOK, NodeOK', Bool.and_eq_true] at hf; exact hf.1.1
  have hfs : rfragOK (.op n ty [.loc q f₁, .val yr f₂]) = true := by simpa [rfragOK, rfragList] using hf
  obtain ⟨blkr, cs, hbr, rfl, hcs, hw⟩ := hM.blocks_some' h₄
  have hrr := hM.resolve' (plIff K _ _ hM) hq h₃
  have hkm : MemKeep M (M.update b (Mem.setBytes blkr off bsr)) :=
    MemKeep.update hbr rfl (fun _ => rfl) id (fun a o => ⟨a, o⟩)
  have hMs := hM.update_blk (blk' := Mem.setBytes blkr off bsr) hbr rfl rfl rfl rfl rfl (BlkRel.setBytes hcs hw (off := off) hsb)
  have hEs : ERel K (M.update b (Mem.setBytes blkr off bsr)) (.op n ty [.loc q f₁, .val yr f₂])
      (.op n ty [.loc p f₁, .val y f₂]) :=
    ERel.pkeep hkm.pkeep (.op n ty (.cons (.loc f₁ hq) (.cons hk₂ .nil)))
  obtain ⟨v', fp', M', hst⟩ := progV_compound2 h₁ hnode h₅ _ _ hMs hEs hfs
  exact ⟨_, _, _, .compoundHeld h₁ h₂ hrr hbr hst⟩

theorem RedProg.compoundHeld {n ty p f₁ y f₂ bs m l c al b off blk v fp m'} (h₁ : compoundLhs n = some l)
    (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al)) (h₃ : m.Resolve (m.norm p) c.size al b off)
    (h₄ : m.blocks b = some blk)
    (h₅ : Red X (.op n ty [.loc p f₁, .val y f₂]) (m.update b (Mem.setBytes blk off bs)) (.val v fp) m') :
    RedProg K X (.op n ty [.loc p f₁, .val y f₂, .val (.agg bs) []]) m :=
  (RedProgV.compoundHeld h₁ h₂ h₃ h₄ h₅).prog

end

/-! ### Array decay -/

section
variable {K : List Nat} {X : Ctx}

theorem mapM_map_congr {α β : Type} (f : α → Option β) (g g' : Nat → α) (h : ∀ i, f (g i) = f (g' i)) :
    ∀ l : List Nat, (l.map g).mapM f = (l.map g').mapM f
  | [] => rfl
  | i :: l => by simp only [List.map_cons, List.mapM_cons, h i, mapM_map_congr f g g' h l]

/-- The saved bounds a decay reads are alike in the view. -/
theorem MRel.boundVal_eq {M V : Mem} (h : MRel K M V) (b : BlockId) : boundVal V b = boundVal M b := by
  rcases h.blocks b with ⟨h₁, h₂⟩ | ⟨blk, blkv, h₁, h₂, cs, rfl, hcs, -⟩
  · simp [boundVal, h₁, h₂]
  · unfold boundVal
    rw [h₁, h₂]
    simp only [getBytes]
    change ((List.mapM _ (List.map (fun i => cs (0 + i)) (List.range 8)) : Option (List (BitVec 8))) >>= _) =
      ((List.mapM _ (List.map (fun i => blk.contents (0 + i)) (List.range 8)) : Option (List (BitVec 8))) >>= _)
    rw [mapM_map_congr _ (fun i => cs (0 + i)) (fun i => blk.contents (0 + i)) (fun i => ?_)]
    rcases hcs (0 + i) with ⟨e, -⟩ | ⟨q, qv, k, e₁, e₂, -⟩
    · rw [e]
    · rw [e₁, e₂]

theorem vlaExact_eq {T : Target} {P : Program} {a : Act} {M V : Mem} (h : ∀ b, boundVal V b = boundVal M b)
    (t : CType) : vlaExact T P a V t = vlaExact T P a M t := by
  induction t using vlaExact.induct with
  | case1 e _ _ bnd ih => simp only [vlaExact, h, ih]
  | case2 e _ _ n ih => simp only [vlaExact, ih]
  | case3 t h₁ h₂ =>
    rw [vlaExact.eq_def, vlaExact.eq_def]
    split
    · exact (h₁ _ _ _ _ rfl).elim
    · exact (h₂ _ _ _ _ rfl).elim
    · rfl

theorem MRel.decayExtent_eq {M V : Mem} (h : MRel K M V) (L : Linked) (a : Act) (e : Ast.Expr) :
    decayExtent L a V e = decayExtent L a M e := by
  simp only [decayExtent, vlaExact_eq h.boundVal_eq]

theorem RedSim.arrayDecay {e cst fe ty p fp m n al b off rp} (h₁ : decayExtent X.L X.act m e = (n, al))
    (h₂ : m.Resolve (m.norm p) n al b off) :
    RedSim K X (.op (.conv .arrayDecay e cst fe rp) ty [.loc p fp]) m (.val (.ptr p) fp) m := by
  intro V rv hM hE _ _ _
  obtain ⟨kv, rfl, hk⟩ := hE.op1_l
  obtain ⟨pv, rfl, hp⟩ := hk.loc_l
  exact ⟨_, _, .arrayDecay (by rw [hM.decayExtent_eq]; exact h₁) (hM.resolve0 (plIff K _ _ hM) hp h₂), hM,
    .val fp (.inr ⟨p, pv, rfl, rfl, hp⟩), PKeep.refl K m⟩

theorem RedProg.arrayDecay {e cst fe ty p fp m n al b off rp} (h₁ : decayExtent X.L X.act m e = (n, al))
    (h₂ : m.Resolve (m.norm p) n al b off) :
    RedProg K X (.op (.conv .arrayDecay e cst fe rp) ty [.loc p fp]) m := by
  intro M r hM hE _
  obtain ⟨k, rfl, hk⟩ := hE.op1_r
  obtain ⟨q, rfl, hq⟩ := hk.loc_r
  exact ⟨_, _, .arrayDecay (by rw [← hM.decayExtent_eq]; exact h₁) (hM.resolve' (plIff K _ _ hM) hq h₂)⟩

end

/-! ### Deferred stores (`Red.defer`) -/

section
variable {K : List Nat} {X : Ctx}

theorem PRel.func {M : Mem} {p pv₁ pv₂ : Ptr} (h₁ : PRel K M p pv₁) (h₂ : PRel K M p pv₂) : pv₁ = pv₂ := by
  rcases h₁ with ⟨rfl, hn₁⟩ | ⟨b₁, b₂, i, s, rfl, hk₁, -, rfl⟩ <;>
    rcases h₂ with ⟨rfl, hn₂⟩ | ⟨b₁', b₂', i', s', e, hk₂, -, rfl⟩
  · rfl
  · cases e; exact absurd hk₂ (hn₁ _ _ _ _ rfl)
  · exact absurd hk₁ (hn₂ _ _ _ _ rfl)
  · cases e; rfl

theorem ByteRel.func {M : Mem} {o ov₁ ov₂ : AByte} (h₁ : ByteRel K M o ov₁) (h₂ : ByteRel K M o ov₂) : ov₁ = ov₂ := by
  rcases h₁ with ⟨rfl, hn⟩ | ⟨p, pv, k, rfl, rfl, hp⟩
  · rcases h₂ with ⟨rfl, -⟩ | ⟨p, pv, k, rfl, -, -⟩
    · rfl
    · exact absurd rfl (hn p k)
  · rcases h₂ with ⟨rfl, hn'⟩ | ⟨p', pv', k', e, rfl, hp'⟩
    · exact absurd rfl (hn' p k)
    · cases e; rw [hp.func hp']

theorem ByteRel.pkeep {M M' : Mem} (hk : PKeep K M M') {o ov : AByte} (h : ByteRel K M o ov) : ByteRel K M' o ov := by
  rcases h with h | ⟨p, pv, k, h₁, h₂, hp⟩
  · exact .inl h
  · exact .inr ⟨p, pv, k, h₁, h₂, hk _ _ hp⟩

theorem WholeRel.pkeep {M M' : Mem} (hk : PKeep K M M') {bs bsv : List AByte} (h : WholeRel K M bs bsv) :
    WholeRel K M' bs bsv := by
  rcases h with h | ⟨p, pv, h₁, h₂, hp⟩
  · exact .inl h
  · exact .inr ⟨p, pv, h₁, h₂, hk _ _ hp⟩

theorem encode_length {c : Chunk} {v : Val} {bs : List AByte} (h : encode c v = some bs) : bs.length = c.size := by
  unfold encode at h
  split at h <;> (try split at h) <;> (try cases h) <;>
    simp_all [bytesOfInt, Chunk.size, FFmt.bytes] <;> omega

/-- The bytes a store writes: none a fragment, or a pointer whole. -/
def StoreShape (bs : List AByte) : Prop :=
  (∀ o ∈ bs, ∀ p k, o ≠ .frag p k) ∨ ∃ q, bs = (List.range 8).map (fun i => .frag q i)

theorem encode_shape {c : Chunk} {v : Val} {bs : List AByte} (h : encode c v = some bs)
    (hm : ∀ bs', v = .mixed bs' → ∀ o ∈ bs', ∀ p k, o ≠ .frag p k) : StoreShape bs := by
  unfold encode at h
  split at h
  all_goals first
    | (cases h; exact .inr ⟨_, rfl⟩)
    | (cases h; exact .inl (by intro o ho p k e; subst e; simp at ho))
    | (split at h
       · cases h; exact .inl (hm _ rfl)
       · cases h)
    | cases h

/-- The contents of block `b` outside `[off, off + n)` kept. -/
def OutKeep (m m' : Mem) (b off n : Nat) : Prop :=
  ∀ B, m.blocks b = some B → ∃ B', m'.blocks b = some B' ∧ ∀ j, (j < off ∨ off + n ≤ j) → B'.contents j = B.contents j

theorem CKeep.out {m m' : Mem} (h : CKeep m m') (b off n : Nat) : OutKeep m m' b off n := by
  intro B hB
  obtain ⟨B', h', e⟩ := h b B hB
  exact ⟨B', h', fun j _ => by rw [e]⟩

theorem OutKeep.trans {m₁ m₂ m₃ : Mem} {b off n : Nat} (h₁ : OutKeep m₁ m₂ b off n) (h₂ : OutKeep m₂ m₃ b off n) :
    OutKeep m₁ m₃ b off n := by
  intro B hB
  obtain ⟨B₂, h₂', e₂⟩ := h₁ B hB
  obtain ⟨B₃, h₃', e₃⟩ := h₂ B₂ h₂'
  exact ⟨B₃, h₃', fun j hj => (e₃ j hj).trans (e₂ j hj)⟩

theorem OutKeep.of_eq {m m' : Mem} (e : m' = m) (b off n : Nat) : OutKeep m m' b off n := by
  subst e; exact (CKeep.refl _).out b off n

theorem setBytes_out {B : Block} {off : Nat} {bs : List AByte} {j : Nat} (h : j < off ∨ off + bs.length ≤ j) :
    (setBytes B off bs).contents j = B.contents j := by
  simp only [setBytes]
  rw [ite_eq_right (by omega)]

theorem outKeep_update {m : Mem} {b off n : Nat} {B : Block} (hb : m.blocks b = some B) {bs : List AByte}
    (hl : bs.length ≤ n) : OutKeep m (m.update b (setBytes B off bs)) b off n := by
  intro B' hB'
  rw [hb] at hB'; cases hB'
  exact ⟨_, by simp [Mem.update], fun j hj => setBytes_out (B := B) (off := off) (bs := bs) (by omega)⟩

/-- A scalar read keeps the bytes outside those it reads. -/
theorem loadV_out {m m₁ : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {x : Val}
    (h : m.LoadV c al p b off m₁ x) : OutKeep m m₁ b off c.size := by
  cases h with
  | char hc =>
    cases hc with
    | load hL => exact (ckeep_load hL).out _ _ _
    | regLike hL => exact (ckeep_load hL).out _ _ _
    | undef hL => exact (ckeep_load hL).out _ _ _
    | pick hL hb =>
      intro B hB
      rw [hb] at hB; cases hB
      refine ⟨_, by unfold Mem.update; exact ite_eq_left rfl, fun j hj => ?_⟩
      simp only [setBytes]
      split
      · exfalso; simp [Chunk.size] at *; omega
      · rfl
  | wide _ _ hlen hpk hL =>
    cases hpk with
    | @mk blk hb _ _ _ =>
      have hl : ∀ ys : List (BitVec 8), ys.length = c.size →
          (fillUndef (getBytes blk off ys.length) ys).length ≤ c.size := fun ys h => by
        rw [fillUndef_length _ _ (by simp [getBytes]), getBytes, List.length_map, List.length_range, h]; exact Nat.le_refl _
      exact (outKeep_update hb (hl _ hlen)).trans ((ckeep_load hL).out _ _ _)
  | other _ hL => exact (ckeep_load hL).out _ _ _

/-- What a store of the fragment, the step of a `Red.defer`, leaves in its
object: the bytes outside its range as they were, and stored bytes none a
fragment or a pointer whole (when the step's value is not a `mixed` value
with fragments). -/
def DeferOK (m m₂ : Mem) (v : Val) (t : Touch) : Prop :=
  ∀ B B₂, m.blocks t.blk = some B → m₂.blocks t.blk = some B₂ →
    (∀ j, (j < t.off ∨ t.off + t.size ≤ j) → B₂.contents j = B.contents j) ∧
    ((∀ bs, v = .mixed bs → ∀ o ∈ bs, ∀ p k, o ≠ .frag p k) → StoreShape (getBytes B₂ t.off t.size))

theorem deferOK_of {m m₃ m₄ : Mem} {c : Chunk} {al : Nat} {p : Ptr} {z v : Val} {b off : Nat} {t : Touch}
    (hb : t.blk = b) (ho : t.off = off) (hn : t.size = c.size)
    (hout : OutKeep m m₃ b off c.size) (hs : m₃.Store c al p z b off m₄)
    (hz : (∀ bs, v = .mixed bs → ∀ o ∈ bs, ∀ p k, o ≠ .frag p k) → ∀ bs, z = .mixed bs → ∀ o ∈ bs, ∀ p k, o ≠ .frag p k) :
    DeferOK m m₄ v t := by
  intro B B₂ hB hB₂
  subst hb ho
  cases hs with
  | @mk B₃ bs _ hb₃ _ he =>
    obtain ⟨B₃', hB₃', e₃⟩ := hout B hB
    rw [hb₃] at hB₃'; cases hB₃'
    simp only [Mem.update, ite_true] at hB₂; cases hB₂
    have hl := encode_length he
    refine ⟨fun j hj => ?_, fun hm => ?_⟩
    · rw [setBytes_out (by omega)]; exact e₃ j (by omega)
    · rw [hn, ← hl, getBytes_setBytes_self]; exact encode_shape he (hz hm)

end


section
variable {K : List Nat} {X : Ctx}

theorem aliveB_update {m : Mem} {x : BlockId} {B B' : Block} (hx : m.blocks x = some B) (ha : B'.alive = B.alive)
    (y : BlockId) : (m.update x B').aliveB y = m.aliveB y := by
  by_cases e : y = x
  · subst e; simp [Mem.aliveB, Mem.update, hx, ha]
  · simp [Mem.aliveB, Mem.update, e]

theorem blockSize_update {m : Mem} {x : BlockId} {B B' : Block} (hx : m.blocks x = some B) (hs : B'.size = B.size)
    (y : BlockId) : (m.update x B').blockSize y = m.blockSize y := by
  by_cases e : y = x
  · subst e; simp [Mem.blockSize, Mem.update, hx, hs]
  · simp [Mem.blockSize, Mem.update, e]

theorem norm_update {m : Mem} {x : BlockId} {B B' : Block} (hx : m.blocks x = some B) (ha : B'.alive = B.alive)
    (hs : B'.size = B.size) (q : Ptr) : (m.update x B').norm q = m.norm q := by
  cases q with
  | amb b₁ b₂ i s =>
    simp only [Mem.norm, aliveB_update hx ha, blockSize_update hx hs]
    rfl
  | _ => rfl

theorem resolve_out_det {m m' : Mem} {q : Ptr} {n n' al al' b b' off off' : Nat} (h₁ : m.Resolve q n al b off)
    (h₂ : m'.Resolve q n' al' b' off') : b = b' ∧ off = off' := by
  cases h₁ <;> cases h₂ <;> exact ⟨rfl, rfl⟩

theorem loadV_resolve {m m₁ : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {x : Val}
    (h : m.LoadV c al p b off m₁ x) : m.Resolve (m.norm p) c.size al b off := by
  obtain ⟨_, _, hL⟩ := h.toLoad
  cases hL with
  | mk hr _ _ => exact hr

theorem store_resolve {m m₁ : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {x : Val}
    (h : m.Store c al p x b off m₁) : m.Resolve (m.norm p) c.size al b off := by
  cases h with
  | mk hr _ _ _ => exact hr

theorem commitAdd_blocks (m : Mem) (q : Ptr) (k : Int) : (m.commitAdd q k).blocks = m.blocks := by
  unfold Mem.commitAdd; split
  · rfl
  · exact PtrTo.commit_blocks m q _

theorem DeferOK.trans_out {m m₁ m₂ : Mem} {v : Val} {t : Touch} (h₁ : OutKeep m m₁ t.blk t.off t.size)
    (h₂ : DeferOK m₁ m₂ v t) : DeferOK m m₂ v t := by
  intro B B₂ hB hB₂
  obtain ⟨B₁, hB₁, e₁⟩ := h₁ B hB
  obtain ⟨h₃, h₄⟩ := h₂ B₁ B₂ hB₁ hB₂
  exact ⟨fun j hj => (h₃ j hj).trans (e₁ j hj), h₄⟩

theorem getLast_two {α : Type} {l : List α} {a b t : α} (h : (l ++ [a, b]).getLast? = some t) : t = b := by
  simp at h; exact h.symm

theorem getLast_one {α : Type} {l : List α} {a t : α} (h : (l ++ [a]).getLast? = some t) : t = a := by
  simp at h; exact h.symm

/-- The store of a compound assignment with its operands evaluated, for `Red.defer`. -/
theorem defer_compound2 {n ty p f₁ y f₂ m v fp m' l t} (hl : compoundLhs n = some l)
    (hf : rfragOK (.op n ty [.loc p f₁, .val y f₂]) = true)
    (h : Red X (.op n ty [.loc p f₁, .val y f₂]) m (.val v fp) m') (ht : fp.getLast? = some t) :
    DeferOK m m' v t ∧ ∃ n al, m.Resolve (m.norm p) n al t.blk t.off := by
  have hn := nodeOK_of_frag hf
  cases n <;> simp [compoundLhs] at hl <;> simp [NodeOK] at hn
  · obtain ⟨htc, hfc⟩ := compound_convOK hf
    cases h with
    | compound _ _ _ h₄ h₅ _ _ h₈ h₉ =>
      obtain rfl := getLast_two ht
      obtain rfl := conv_mem htc h₅
      obtain rfl := conv_mem hfc h₈
      exact ⟨deferOK_of rfl rfl rfl (loadV_out h₄) h₉ id, _, _, loadV_resolve h₄⟩
    | fcompound _ _ _ _ _ h₆ => rw [arithFltOf_int (by simp_all)] at h₆; cases h₆
  · cases h with
    | ptrCompound _ _ _ h₄ _ h₆ =>
      obtain rfl := getLast_two ht
      exact ⟨deferOK_of rfl rfl rfl ((loadV_out h₄).trans ((ckeep_of_blocks (commitAdd_blocks _ _ _)).out _ _ _)) h₆
        (fun _ bs e => by cases e), _, _, loadV_resolve h₄⟩

/-- **The step a `Red.defer` defers, real to view**, and what it leaves in its object. -/
theorem store_step {n ty p f ks m v fp m₂ l t} (hs : storeLhs n = some l) (hc : ∀ c, l.ty.ty ≠ .composite c)
    (hf : rfragOK (.op n ty (.loc p f :: ks)) = true)
    (h : Red X (.op n ty (.loc p f :: ks)) m (.val v fp) m₂) (ht : fp.getLast? = some t)
    (hheld : ∀ y f₂ bs, ks = [.val y f₂, .val (.agg bs) []] → bs.length ≤ t.size) :
    RedSimC K X (.op n ty (.loc p f :: ks)) m (.val v fp) m₂ ∧ DeferOK m m₂ v t := by
  have hn := nodeOK_of_frag hf
  have held : ∀ {n' l'} {y f₂ bs c al b off blk}, compoundLhs n' = some l' →
      accessOf X.L.target (X.L.enums X.act.unit) l'.ty = some (c, al) → m.Resolve (m.norm p) c.size al b off →
      m.blocks b = some blk →
      rfragOK (.op n' ty [.loc p f, .val y f₂, .val (.agg bs) []]) = true →
      Red X (.op n' ty [.loc p f, .val y f₂]) (m.update b (Mem.setBytes blk off bs)) (.val v fp) m₂ →
      bs.length ≤ t.size → DeferOK m m₂ v t := by
    intro n' l' y f₂ bs c al b off blk h₁ _ h₃ h₄ hf' h₅ hlen
    have hf₂ : rfragOK (.op n' ty [.loc p f, .val y f₂]) = true := by simpa [rfragOK, rfragList] using hf'
    obtain ⟨hd, n₀, al₀, hr⟩ := defer_compound2 h₁ hf₂ h₅ ht
    rw [norm_update (B' := Mem.setBytes blk off bs) h₄ rfl rfl] at hr
    obtain ⟨rfl, rfl⟩ := resolve_out_det h₃ hr
    exact DeferOK.trans_out (outKeep_update h₄ hlen) hd
  cases n <;> simp [storeLhs] at hs <;> simp [NodeOK] at hn
  · -- `=`
    cases h with
    | assign h₁ h₂ h₃ h₄ h₅ =>
      obtain rfl := getLast_one ht
      exact ⟨RedSimC.assign h₁ h₂ h₃ h₄ h₅, deferOK_of rfl rfl rfl (OutKeep.of_eq rfl _ _ _) h₄ id⟩
    | assignNullptr h₁ h₂ h₃ h₄ h₅ h₆ =>
      obtain rfl := getLast_one ht
      exact ⟨RedSimC.assignNullptr h₁ h₂ h₃ h₄ h₅ h₆,
        deferOK_of rfl rfl rfl (OutKeep.of_eq rfl _ _ _) h₅ (fun _ bs e => by cases e)⟩
    | assignAgg _ _ h₃ => subst hs; exact absurd h₃ (hc _)
    | compoundHeld h₁ => simp [compoundLhs] at h₁
  · -- `op=`
    cases h with
    | compound h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ =>
      obtain ⟨htc, hfc⟩ := compound_convOK hf
      obtain rfl := getLast_two ht
      refine ⟨RedSimC.compound h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀, ?_⟩
      obtain rfl := conv_mem htc h₅
      obtain rfl := conv_mem hfc h₈
      exact deferOK_of rfl rfl rfl (loadV_out h₄) h₉ id
    | fcompound _ _ _ _ _ h₆ => rw [arithFltOf_int (by simp_all)] at h₆; cases h₆
    | compoundHeld h₁ h₂ h₃ h₄ h₅ =>
      exact ⟨RedSimC.compoundHeld h₁ h₂ h₃ h₄ h₅, held h₁ h₂ h₃ h₄ hf h₅ (hheld _ _ _ rfl)⟩
  · -- `+=`, `-=` on a pointer
    cases h with
    | ptrCompound h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      obtain rfl := getLast_two ht
      exact ⟨RedSimC.ptrCompound h₁ h₂ h₃ h₄ h₅ h₆ h₇,
        deferOK_of rfl rfl rfl ((loadV_out h₄).trans ((ckeep_of_blocks (commitAdd_blocks _ _ _)).out _ _ _)) h₆
          (fun _ bs e => by cases e)⟩
    | compoundHeld h₁ h₂ h₃ h₄ h₅ =>
      exact ⟨RedSimC.compoundHeld h₁ h₂ h₃ h₄ h₅, held h₁ h₂ h₃ h₄ hf h₅ (hheld _ _ _ rfl)⟩
  · -- `++`, `--`
    cases h with
    | incDec h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ =>
      obtain rfl := getLast_two ht
      exact ⟨RedSimC.incDec h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉,
        deferOK_of rfl rfl rfl (loadV_out h₆) h₈ (fun _ bs e => by cases e)⟩
    | fincDec _ _ h₃ => rw [arithFltOf_int (by simp_all)] at h₃; cases h₃
    | compoundHeld h₁ => simp [compoundLhs] at h₁
  · -- `++`, `--` on a pointer
    cases h with
    | ptrIncDec h₁ h₂ h₃ h₄ h₅ h₆ =>
      obtain rfl := getLast_two ht
      exact ⟨RedSimC.ptrIncDec h₁ h₂ h₃ h₄ h₅ h₆,
        deferOK_of rfl rfl rfl ((loadV_out h₃).trans ((ckeep_of_blocks (commitAdd_blocks _ _ _)).out _ _ _)) h₅
          (fun _ bs e => by cases e)⟩
    | compoundHeld h₁ => simp [compoundLhs] at h₁

end


section
variable {K : List Nat} {X : Ctx}

theorem restore_eq {B₂ B : Block} {off n : Nat} (h : ∀ j, (j < off ∨ off + n ≤ j) → B₂.contents j = B.contents j) :
    setBytes B₂ off (getBytes B off n) = { B₂ with contents := B.contents } := by
  have hl : (getBytes B off n).length = n := by simp [getBytes]
  simp only [setBytes, hl]
  congr 1
  funext j
  split
  · rename_i hj
    simp only [getBytes, List.getD_eq_getElem?_getD]
    rw [List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    congr 1; omega
  · exact h j (by omega)

/-- **`Red.defer`, real to view.** `hheld`: held bytes no longer than the
store (`Red.compoundHeld` writes them all before the step; only
`Red.compoundRead` makes them, of the store's size). -/
theorem RedSim.defer {n ty p f ks m v fp m₂ l t blk blk₂} (h₁ : storeLhs n = some l)
    (h₂ : ∀ c, l.ty.ty ≠ .composite c) (h₃ : Red X (.op n ty (.loc p f :: ks)) m (.val v fp) m₂)
    (h₄ : fp.getLast? = some t) (h₅ : t.write = true) (h₆ : m.blocks t.blk = some blk)
    (h₇ : m₂.blocks t.blk = some blk₂) (h₈ : m.commit p true = m)
    (hheld : ∀ y f₂ bs, ks = [.val y f₂, .val (.agg bs) []] → bs.length ≤ t.size) :
    RedSim K X (.op n ty (.loc p f :: ks)) m
      (.pend ⟨t.blk, t.off, Mem.getBytes blk₂ t.off t.size, rmwNode n⟩ (.val v fp))
      (m₂.update t.blk (Mem.setBytes blk₂ t.off (Mem.getBytes blk t.off t.size))) := by
  intro V rv hM hE hf _ hsl
  obtain ⟨hsim, hd⟩ := store_step h₁ h₂ hf h₃ h₄ hheld
  obtain ⟨rv', V₂, hst, hM₂, hE₂, hk₂⟩ := hsim V rv hM hE hf hsl
  obtain ⟨ksv, rfl, hs⟩ := hE.op_l
  obtain ⟨k₁, ksv, rfl, hk₁, -⟩ := hs.cons_l
  obtain ⟨pv, rfl, hp⟩ := hk₁.loc_l
  obtain ⟨vv, rfl, hmix⟩ : ∃ vv, rv' = .val vv fp ∧ ∀ bs, v = .mixed bs → ∀ o ∈ bs, ∀ p k, o ≠ .frag p k := by
    rcases hE₂.val_l with ⟨vv, rfl, hv⟩ | ⟨bs', bsv', e, rfl, -⟩
    · refine ⟨vv, rfl, ?_⟩
      rcases hv with ⟨-, hn⟩ | ⟨q, qv, e, -, -⟩
      · exact hn.2.1
      · intro bs e'; rw [e] at e'; cases e'
    · exact ⟨_, rfl, fun bs e' => by rw [e] at e'; cases e'⟩
  obtain ⟨hout, hsh⟩ := hd blk blk₂ h₆ h₇
  obtain ⟨cs, hvb, hcs, hw⟩ := hM.blocks_some h₆
  obtain ⟨cs₂, hvb₂, hcs₂, hw₂⟩ := hM₂.blocks_some h₇
  have hout' : ∀ j, (j < t.off ∨ t.off + t.size ≤ j) → cs₂ j = cs j := fun j hj =>
    (hcs₂ j).func (by rw [hout j hj]; exact (hcs j).pkeep hk₂)
  have hres := restore_eq (B₂ := blk₂) (B := blk) hout
  have hresv := restore_eq (B₂ := { blk₂ with contents := cs₂ }) (B := { blk with contents := cs }) hout'
  have hkf : MemKeep m₂ (m₂.update t.blk (Mem.setBytes blk₂ t.off (Mem.getBytes blk t.off t.size))) :=
    MemKeep.update h₇ rfl (fun _ => rfl) id (fun a o => ⟨a, o⟩)
  have hsb : StoreBytes K m₂ (getBytes blk₂ t.off t.size) (getBytes { blk₂ with contents := cs₂ } t.off t.size) := by
    rcases hsh hmix with hn | ⟨q, hq⟩
    · rw [bytes_nofrag_eq hcs₂ hn]; exact .inl ⟨rfl, hn⟩
    · have hlen : t.size = 8 := by
        have := congrArg List.length hq; simpa [getBytes] using this
      rw [hlen] at hq ⊢
      rcases hw₂ t.off with ⟨h₁', -⟩ | ⟨q', qv, h₁', h₂', hpq⟩
      · rw [hq, wholePtr_frags] at h₁'; cases h₁'
      · rw [hq, wholePtr_frags] at h₁'; cases h₁'
        exact .inr ⟨q, qv, hpq, hq, wholePtr_some h₂'⟩
  have hMf := hM₂.update_blk (blk' := Mem.setBytes blk₂ t.off (Mem.getBytes blk t.off t.size))
    (blkv' := Mem.setBytes { blk₂ with contents := cs₂ } t.off (Mem.getBytes { blk with contents := cs } t.off t.size))
    h₇ rfl rfl rfl rfl rfl (by
      rw [hres, hresv]
      exact ⟨cs, rfl, fun j => (hcs j).pkeep hk₂, fun o => (hw o).pkeep hk₂⟩)
  exact ⟨_, _, .defer h₁ h₂ hst h₄ h₅ hvb hvb₂ (hM.commit_fix hp h₈), hMf,
    .pend ⟨rfl, rfl, rfl, hsb.pkeep hkf.pkeep⟩ (hE₂.pkeep hkf.pkeep), hk₂.trans hkf.pkeep⟩

/-- The step a view's `Red.defer` defers has a real step. -/
theorem prog_store {n ty p f ks m v fp m₂ l} (hs : storeLhs n = some l) (hc : ∀ c, l.ty.ty ≠ .composite c)
    (hf : rfragOK (.op n ty (.loc p f :: ks)) = true)
    (h : Red X (.op n ty (.loc p f :: ks)) m (.val v fp) m₂) : RedProg K X (.op n ty (.loc p f :: ks)) m := by
  have hn := nodeOK_of_frag hf
  cases n <;> simp [storeLhs] at hs <;> simp [NodeOK] at hn
  · cases h with
    | assign h₁ h₂ h₃ h₄ h₅ => exact RedProg.assign h₁ h₂ h₃ h₄ h₅
    | assignNullptr h₁ h₂ h₃ h₄ h₅ h₆ => exact RedProg.assignNullptr h₁ h₂ h₃ h₄ h₅ h₆
    | assignAgg _ _ h₃ => subst hs; exact absurd h₃ (hc _)
    | compoundHeld h₁ => simp [compoundLhs] at h₁
  · cases h with
    | compound h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => exact RedProg.compound h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    | fcompound _ _ _ _ _ h₆ => rw [arithFltOf_int (by simp_all)] at h₆; cases h₆
    | compoundHeld h₁ h₂ h₃ h₄ h₅ => exact RedProg.compoundHeld h₁ h₂ h₃ h₄ h₅
  · cases h with
    | ptrCompound h₁ h₂ h₃ h₄ h₅ h₆ h₇ => exact RedProg.ptrCompound h₁ h₂ h₃ h₄ h₅ h₆ h₇
    | compoundHeld h₁ h₂ h₃ h₄ h₅ => exact RedProg.compoundHeld h₁ h₂ h₃ h₄ h₅
  · cases h with
    | incDec h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => exact RedProg.incDec h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    | fincDec _ _ h₃ => rw [arithFltOf_int (by simp_all)] at h₃; cases h₃
    | compoundHeld h₁ => simp [compoundLhs] at h₁
  · cases h with
    | ptrIncDec h₁ h₂ h₃ h₄ h₅ h₆ => exact RedProg.ptrIncDec h₁ h₂ h₃ h₄ h₅ h₆
    | compoundHeld h₁ => simp [compoundLhs] at h₁

/-- **`Red.defer`, view to real**: the real step makes the store at once. -/
theorem RedProg.defer {n ty p f ks m v fp m₂ l t blk blk₂} (h₁ : storeLhs n = some l)
    (h₂ : ∀ c, l.ty.ty ≠ .composite c) (h₃ : Red X (.op n ty (.loc p f :: ks)) m (.val v fp) m₂)
    (_h₄ : fp.getLast? = some t) (_h₅ : t.write = true) (_h₆ : m.blocks t.blk = some blk)
    (_h₇ : m₂.blocks t.blk = some blk₂) (_h₈ : m.commit p true = m) :
    RedProg K X (.op n ty (.loc p f :: ks)) m := by
  intro M r hM hE hf
  exact prog_store h₁ h₂ ((ERel.rfragOK_eq hE).trans hf) h₃ M r hM hE hf

end

/-! ### The rules that store, as `RedSim` -/

section
variable {K : List Nat} {X : Ctx}

theorem RedSim.assign {l r ty p v f₁ f₂ m c al b off m'} (h₁ : l.ty.quals.volatile = false)
    (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al)) (h₃ : NoConflict [f₁, f₂])
    (h₄ : m.Store c al p v b off m')
    (h₅ : ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩) :
    RedSim K X (.op (.assign l r) ty [.loc p f₁, .val v f₂]) m
      (.val v (f₁ ++ f₂ ++ [⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩])) m' :=
  (RedSimC.assign h₁ h₂ h₃ h₄ h₅).sim

theorem RedSim.assignNullptr {l r ty p v f₁ f₂ m b off m'} (h₁ : l.ty.quals.volatile = false)
    (h₂ : l.ty.ty = .nullptr) (h₃ : NullVal v) (h₄ : NoConflict [f₁, f₂])
    (h₅ : m.Store .ptr X.L.target.pointer.align p (.ptr (.addr 0)) b off m')
    (h₆ : ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, Chunk.ptr.size, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩) :
    RedSim K X (.op (.assign l r) ty [.loc p f₁, .val v f₂]) m
      (.val (.int 0) (f₁ ++ f₂ ++ [⟨true, b, off, Chunk.ptr.size, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩])) m' :=
  (RedSimC.assignNullptr h₁ h₂ h₃ h₄ h₅ h₆).sim

theorem RedSim.incDec {pre inc l k ct fe ty p fp m c al b off m₁ x kl kc s w r m₂}
    (h₁ : l.ty.quals.volatile = false) (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al))
    (h₃ : intKindIn (X.L.enums X.act.unit) l.ty.ty = some kl) (h₄ : ct.ty = .int kc) (h₅ : arithIntOf k = some (s, w))
    (h₆ : m.LoadV c al p b off m₁ (.int x))
    (h₇ : intArith (if inc then .add else .sub) s w (convInt X.L.target kc x) 1 = some r)
    (h₈ : m₁.Store c al p (.int (convInt X.L.target kl r)) b off m₂)
    (h₉ : ¬ WriteClash fp ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩) :
    RedSim K X (.op (.incDec pre inc l k ct fe) ty [.loc p fp]) m
      (.val (.int (if pre then convInt X.L.target kl r else x)) (fp ++ [⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩, ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩])) m₂ :=
  (RedSimC.incDec h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉).sim

theorem RedSim.compound {o k l r ct tc fc fe ty p y f₁ f₂ m c al b off m₁ x m₂ a s w z m₃ m₄ z'}
    (h₁ : l.ty.quals.volatile = false) (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al))
    (h₃ : CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ f₂)
    (h₄ : m.LoadV c al p b off m₁ x)
    (h₅ : Conv X.L.target (X.L.prog X.act.unit) m₁ tc l.ty.ty ct.ty x m₂ (.int a)) (h₆ : arithIntOf k = some (s, w))
    (h₇ : intArith o s w a y = some z)
    (h₈ : Conv X.L.target (X.L.prog X.act.unit) m₂ fc ct.ty l.ty.ty (.int z) m₃ z')
    (h₉ : m₃.Store c al p z' b off m₄)
    (h₁₀ : ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩) :
    RedSim K X (.op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val (.int y) f₂]) m
      (.val z' (f₁ ++ f₂ ++ [⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩, ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩])) m₄ :=
  (RedSimC.compound h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀).sim

theorem RedSim.ptrCompound {l i} {sz : Nat} {sub ty p n f₁ f₂ m al b off m₁ q q' m₂}
    (h₁ : l.ty.quals.volatile = false) (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (.ptr, al))
    (h₃ : CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ f₂)
    (h₄ : m.LoadV .ptr al p b off m₁ (.ptr q)) (h₅ : m₁.PtrAdd (m₁.norm q) ((if sub then -n else n) * sz) q')
    (h₆ : (m₁.commitAdd q ((if sub then -n else n) * sz)).Store .ptr al p (.ptr q') b off m₂)
    (h₇ : ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩) :
    RedSim K X (.op (.ptrCompoundAssign l i sz sub) ty [.loc p f₁, .val (.int n) f₂]) m
      (.val (.ptr q') (f₁ ++ f₂ ++ [⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩, ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩])) m₂ :=
  (RedSimC.ptrCompound h₁ h₂ h₃ h₄ h₅ h₆ h₇).sim

theorem RedSim.ptrIncDec {pre inc l sz ty p fp m al b off m₁ q q' m₂}
    (h₁ : l.ty.quals.volatile = false) (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (.ptr, al))
    (h₃ : m.LoadV .ptr al p b off m₁ (.ptr q)) (h₄ : m₁.PtrAdd (m₁.norm q) ((if inc then 1 else -1) * sz) q')
    (h₅ : (m₁.commitAdd q ((if inc then 1 else -1) * sz)).Store .ptr al p (.ptr q') b off m₂)
    (h₆ : ¬ WriteClash fp ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩) :
    RedSim K X (.op (.ptrIncDec pre inc l sz) ty [.loc p fp]) m
      (.val (.ptr (if pre then q' else q)) (fp ++ [⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩, ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩])) m₂ :=
  (RedSimC.ptrIncDec h₁ h₂ h₃ h₄ h₅ h₆).sim

end

end VerifiedCC.Logic.VCG
