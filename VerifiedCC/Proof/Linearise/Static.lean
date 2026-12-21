/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Linearise.Ok
import VerifiedCC.IR.Lc.Sem

/-!
# Linearisation: what the compiled code of a statement is

The static half of `Linearise.correct` (`Proof/Linearise/Correct.lean`):
how the `Cfg` code that `go` produces for an `Lc` statement and its
continuation sits in the finished function `F`.

* `KI B F σ env k kt`: the `Lc` continuation `k` is implemented by the code
  `kt` (the rest of a `Cfg` block), with the enclosing constructs `env`
  for `exit`s; the scopes of `k` have their instances `σ` (the slots of
  each scope map to its blocks), which is what a `free` of their slots
  needs.
* `SI B F σ env s k t`: the statement `s` followed by `k` is implemented by
  `t`, which is what `go` returned for `s` (with the blocks it built in
  `F`).
* `Runs F l kt`: label `l` runs `kt`: `kt` is a jump to `l`, or `l`'s
  block is `kt`.

Owner: lane B.
-/

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR

variable {B : Lc.Stmt}

/-! ### Enclosing constructs -/

/-- The number of `block`s and `loop`s in `env`. -/
def depth : List Ctl → Nat
  | [] => 0
  | .scope _ :: env => depth env
  | .target _ :: env => depth env + 1

/-- 1 for a bare jump (the code that a `Cfg` jump may run with no `Lc`
step), 0 otherwise: the simulation's index. -/
def jidx : Tail → Nat
  | ([], .jump ⟨_, []⟩) => 1
  | _ => 0

/-- The block running `t`. -/
def blkOf (t : Tail) : Cfg.Block := { params := [], body := t.1, term := t.2 }

/-- The blocks built so far are blocks of `F`. -/
def Built (F : Cfg.Func) (st : St) : Prop := ∀ lb ∈ st.blocks, lb ∈ F.blocks

/-- The labels of `F` are distinct. -/
def Labels (F : Cfg.Func) : Prop := (F.blocks.map (·.1)).Nodup

/-- Label `l` runs `t`. -/
def Runs (F : Cfg.Func) (l : Label) (t : Tail) : Prop :=
  t = ([], goto l) ∨ (F.block l = some (blkOf t) ∧ jidx t = 0)

/-- What the simulation needs of a statement in its enclosing constructs:
its exits stay inside them, its scopes bind distinct slots, none of
an enclosing scope, and its `goto`s go to labels of the function body
`B`, keeping scopes around them in order. -/
structure StmtOK (B : Lc.Stmt) (F : Cfg.Func) (env : List Ctl) (s : Lc.Stmt) : Prop where
  check : s.check F.sig.ret (depth env) = true
  nodup : s.binders.Nodup
  disj : ∀ x ∈ s.binders, x ∉ scopeSlots env
  /-- No scope binds a parameter. -/
  par : ∀ x ∈ s.binders, x ∉ F.params.map (·.1)
  gotos : Lc.Stmt.gotosOk B (scopeSlots env) s = true
  /-- Milestone 9's interim: the simulation covers static statements
  only (`Linearise.correct`'s premise `Lc.Unit.Static`). -/
  static : s.isStatic = true

/-- The code `kt` implements the continuation `k`. -/
inductive KI (B : Lc.Stmt) (F : Cfg.Func) (σ : Slots) : List Ctl → Lc.Cont → Tail → Prop
  /-- The end of the function body (the parameters' scope); the body is
  static (milestone 9's interim, `StaticU`). -/
  | top {bs} : (F.params.map (·.1)).map σ = bs.map some → B.isStatic = true →
      KI B F σ [] (.scope bs .stop) ([], .ret none [])
  | seq {env s k kt st} : KI B F σ env k kt → StmtOK B F env s → Built F (go s env kt st).2 →
      KI B F σ env (.seq s k) (go s env kt st).1
  | block {env k kt l} : KI B F σ env k kt → Runs F l kt → KI B F σ (.target l :: env) (.block k) ([], goto l)
  | loop {env k kt l body h st} : KI B F σ env k kt → Runs F l kt → StmtOK B F (.target l :: env) body →
      Built F (go body (.target l :: env) ([], goto h) st).2 →
      F.block h = some (blkOf (go body (.target l :: env) ([], goto h) st).1) →
      KI B F σ (.target l :: env) (.loop body k) ([], goto h)
  | scope {env k kt ss bs} : KI B F σ env k kt → ss.map σ = bs.map some → ss.Nodup →
      (∀ x ∈ ss, x ∉ scopeSlots env ++ F.params.map (·.1)) → KI B F σ (.scope ss :: env) (.scope bs k) (.free ss :: kt.1, kt.2)
  /-- A jump to the block of `kt`. -/
  | jump {env k kt l} : KI B F σ env k kt → F.block l = some (blkOf kt) → jidx kt = 0 → KI B F σ env k ([], goto l)

/-- The function body under a continuation is static (milestone 9's
interim). -/
theorem KI.static {F σ env k kt} (h : KI B F σ env k kt) : B.isStatic = true := by
  induction h with
  | top _ hB => exact hB
  | _ => assumption

/-- The code `t` implements the statement `s` followed by `k`. -/
def SI (B : Lc.Stmt) (F : Cfg.Func) (σ : Slots) (env : List Ctl) (s : Lc.Stmt) (k : Lc.Cont) (t : Tail) : Prop :=
  ∃ kt st, KI B F σ env k kt ∧ StmtOK B F env s ∧ Built F (go s env kt st).2 ∧ t = (go s env kt st).1

/-! ### Blocks -/

theorem Built.of_prefix {F st st'} {new : List (Label × Cfg.Block)} (h : Built F st')
    (he : st'.blocks = st.blocks ++ new) : Built F st := fun lb hm => h lb (he ▸ List.mem_append_left _ hm)

theorem Built.go {F s env kt st} (h : Built F (go s env kt st).2) : Built F st :=
  have ⟨_, he⟩ := go_prefix s env kt st; h.of_prefix he

theorem Built.mat {F kt st} (h : Built F (mat kt st).2) : Built F st :=
  have ⟨_, he⟩ := mat_prefix kt st; h.of_prefix he

theorem Labels.block {F : Cfg.Func} (hl : Labels F) {l : Label} {b : Cfg.Block} (h : (l, b) ∈ F.blocks) :
    F.block l = some b := lookup_of_mem hl h

theorem mat_cases (kt : Tail) (st : St) :
    (∃ l, kt = ([], goto l) ∧ mat kt st = (l, st)) ∨
      (jidx kt = 0 ∧ mat kt st = (st.next, emit st.next kt (fresh st).2)) := by
  obtain ⟨body, term⟩ := kt
  cases body with
  | cons i b => exact .inr ⟨rfl, rfl⟩
  | nil =>
    cases term with
    | jump e =>
      obtain ⟨l, args⟩ := e
      cases args with
      | nil => exact .inl ⟨l, rfl, rfl⟩
      | cons x xs => exact .inr ⟨rfl, rfl⟩
    | branch c t f => exact .inr ⟨rfl, rfl⟩
    | ret v => exact .inr ⟨rfl, rfl⟩
    | trap => exact .inr ⟨rfl, rfl⟩

theorem mat_runs {F : Cfg.Func} (hl : Labels F) {kt : Tail} {st : St} (h : Built F (mat kt st).2) :
    Runs F (mat kt st).1 kt := by
  rcases mat_cases kt st with ⟨l, rfl, he⟩ | ⟨hj, he⟩
  · rw [he]; exact .inl rfl
  · rw [he] at h ⊢
    exact .inr ⟨hl.block (h _ (by simp [emit, blkOf])), hj⟩

theorem KI.of_runs {F σ env k kt l} (h : KI B F σ env k kt) (hr : Runs F l kt) : KI B F σ env k ([], goto l) := by
  rcases hr with rfl | ⟨hb, hj⟩
  · exact h
  · exact .jump h hb hj

/-- Slot instances outside the enclosing scopes do not matter. -/
theorem KI.slots {F σ σ' env k kt} (h : KI B F σ env k kt) (hs : ∀ x ∈ scopeSlots env, σ' x = σ x)
    (hp : ∀ x ∈ F.params.map (·.1), σ' x = σ x) : KI B F σ' env k kt := by
  induction h with
  | top hm hB => exact .top ((List.map_congr_left hp).trans hm) hB
  | seq _ hs' hb ih => exact .seq (ih hs) hs' hb
  | block _ hr ih => exact .block (ih hs) hr
  | loop _ hr hs' hb hh ih => exact .loop (ih hs) hr hs' hb hh
  | scope _ hm hn hd ih =>
    rename_i ss _
    refine .scope (ih fun x hx => hs x (by simp [scopeSlots, hx])) ?_ hn hd
    rw [← hm]; exact List.map_congr_left fun x hx => hs x (by simp [scopeSlots, hx])
  | jump _ hb hj ih => exact .jump (ih hs) hb hj

/-! ### Statements -/

theorem StmtOK.seq {F env a b} (h : StmtOK B F env (.seq a b)) : StmtOK B F env a ∧ StmtOK B F env b := by
  have hc := h.check; have hn := h.nodup; have hd := h.disj; have hp := h.par; have hg := h.gotos
  have hs := h.static
  simp only [Lc.Stmt.check, Lc.Stmt.gotosOk, Lc.Stmt.isStatic, Bool.and_eq_true, Lc.Stmt.binders, List.nodup_append,
    List.mem_append] at hc hn hd hp hg hs
  exact ⟨⟨hc.1, hn.1, fun x hx => hd x (.inl hx), fun x hx => hp x (.inl hx), hg.1, hs.1⟩,
    ⟨hc.2, hn.2.1, fun x hx => hd x (.inr hx), fun x hx => hp x (.inr hx), hg.2, hs.2⟩⟩

theorem StmtOK.ite {F env w s} {c : Expr (.int w s)} {a b} (h : StmtOK B F env (.ite c a b)) :
    StmtOK B F env a ∧ StmtOK B F env b := by
  have hc := h.check; have hn := h.nodup; have hd := h.disj; have hp := h.par; have hg := h.gotos
  have hs := h.static
  simp only [Lc.Stmt.check, Lc.Stmt.gotosOk, Lc.Stmt.isStatic, Bool.and_eq_true, Lc.Stmt.binders, List.nodup_append,
    List.mem_append] at hc hn hd hp hg hs
  exact ⟨⟨hc.1, hn.1, fun x hx => hd x (.inl hx), fun x hx => hp x (.inl hx), hg.1, hs.1⟩,
    ⟨hc.2, hn.2.1, fun x hx => hd x (.inr hx), fun x hx => hp x (.inr hx), hg.2, hs.2⟩⟩

theorem StmtOK.block {F env b} (l : Label) (h : StmtOK B F env (.block b)) : StmtOK B F (.target l :: env) b :=
  ⟨h.check, h.nodup, h.disj, h.par, h.gotos, h.static⟩

theorem StmtOK.loop {F env b} (l : Label) (h : StmtOK B F env (.loop b)) : StmtOK B F (.target l :: env) b :=
  ⟨h.check, h.nodup, h.disj, h.par, h.gotos, h.static⟩

theorem StmtOK.switch {F env w s} {e : Expr (.int w s)} {b} (l : Label) (h : StmtOK B F env (.switch e b)) :
    StmtOK B F (.target l :: env) b := by
  have hc := h.check; simp only [Lc.Stmt.check, Bool.and_eq_true] at hc
  exact ⟨hc.1, h.nodup, h.disj, h.par, h.gotos, h.static⟩

theorem StmtOK.label {F env l b} (h : StmtOK B F env (.label l b)) : StmtOK B F env b :=
  ⟨h.check, h.nodup, h.disj, h.par, h.gotos, h.static⟩

theorem StmtOK.case {F env l lo hi b} (h : StmtOK B F env (.case l lo hi b)) : StmtOK B F env b :=
  ⟨h.check, h.nodup, h.disj, h.par, h.gotos, h.static⟩

theorem StmtOK.dflt {F env l b} (h : StmtOK B F env (.dflt l b)) : StmtOK B F env b :=
  ⟨h.check, h.nodup, h.disj, h.par, h.gotos, h.static⟩

theorem StmtOK.scope {F env ss b} (h : StmtOK B F env (.scope ss b)) :
    ss.Nodup ∧ (∀ x ∈ ss, x ∉ scopeSlots env) ∧ StmtOK B F (.scope ss :: env) b := by
  have hc := h.check; have hn := h.nodup; have hd := h.disj; have hp := h.par; have hg := h.gotos
  simp only [Lc.Stmt.check, Lc.Stmt.binders, List.nodup_append, List.mem_append] at hc hn hd hp
  refine ⟨hn.1, fun x hx => hd x (.inl hx), ⟨hc, hn.2.1, fun x hx hx' => ?_, fun x hx => hp x (.inr hx), hg,
    h.static⟩⟩
  simp only [scopeSlots, List.mem_append] at hx'
  rcases hx' with hx' | hx'
  · exact hn.2.2 x hx' x hx rfl
  · exact hd x (.inr hx) hx'

theorem StmtOK.exit {F env n} (h : StmtOK B F env (.exit n)) : n < depth env := by
  have := h.check; simpa [Lc.Stmt.check] using this

theorem stmtOK_skip {F env} : StmtOK B F env .skip :=
  ⟨rfl, List.nodup_nil, by simp [Lc.Stmt.binders], by simp [Lc.Stmt.binders], rfl, rfl⟩

/-! ### Exits -/

/-- The scopes the activation frees on return are those `exit` leaves,
then those of the continuation it goes to. -/
theorem Lc.Cont.scopes_exitOut : ∀ {n : Nat} {k k' : Lc.Cont} {X : List C.BlockId},
    k.exitOut n = some (X, k') → k.scopes = X ++ k'.scopes
  | _, .stop, _, _, h => by simp [Lc.Cont.exitOut] at h
  | n, .seq _ k, _, _, h => by simp only [Lc.Cont.exitOut] at h; simpa [Lc.Cont.scopes] using Lc.Cont.scopes_exitOut h
  | n, .scope bs k, _, _, h => by
    simp only [Lc.Cont.exitOut, Option.map_eq_some_iff] at h
    obtain ⟨⟨X', k''⟩, h', he⟩ := h
    cases he
    simp [Lc.Cont.scopes, Lc.Cont.scopes_exitOut h']
  | 0, .block k, _, _, h | 0, .loop _ k, _, _, h => by
    simp only [Lc.Cont.exitOut, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [Lc.Cont.scopes]
  | n + 1, .block k, _, _, h | n + 1, .loop _ k, _, _, h => by
    simp only [Lc.Cont.exitOut] at h; simpa [Lc.Cont.scopes] using Lc.Cont.scopes_exitOut h

/-- The size of a continuation (the measure of the `Lc` steps that the
`Cfg` code does not take). -/
def csize : Lc.Cont → Nat
  | .stop => 0
  | .seq s k => ssize s + csize k + 1
  | .block k | .loop _ k | .scope _ k => csize k + 1
where
  ssize : Lc.Stmt → Nat
    | .seq a b => ssize a + ssize b + 2
    | .block b => ssize b + 2
    | _ => 1

theorem csize_exitOut : ∀ {n : Nat} {k k' : Lc.Cont} {X : List C.BlockId},
    k.exitOut n = some (X, k') → csize k' < csize k
  | _, .stop, _, _, h => by simp [Lc.Cont.exitOut] at h
  | n, .seq _ k, _, _, h => by
    simp only [Lc.Cont.exitOut] at h; have := csize_exitOut h; simp only [csize]; omega
  | n, .scope bs k, _, _, h => by
    simp only [Lc.Cont.exitOut, Option.map_eq_some_iff] at h
    obtain ⟨⟨X', k''⟩, h', he⟩ := h
    cases he
    have := csize_exitOut h'; simp only [csize]; omega
  | 0, .block k, _, _, h | 0, .loop _ k, _, _, h => by
    simp only [Lc.Cont.exitOut, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [csize]
  | n + 1, .block k, _, _, h | n + 1, .loop _ k, _, _, h => by
    simp only [Lc.Cont.exitOut] at h; have := csize_exitOut h; simp only [csize]; omega

/-- What an `exit` does, in `Lc` and in its code: it leaves scopes with
the instances `X` of the slots `SS`, and goes to `k'`, which label `l`
runs. -/
theorem exit_spec {F σ} : ∀ {env : List Ctl} {k : Lc.Cont} {kt : Tail}, KI B F σ env k kt →
    ∀ {n : Nat}, n < depth env → ∀ acc : List SlotId,
    ∃ SS X k' env' kt' l, k.exitOut n = some (X, k') ∧ exitTail env n acc = (freeOf (acc ++ SS), goto l) ∧
      SS.map σ = X.map some ∧ KI B F σ env' k' kt' ∧ Runs F l kt'
  | _, _, _, .top _ _, n, hn, _ => by simp [depth] at hn
  | _, _, _, .seq hk _ _, n, hn, acc => by
    obtain ⟨SS, X, k', env', kt', l, h1, h2, h3, h4, h5⟩ := exit_spec hk hn acc
    exact ⟨SS, X, k', env', kt', l, by simpa [Lc.Cont.exitOut] using h1, h2, h3, h4, h5⟩
  | _, _, _, .block (l := l) hk hr, 0, _, acc =>
    ⟨[], [], _, _, _, l, rfl, by simp [exitTail], rfl, hk, hr⟩
  | _, _, _, .block hk _, n + 1, hn, acc => by
    obtain ⟨SS, X, k', env', kt', l, h1, h2, h3, h4, h5⟩ := exit_spec hk (by simp [depth] at hn; omega) acc
    exact ⟨SS, X, k', env', kt', l, by simpa [Lc.Cont.exitOut] using h1, by simpa [exitTail] using h2, h3, h4, h5⟩
  | _, _, _, .loop (l := l) hk hr _ _ _, 0, _, acc =>
    ⟨[], [], _, _, _, l, rfl, by simp [exitTail], rfl, hk, hr⟩
  | _, _, _, .loop hk _ _ _ _, n + 1, hn, acc => by
    obtain ⟨SS, X, k', env', kt', l, h1, h2, h3, h4, h5⟩ := exit_spec hk (by simp [depth] at hn; omega) acc
    exact ⟨SS, X, k', env', kt', l, by simpa [Lc.Cont.exitOut] using h1, by simpa [exitTail] using h2, h3, h4, h5⟩
  | _, _, _, .scope (ss := ss) (bs := bs) hk hm _ _, n, hn, acc => by
    obtain ⟨SS, X, k', env', kt', l, h1, h2, h3, h4, h5⟩ := exit_spec hk (by simpa [depth] using hn) (acc ++ ss)
    refine ⟨ss ++ SS, bs ++ X, k', env', kt', l, by simp [Lc.Cont.exitOut, h1], ?_, by simp [hm, h3], h4, h5⟩
    simpa [exitTail, List.append_assoc] using h2
  | _, _, _, .jump hk _ _, n, hn, acc => exit_spec hk hn acc

theorem freeOf_nil {ss : List SlotId} : freeOf ss = [] ↔ ss = [] := by
  unfold freeOf; split <;> simp_all

theorem freeOf_cons {ss : List SlotId} (h : ss ≠ []) : freeOf ss = [.free ss] := by
  unfold freeOf; split
  · contradiction
  · rfl

end VerifiedCC.Compile.Linearise
