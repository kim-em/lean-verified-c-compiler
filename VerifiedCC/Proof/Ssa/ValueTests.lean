/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Ssa.Value
import VerifiedCC.Compile.SsaTests
import VerifiedCC.C.SemTests

/-!
# Tests of `Cfg.SsaInt` and the SSA value lemma (M2)

docs/design/OPT.md, section 2.3.

* `floatTwice` (`Compile/SsaTests.lean`), whose floating temporary is
  defined twice, is not in SSA form after construction (`Ssa.check`
  refuses it there), but its non-floating temporaries are
  (`floatTwice_ssaInt`, by `Ssa.construct_ssaInt`, with no `FloatSsa`
  premise), and `Cfg.check` accepts the unit.
* `vf`: `x := 2`, then `y := x + 1`, then a return of `y`. The value
  lemma's hypotheses hold of the equation (`vf_eqn`, `vf_scope`); from
  an execution at `vf`'s entry the two assignments run, the execution's
  point is `(0, 2)`, and there `x + 1` evaluates to `y`'s value, 3
  (`vf_run`).
* `vg`: an equation in the entry, in scope in another block it
  dominates (`vg_scope`).
* Executions from the start: a call in reaches each fixture's entry
  (`track_entry`), and `vf_reach` and `vg_reach` (through the jump, at
  the reachable block 1) apply the value lemma there.
* The exclusions: no equation has a floating destination, reads a
  floating temporary (a floating constant is allowed) or a slot's
  address.
* A terminal state has no points (`track_trapped`).
* `both`: integers renamed and floats kept in one function; its output
  has `Cfg.SsaInt` and fails `Ssa.check`, and its uses read the renamed
  versions (`bothUses`).
-/

namespace VerifiedCC.Proof.Ssa.ValueTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.SsaTests

/-- `floatTwice`'s non-floating temporaries are in SSA form after
construction, from `Cfg.Ok` alone (which `Cfg.check` accepts,
`#guard Cfg.checkFunc floatTwice` in `Compile/SsaTests.lean`; the
checker's hash sets do not reduce in the kernel). -/
theorem floatTwice_ssaInt (hok : Cfg.Ok (unitOf floatTwice)) : Cfg.SsaInt (Compile.ssa (unitOf floatTwice)) :=
  construct_ssaInt hok fun f hf lb hlb => by
    simp only [unitOf, List.mem_singleton] at hf
    subst hf
    simp only [floatTwice, fn, List.mem_cons, List.not_mem_nil, or_false] at hlb
    rcases hlb with rfl | rfl <;> exact List.nodup_nil

/-- `x + 1`. -/
def e1 : Expr .cint := .bin .add tx (c 1)

def vfBody : List Inst := [.op (.set x (c 2)), .op (.set y e1)]
def vfTerm : Term := .ret (some ⟨.cint, .temp y⟩)
def vf : Func := fn 0 [(0, blk [] vfBody vfTerm)]

theorem vf_eqn : Eqn vf y e1 0 1 where
  site := ⟨_, rfl, rfl⟩
  nf := rfl
  ops z hz := by
    simp only [e1, tx, c, exprVars, List.append_nil, List.mem_singleton] at hz
    subst hz; rfl
  noSlot := rfl

theorem vf_scope {i : Nat} (hi : 1 < i) : Scope vf 0 1 0 i := .inl ⟨rfl, hi⟩

/-- **The value lemma on a run of `vf`**: from an execution at `vf`'s
entry, the two assignments run (`Step.op`), the execution's point is
`(0, 2)` (`adv`), and there the value lemma gives `x + 1`'s value as
`y`'s, which is 3. -/
theorem vf_run {gs : List Cfg.Unit} (hgs : ∀ g ∈ gs, SsaInt g) {E : C.EnvSpec} {m₀ : C.Mem} {a : Act}
    {stk : List Frame} {m : C.Mem} {log : List C.Event} {ps : List Pt} (hf : a.fn = vf)
    (ht : Track gs E m₀ (.run vfBody vfTerm a stk m, log) ((0, 0) :: ps)) :
    ∃ a₂ : Act, Track gs E m₀ (.run [] vfTerm a₂ stk m, log) ((0, 2) :: ps) ∧
      a₂.temps ⟨.cint, y⟩ = .int 3 ∧ e1.eval (a₂.ctx gs) a₂.temps = some (a₂.temps ⟨.cint, y⟩) := by
  let a₁ : Act := { a with temps := a.temps.set ⟨.cint, x⟩ (.int 2) }
  let a₂ : Act := { a₁ with temps := a₁.temps.set ⟨.cint, y⟩ (.int 3) }
  have h₁ : (c 2).eval (a.ctx gs) a.temps = some (.int 2) := rfl
  have h₂ : e1.eval (a₁.ctx gs) a₁.temps = some (.int 3) := by
    simp only [e1, tx, c, Expr.eval, a₁, Temps.set]
    rfl
  have s₁ : (lts gs E).step (.run vfBody vfTerm a stk m, log) none (.run [.op (.set y e1)] vfTerm a₁ stk m, log) :=
    ⟨Step.op rfl rfl (InstrStep.set h₁), by simp⟩
  have t₁ := Track.step ht s₁
  simp only [adv, vfBody, ite_true] at t₁
  have s₂ : (lts gs E).step (.run [.op (.set y e1)] vfTerm a₁ stk m, log) none (.run [] vfTerm a₂ stk m, log) :=
    ⟨Step.op rfl rfl (InstrStep.set h₂), by simp⟩
  have t₂ := Track.step t₁ s₂
  simp only [adv, ite_true] at t₂
  refine ⟨a₂, t₂, by simp [a₂, Temps.set], ?_⟩
  obtain ⟨-, -, -, -, -, -, hH⟩ := ssa_value_at hgs t₂
  have hf₂ : a₂.fn = vf := hf
  exact hH .cint y e1 0 1 (hf₂ ▸ vf_eqn) (hf₂ ▸ vf_scope (by decide))

/-- Across blocks: `x := 2` in the entry, which dominates block 1. -/
def vg : Func := fn 0 [(0, blk [] [.op (.set x (c 2))] (go 1)), (1, blk [] [] (.ret (some ⟨.cint, tx⟩)))]

theorem path_start {f : Func} {l₀ : IR.Label} : ∀ {ls : List IR.Label} {l : IR.Label}, Path f l₀ ls l → l₀ ∈ ls
  | _, _, .refl => List.mem_singleton_self _
  | _, _, .step h _ => List.mem_cons_of_mem _ (path_start h)

theorem vg_eqn : Eqn vg x (c 2) 0 0 := ⟨⟨_, rfl, rfl⟩, rfl, fun _ h => by simp [c, exprVars] at h, rfl⟩

/-- The distinct-block case of `Scope`: the entry dominates block 1. -/
theorem vg_scope : Scope vg 0 0 1 0 := .inr ⟨by decide, fun _ h => path_start h⟩

/-! ### Executions from the start

The environment calls in to a function `f` (no parameters) whose block
is shared at 64 (`memF`), under the default contract (`EnvSpec`'s,
which allows every call in): an execution from `(.wait [] memF, [])`
at `f`'s entry (`track_entry`). From there `vf` runs its two
assignments (`vf_reach`), and `vg` its assignment and its jump to block
1, where the entry's equation holds (`vg_reach`). The units' SSA form
is a hypothesis, as for `floatTwice` (`Ssa.checkUnit` accepts them). -/

/-- `f`'s function block, shared at 64. -/
def fBlk : C.Block := C.SemTests.blk0 .untyped 1 1 (.function (some 0) "f") .unit (some 64) true

def memF : C.Mem := C.SemTests.mem1 fBlk

/-- A call in at 64, no arguments, no operations, an empty stack range. -/
def evF : C.Event := .callIn 64 [] [] 0 0

theorem track_entry {f : Func} (hname : f.name.name = "f") (hsig : f.abiParams = []) (hps : f.params = [])
    (hva : f.va = none) {eb : Block} (heb : f.block f.entry = some eb) :
    Track [unitOf f] {} memF (.run eb.body eb.term (Act.start 0 f (fun _ => none) [] []) [] memF, [evF]) [(f.entry, 0)] := by
  have hs : Step instrSem [unitOf f] {} [] (.wait [] memF) (some evF)
      (.run eb.body eb.term (Act.start 0 f (fun _ => none) [] []) (recordEv [] evF) memF) :=
    Step.callIn (m₂ := memF) (vs := []) (σ := fun _ => none) (m₃ := memF) (bs := []) trivial
      ⟨0, fBlk, "f", rfl, rfl, rfl, rfl, rfl, by simp [funcIn, unitOf, hname], hva⟩ .nil (by rw [hsig]; exact .nil)
      (by rw [hps, Cfg.Func.slotArgs_nil]; exact .nil) heb (fun ⟨_, _, _, _, _, _, _, hlt, _⟩ => absurd hlt (Nat.lt_irrefl 0))
  exact Track.step Track.start ⟨hs, rfl⟩

#guard Ssa.checkUnit (unitOf vf) && Ssa.checkUnit (unitOf vg)

theorem singleton_ssa {f : Func} (h : SsaInt (unitOf f)) : ∀ g ∈ [unitOf f], SsaInt g := by
  intro g hg
  rw [List.mem_singleton] at hg
  subst hg; exact h

/-- **`vf` from the start**: called in, it runs both assignments, and at
the execution's point `(0, 2)` the value lemma gives `y = x + 1 = 3`. -/
theorem vf_reach (hssa : SsaInt (unitOf vf)) :
    ∃ a₂ : Act, Track [unitOf vf] {} memF (.run [] vfTerm a₂ [] memF, [evF]) [(0, 2)] ∧
      a₂.temps ⟨.cint, y⟩ = .int 3 ∧ e1.eval (a₂.ctx [unitOf vf]) a₂.temps = some (a₂.temps ⟨.cint, y⟩) :=
  vf_run (singleton_ssa hssa) rfl (track_entry (eb := blk [] vfBody vfTerm) rfl rfl rfl rfl rfl)

/-- **`vg` from the start**: called in, it runs `x := 2` and its jump;
at the execution's point `(1, 0)`, block 1 is reachable and the entry's
equation, in scope by dominance, gives `x = 2`. -/
theorem vg_reach (hssa : SsaInt (unitOf vg)) :
    ∃ a : Act, Track [unitOf vg] {} memF (.run [] (.ret (some ⟨.cint, tx⟩)) a [] memF, [evF]) [(1, 0)] ∧
      Reachable vg 1 ∧ a.temps ⟨.cint, x⟩ = .int 2 := by
  have t₀ := track_entry (f := vg) (eb := blk [] [.op (.set x (c 2))] (go 1)) rfl rfl rfl rfl rfl
  let a₀ := Act.start 0 vg (fun _ => none) [] []
  let a₁ : Act := { a₀ with temps := a₀.temps.set ⟨.cint, x⟩ (.int 2) }
  let blk₁ : Block := blk [] [] (.ret (some ⟨.cint, tx⟩))
  have s₁ : (lts [unitOf vg] {}).step (.run [.op (.set x (c 2))] (go 1) a₀ [] memF, [evF]) none
      (.run [] (go 1) a₁ [] memF, [evF]) := ⟨Step.op rfl rfl (InstrStep.set rfl), by simp⟩
  have t₁ := Track.step t₀ s₁
  simp only [adv] at t₁
  have s₂ : (lts [unitOf vg] {}).step (.run [] (go 1) a₁ [] memF, [evF]) none
      (.run blk₁.body blk₁.term (a₁.enter blk₁ []) [] memF, [evF]) :=
    ⟨Step.jump ⟨rfl, [], rfl, rfl, rfl⟩, by simp⟩
  have t₂ := Track.step t₁ s₂
  simp only [adv, go] at t₂
  refine ⟨a₁.enter blk₁ [], t₂, ?_⟩
  obtain ⟨-, -, -, -, -, hr, hH⟩ := ssa_value_at (singleton_ssa hssa) t₂
  have h := hH .cint x (c 2) 0 0 vg_eqn vg_scope
  refine ⟨hr, ?_⟩
  have hc : (c 2).eval ((a₁.enter blk₁ []).ctx [unitOf vg]) (a₁.enter blk₁ []).temps = some (.int 2) := rfl
  rw [hc] at h
  exact (Option.some.inj h).symm

/-! ### The exclusions -/

/-- A floating destination: `fx := 0.0`. -/
def fz : Expr (.flt .f64) := .fconst 0

/-- An integer destination reading a floating temporary, and one
converting a floating constant. -/
def vh : Func := fn 0 [(0, blk [] [.op (.set fx fz), .op (.set y (.ftoi (.temp fx))), .op (.set x (.ftoi fz))] vfTerm)]

/-- No equation has a floating destination. -/
example : ¬ Eqn vh fx fz 0 0 := fun h => absurd h.nf (by decide)

/-- No equation reads a floating temporary. -/
example : ¬ Eqn vh y (.ftoi (.temp fx)) 0 1 := fun h => absurd (h.ops ⟨.flt .f64, fx⟩ (by simp [exprVars])) (by decide)

/-- A floating constant operand is allowed. -/
example : Eqn vh x (.ftoi fz) 0 2 := ⟨⟨_, rfl, rfl⟩, rfl, fun _ h => by simp [fz, exprVars] at h, rfl⟩

/-- `floatArm` (`Compile/SsaTests.lean`): its floating temporary's one
definition does not dominate its use after a join, so its output fails
`Ssa.check` on dominance; its non-floating temporaries are in SSA form. -/
theorem floatArm_ssaInt (hok : Cfg.Ok (unitOf floatArm)) : Cfg.SsaInt (Compile.ssa (unitOf floatArm)) :=
  construct_ssaInt hok fun f hf lb hlb => by
    simp only [unitOf, List.mem_singleton] at hf
    subst hf
    simp only [floatArm, fn, List.mem_cons, List.not_mem_nil, or_false] at hlb
    rcases hlb with rfl | rfl | rfl | rfl <;> exact List.nodup_nil

/-! ### Terminal states

A terminal state has no activations, so an execution reaching one has
no points: a trap, from any point (`adv`), and any execution reaching
`.trapped` (`track_trapped`). -/

example (gs : List Cfg.Unit) (a : Act) (stk : List Frame) (m : C.Mem) (pts : List Pt) :
    adv gs (.run [] .trap a stk m) pts .trapped = [] := rfl

theorem track_trapped {gs : List Cfg.Unit} (hgs : ∀ g ∈ gs, SsaInt g) {E : C.EnvSpec} {m₀ : C.Mem}
    {log : List C.Event} {pts : List Pt} (h : Track gs E m₀ (.trapped, log) pts) : pts = [] :=
  track_at hgs h

/-! ### Integers renamed, floats kept, in one function

`x` and `fx` each defined twice, then used: construction renames `x`'s
definitions apart and keeps `fx`'s two, so the output has
`Cfg.SsaInt` (by `construct_ssaInt`, given `Cfg.Ok`) and not `Cfg.Ssa`. -/

def both : Func :=
  { fn 0
      [(0, blk [] [.op (.set x (c 1)), .op (.load fx (.slot 0) 8 .plain)] (go 1)),
       (1, blk [] [.op (.set x (.bin .add tx (c 1))), .op (.load fx (.slot 0) 8 .plain),
          .op (.store (.slot 0) (.temp fx) 8)] (.ret (some ⟨.cint, tx⟩)))]
    with slots := floatTwice.slots }

#guard Cfg.checkFunc both && !Ssa.check both && !Ssa.check (ssaOf both)
/-- The integer definition sites' temporaries. -/
def intSites (f : Func) : List ATemp := ((Ssa.defSites f).filter (·.1.1 == .cint)).map (·.1)

#guard siteCount (ssaOf both) ⟨.flt .f64, fx⟩ == 2 && siteCount both ax == 2 &&
  (intSites (ssaOf both)).length == 2 && (intSites (ssaOf both)).eraseDups.length == 2

/-- The uses renamed: block 1's `x + 1` reads block 0's version, the
return reads block 1's, and the store reads `fx` itself. -/
def bothUses (f : Func) : Bool :=
  match f.block 0, f.block 1 with
  | some { body := [.op (.set (t := .cint) d₀ _), _], .. },
    some { body := [.op (.set (t := .cint) d₁ (.bin .add (.temp u₁) _)), _, .op (.store _ (.temp s) _)],
           term := .ret (some ⟨.cint, .temp r⟩), .. } =>
    u₁.idx == d₀.idx && r.idx == d₁.idx && d₀.idx != d₁.idx && s.idx == fx.idx
  | _, _ => false

#guard bothUses (ssaOf both)

theorem both_ssaInt (hok : Cfg.Ok (unitOf both)) : Cfg.SsaInt (Compile.ssa (unitOf both)) :=
  construct_ssaInt hok fun f hf lb hlb => by
    simp only [unitOf, List.mem_singleton] at hf
    subst hf
    simp only [both, fn, List.mem_cons, List.not_mem_nil, or_false] at hlb
    rcases hlb with rfl | rfl <;> exact List.nodup_nil

/-- No equation reads a slot's address. -/
example : ¬ Eqn (fn 0 [(0, blk [] [.op (.set (⟨5⟩ : Temp .ptr) (.slot 0))] vfTerm)]) (⟨5⟩ : Temp .ptr) (.slot 0) 0 0 :=
  fun h => absurd h.noSlot (by decide)

#guard !noSlot (.slot 0 : Expr .ptr)
#guard noSlot e1
#guard Cfg.check (unitOf floatTwice)

end VerifiedCC.Proof.Ssa.ValueTests
