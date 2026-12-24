/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsR1

/-!
# Regression tests of the C semantics: `goto` in a function with a volatile parameter

A function with a volatile parameter runs `volEntry`, its body in a block
after the parameters' initialisations (`CallStep.internalVol`). Its
`goto`s to labels of its statements (not of a statement expression's,
which `Cont.seekIn` finds) seek their label in that statement (`Step.gotoLeave`,
`Step.gotoS`, `Step.gotoUB`), so the continuation a jump builds is the one
the function runs: it keeps `volEntry`'s block frame (`.seq []`, the rest
of that block after the body, and `.endBlock []`, the block's end, which
frees nothing) under the body's frames, as the function's own entry put it
there. The tests are definitions-only, on the tree of
`void f(volatile int p) { int x; goto F; B: 1; { int y; goto B; F: 1; } goto B; goto M; }`,
whose `goto M` has no label: a tree the frontend does not produce
(6.8.6.1p1), kept for the missing-label test:

* `seek` finds the labels with `volEntry`'s frames first
  (`vol_entry_seek`);
* a backward `goto B`, out of no block, continues at `B` with exactly
  that continuation (`vol_goto_back`);
* a forward `goto F` into `y`'s block enters it on top of that
  continuation, or is undefined, and then only if no entry exists
  (`vol_goto_forward`, `vol_goto_forward_step`); where `y` can be placed,
  its one step is the entry (`vol_goto_forward_placed`);
* `goto B` out of `y`'s block first ends `y`, then continues at `B` from
  the same continuation (`vol_goto_leave`, `vol_goto_leave_then`);
* a `goto` into a block whose object cannot be placed is undefined, and
  that is its only step (`vol_goto_ub`, `vol_goto_ub_only`); the block
  is what remains of its path after the kept part, `volEntry`'s
  (`vol_goto_ub_kept`);
* a `goto` to a label the function does not have takes no step
  (`vol_goto_missing`): `volEntry` adds no label. From C source the
  frontend refuses such a `goto` (`stmt.undefined-label`), and the
  intake an elaborated tree with one (`slice.goto`);
* control: with `p` not volatile the function runs its body, and the
  backward `goto B` continues without `volEntry`'s frame
  (`novol_goto_back`).

`scripts/mutation_check.py` (`vol-goto-seek-body`) checks that
`vol_goto_back` rejects `Step.gotoS` seeking in the body instead.
-/

namespace VerifiedCC.C.SemTestsVolGoto

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1

variable (log : List Event)

/-! ### The functions

The fixtures are this module's own: it imports none of the other jump
tests, so the mutant's build reaches it whatever those modules do. -/

/-- `1;`, a statement of the tests (its contents do not matter). -/
def sx : Stmt := .expr (ex (.intConst 1))

def lvx : LocalVar := { name := "x", type := intTy, align := 4, loc := default }
def lvy : LocalVar := { name := "y", type := intTy, align := 4, loc := default }

def vintTy : QualType := .mk (.int .int) { volatile := true } none

/-- `volatile int p`. -/
def pV : Param := { var := { name := "p", type := vintTy, align := 4, loc := default }, incoming := intTy }
/-- `int p`, for the control. -/
def pN : Param := { var := { name := "p", type := intTy, align := 4, loc := default }, incoming := intTy }

/-- `{ int y; goto B; F: 1; }` -/
def gInner : Stmt := .block #["y"] #[.goto "B", .label "F" sx]
/-- `{ int x; goto F; B: 1; gInner goto B; goto M; }` -/
def gBody : Stmt := .block #["x"] #[.goto "F", .label "B" sx, gInner, .goto "B", .goto "M"]

def fbV : FunctionBody := { params := #[pV], locals := #[lvx, lvy], body := gBody }
def fbN : FunctionBody := { params := #[pN], locals := #[lvx, lvy], body := gBody }

/-- `p` in block 0, `x` in block 1, `y` not live. -/
def actV : Act :=
  { unit := 0, fn := mainFd fbV, body := fbV,
    locals := fun v => if v = "p" then some 0 else if v = "x" then some 1 else none, va := none }
/-- As `actV`, with `y` in block 2. -/
def actV' : Act :=
  { actV with locals := fun v => if v = "p" then some 0 else if v = "x" then some 1 else if v = "y" then some 2 else none }
def actN : Act := { actV with fn := mainFd fbN, body := fbN }

/-- The bottom of the activation's continuation inside the body, as the
function's entry builds it: `volEntry`'s block (the rest after the body,
none, and its end), then the parameters' block. -/
def vBase : Cont := .seq [] (.endBlock [] (.endBlock [0] .stop))
/-- The same without a volatile parameter: the parameters' block only. -/
def nBase : Cont := .endBlock [0] .stop

/-- `volEntry`'s frames come first on the path to each label. -/
theorem vol_entry_seek : hasVolParam fbV = true ∧
    seek (.label "B") (volEntry fbV) =
      some ([.block [], .seq [], .block ["x"], .seq [gInner, .goto "B", .goto "M"]], .label "B" sx) ∧
    seek (.label "F") (volEntry fbV) =
      some ([.block [], .seq [], .block ["x"], .seq [.goto "B", .goto "M"], .block ["y"], .seq []], .label "F" sx) ∧
    seek (.label "M") (volEntry fbV) = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Backward, out of no block (`Step.gotoS`) -/

/-- The continuation at the `goto B` after the inner block. -/
def kBackV : Cont := .seq [.goto "M"] (.endBlock [1] vBase)
/-- The continuation at `B`: the rest of the outer block, then `x`'s
block, then `volEntry`'s. -/
def kBV : Cont := .seq [gInner, .goto "B", .goto "M"] (.endBlock [1] vBase)

/-- **A backward `goto` keeps `volEntry`'s frame.** Its one step, to `B`,
leaves and enters no block, and continues with `kBV`: the rest of the
body's block, `x`'s block and `volEntry`'s block. -/
theorem vol_goto_back (E : EnvSpec) (stk : List Frame) (m : Mem) (s' : State) :
    Step LU E log (.stmt (.goto "B") kBackV actV stk m) none s' ↔ s' = .stmt (.label "B" sx) kBV actV stk m := by
  have hs : seek (.label "B") (if hasVolParam actV.body then volEntry actV.body else actV.body.body) =
      some ([.block [], .seq [], .block ["x"], .seq [gInner, .goto "B", .goto "M"]], .label "B" sx) := rfl
  have hk : keptPart actV kBackV.scopes [.block [], .seq [], .block ["x"], .seq [gInner, .goto "B", .goto "M"]]
      kBackV.base = (kBV, []) := rfl
  constructor
  · intro h
    cases h with
    | gotoLeave h₁ h₂ h₃ =>
      rw [hs] at h₁; cases h₁
      rw [hk] at h₂; cases h₂
      obtain ⟨b, hb, hb'⟩ := h₃
      exact absurd (by simpa [kBackV, kBV, vBase, Cont.scopes] using hb) hb'
    | gotoS h₁ h₂ _ hen =>
      rw [hs] at h₁; cases h₁
      rw [hk] at h₂; cases h₂
      cases hen; rfl
    | gotoUB h₁ h₂ _ _ hne =>
      rw [hs] at h₁; cases h₁
      rw [hk] at h₂; cases h₂
      exact (hne ⟨_, _, _, .nil⟩).elim
    | gotoInLeave h₁ | gotoInS h₁ | gotoInUB h₁ => simp [kBackV, vBase, Cont.seekIn] at h₁
  · rintro rfl
    exact .gotoS hs hk (by decide) .nil

/-! ### Forward, into a block (`Step.gotoS`, `Step.gotoUB`) -/

/-- The continuation at the first statement, `goto F`. -/
def kStartV : Cont := .seq [.label "B" sx, gInner, .goto "B", .goto "M"] (.endBlock [1] vBase)
/-- The part of `goto F`'s path it keeps: the rest of the outer block
after the inner one, `x`'s block and `volEntry`'s. -/
def kFV : Cont := .seq [.goto "B", .goto "M"] (.endBlock [1] vBase)

theorem vol_goto_forward_kept :
    keptPart actV kStartV.scopes [.block [], .seq [], .block ["x"], .seq [.goto "B", .goto "M"], .block ["y"], .seq []]
      kStartV.base = (kFV, [.block ["y"], .seq []]) := rfl

/-- **A forward `goto` into a block enters it on top of `volEntry`'s
frame:** every step it takes enters `y`'s block (`Enter`, on `kFV`) to
`F`, or is undefined, and then no entry exists. -/
theorem vol_goto_forward (E : EnvSpec) (stk : List Frame) (m : Mem) (s' : State)
    (h : Step LU E log (.stmt (.goto "F") kStartV actV stk m) none s') :
    (s' = .wrong ∧ ¬ ∃ a' m' k', Enter LU actV m [.block ["y"], .seq []] kFV a' m' k') ∨
      ∃ a' m' k', Enter LU actV m [.block ["y"], .seq []] kFV a' m' k' ∧
        s' = .stmt (.label "F" sx) k' a' stk m' := by
  have hs : seek (.label "F") (if hasVolParam actV.body then volEntry actV.body else actV.body.body) =
      some ([.block [], .seq [], .block ["x"], .seq [.goto "B", .goto "M"], .block ["y"], .seq []], .label "F" sx) := rfl
  cases h with
  | gotoLeave h₁ h₂ h₃ =>
    rw [hs] at h₁; cases h₁
    rw [vol_goto_forward_kept] at h₂; cases h₂
    obtain ⟨b, hb, hb'⟩ := h₃
    exact absurd (by simpa [kStartV, kFV, vBase, Cont.scopes] using hb) hb'
  | gotoS h₁ h₂ _ hen =>
    rw [hs] at h₁; cases h₁
    rw [vol_goto_forward_kept] at h₂; cases h₂
    exact .inr ⟨_, _, _, hen, rfl⟩
  | gotoUB h₁ h₂ _ _ hne =>
    rw [hs] at h₁; cases h₁
    rw [vol_goto_forward_kept] at h₂; cases h₂
    exact .inl ⟨rfl, hne⟩
  | gotoInLeave h₁ | gotoInS h₁ | gotoInUB h₁ => simp [kStartV, vBase, Cont.seekIn] at h₁

/-- And each such entry is a step. -/
theorem vol_goto_forward_step (E : EnvSpec) (stk : List Frame) (m : Mem) {a' : Act} {m' : Mem} {k' : Cont}
    (hen : Enter LU actV m [.block ["y"], .seq []] kFV a' m' k') :
    Step LU E log (.stmt (.goto "F") kStartV actV stk m) none (.stmt (.label "F" sx) k' a' stk m') :=
  .gotoS rfl vol_goto_forward_kept (by decide) hen

/-- The memory after `y`'s allocation. -/
def mYV (m : Mem) : Mem := (m.alloc 4 4 (LU.declTy actV.unit lvy.type) (.object true) .unit false).1

/-- **Where `y` can be placed, the forward `goto`'s one step is the
entry:** `y` gets the next block, and control continues at `F` with
`y`'s block on `kFV`, `volEntry`'s frame included; not `.wrong`. -/
theorem vol_goto_forward_placed (E : EnvSpec) (stk : List Frame) (m : Mem) (s' : State)
    (hc : ∃ pl, (mYV m).Consistent pl)
    (h : Step LU E log (.stmt (.goto "F") kStartV actV stk m) none s') :
    s' = .stmt (.label "F" sx) (.seq [] (.endBlock [m.next] kFV)) (actV.bind "y" m.next) stk (mYV m) := by
  have hen : Enter LU actV m [.block ["y"], .seq []] kFV (actV.bind "y" m.next) (mYV m)
      (.seq [] (.endBlock [m.next] kFV)) :=
    .block (.cons (lv := lvy) rfl rfl hc .nil) (.seq .nil)
  rcases vol_goto_forward log E stk m s' h with ⟨-, hno⟩ | ⟨a', m', k', hen', rfl⟩
  · exact absurd ⟨_, _, _, hen⟩ hno
  · cases hen' with
    | block hal hen' =>
      cases hal with
      | cons hlv hsz _ hal =>
        cases hal
        cases hen' with
        | seq hen' =>
          cases hen'
          have h1 : actV.localVar "y" = some lvy := rfl
          rw [h1] at hlv; cases hlv
          have h2 : objSize LU.target (LU.comps actV.unit) (LU.enums actV.unit) lvy.type.ty = some 4 := rfl
          rw [h2] at hsz; cases hsz
          rfl

/-! ### Out of a block (`Step.gotoLeave`) -/

/-- The continuation at `goto B`, the first statement of the inner
block, with `y` in block 2. -/
def kInV : Cont := .seq [.label "F" sx] (.endBlock [2] (.seq [.goto "B", .goto "M"] (.endBlock [1] vBase)))

/-- **A `goto` out of a block keeps `volEntry`'s frame:** `goto B` from
inside the inner block first ends `y`'s block 2, and continues from
`kBV` (with `y` still bound, as `goto_out_frees`). -/
theorem vol_goto_leave (E : EnvSpec) (stk : List Frame) (m : Mem) :
    Step LU E log (.stmt (.goto "B") kInV actV' stk m) none (.stmt (.goto "B") kBV actV' stk (m.freeAll [2])) :=
  .gotoLeave (fs := [.block [], .seq [], .block ["x"], .seq [gInner, .goto "B", .goto "M"]]) (t := .label "B" sx)
    (rest := []) rfl rfl ⟨2, by decide, by decide⟩

/-- Then, from the state it leaves, the `goto` continues at `B` with
`kBV`, leaving and entering nothing more (`y` stays bound to its dead
block 2, which `kBV` does not hold). -/
theorem vol_goto_leave_then (E : EnvSpec) (stk : List Frame) (m : Mem) :
    Step LU E log (.stmt (.goto "B") kBV actV' stk (m.freeAll [2])) none
      (.stmt (.label "B" sx) kBV actV' stk (m.freeAll [2])) :=
  .gotoS (fs := [.block [], .seq [], .block ["x"], .seq [gInner, .goto "B", .goto "M"]]) rfl rfl (by decide) .nil

/-! ### Into a block whose object cannot be placed (`Step.gotoUB`) -/

/-- `char big[1UL << 47]`, as `SemTestsCompLit.bigLv`. -/
def bigLv : LocalVar :=
  { name := "big", type := .mk (.array (.mk (.int .char) {} none) (.fixed (2 ^ 47))) {} none, align := 1,
    loc := default }

/-- An object of `2 ^ 47` bytes cannot be placed (`Block.Fits`), as
`SemTestsCompLit.big_unplaceable`. -/
theorem big_unplaceable (m : Mem) (al : Nat) {ty : DeclTy} (k : BlockKind) :
    ¬ ∃ pl, Mem.Consistent (m.alloc (2 ^ 47) al ty k .unit false).1 pl := by
  rintro ⟨pl, hc⟩
  obtain ⟨-, -, ⟨hal, hle, -⟩, -⟩ := hc.1 m.next _ (by simp [Mem.alloc, Mem.update] <;> rfl)
  simp only [Mem.addrBound] at hal hle
  omega

/-- `void g(volatile int p) { goto L; { char big[1UL << 47]; L: 1; } }` -/
def fbU : FunctionBody := { params := #[pV], locals := #[bigLv], body := .block #[] #[.goto "L", .block #["big"] #[.label "L" sx]] }
def actU : Act := { unit := 0, fn := mainFd fbU, body := fbU, locals := fun v => if v = "p" then some 0 else none, va := none }
def kU : Cont := .seq [.block #["big"] #[.label "L" sx]] (.endBlock [] vBase)

/-- The part of `goto L`'s path it keeps is `volEntry`'s block and the
body's, up to `big`'s block, which reaching `L` would enter. -/
theorem vol_goto_ub_kept :
    seek (.label "L") (volEntry fbU) =
      some ([.block [], .seq [], .block [], .seq [], .block ["big"], .seq []], .label "L" sx) ∧
    keptPart actU kU.scopes [.block [], .seq [], .block [], .seq [], .block ["big"], .seq []] kU.base =
      (.seq [] (.endBlock [] vBase), [.block ["big"], .seq []]) :=
  ⟨rfl, rfl⟩

theorem big_no_allocU (m : Mem) : ¬ ∃ a' m' bs, AllocLocals LU actU m ["big"] a' m' bs := by
  rintro ⟨a', m', bs, h⟩
  cases h with
  | cons hl hn hp _ =>
    have e : actU.localVar "big" = some bigLv := rfl
    rw [e] at hl; cases hl
    have e' : objSize LU.target (LU.comps actU.unit) (LU.enums actU.unit) bigLv.type.ty = some (2 ^ 47) := rfl
    rw [e'] at hn; cases hn
    exact big_unplaceable _ _ _ hp

/-- **A `goto` into a block whose object cannot be placed is undefined**
(`Step.gotoUB`), in a function with a volatile parameter. -/
theorem vol_goto_ub (E : EnvSpec) (stk : List Frame) (m : Mem) :
    Step LU E log (.stmt (.goto "L") kU actU stk m) none .wrong := by
  refine .gotoUB vol_goto_ub_kept.1 vol_goto_ub_kept.2 (fun b hb => hb) ?_ ?_
  · intro xs hxs x hx
    simp at hxs; subst hxs; simp at hx; subst hx
    exact ⟨bigLv, rfl, rfl⟩
  · rintro ⟨a', m', k', h⟩
    cases h with
    | block hal _ => exact big_no_allocU m ⟨_, _, _, hal⟩

/-- And it is the `goto`'s only step: it leaves no block, and no entry
of `big`'s block exists, so no defined step reaches `L`. -/
theorem vol_goto_ub_only (E : EnvSpec) (stk : List Frame) (m : Mem) (s' : State)
    (h : Step LU E log (.stmt (.goto "L") kU actU stk m) none s') : s' = .wrong := by
  have hs : seek (.label "L") (if hasVolParam actU.body then volEntry actU.body else actU.body.body) =
      some ([.block [], .seq [], .block [], .seq [], .block ["big"], .seq []], .label "L" sx) := rfl
  cases h with
  | gotoLeave h₁ h₂ h₃ =>
    rw [hs] at h₁; cases h₁
    rw [vol_goto_ub_kept.2] at h₂; cases h₂
    obtain ⟨b, hb, hb'⟩ := h₃
    exact absurd (by simpa [kU, vBase, Cont.scopes] using hb) hb'
  | gotoS h₁ h₂ _ hen =>
    rw [hs] at h₁; cases h₁
    rw [vol_goto_ub_kept.2] at h₂; cases h₂
    cases hen with
    | block hal _ => exact (big_no_allocU m ⟨_, _, _, hal⟩).elim
  | gotoUB => rfl
  | gotoInLeave h₁ | gotoInS h₁ | gotoInUB h₁ => simp [kU, vBase, Cont.seekIn] at h₁

/-! ### A missing label -/

/-- The continuation at the last statement, `goto M`. -/
def kEndV : Cont := .seq [] (.endBlock [1] vBase)

/-- **A `goto` to a label the function does not have takes no step:**
`volEntry` adds no label (`labs_volEntry`), so none of the `goto` rules
applies, neither the defined ones nor `Step.gotoUB`. -/
theorem vol_goto_missing (E : EnvSpec) (stk : List Frame) (m : Mem) (s' : State) :
    ¬ Step LU E log (.stmt (.goto "M") kEndV actV stk m) none s' := by
  have hs : seek (.label "M") (if hasVolParam actV.body then volEntry actV.body else actV.body.body) = none := rfl
  intro h
  cases h with
  | gotoLeave h₁ | gotoS h₁ | gotoUB h₁ => rw [hs] at h₁; cases h₁
  | gotoInLeave h₁ | gotoInS h₁ | gotoInUB h₁ => simp [kEndV, vBase, Cont.seekIn] at h₁

/-! ### Control: no volatile parameter -/

def kBackN : Cont := .seq [.goto "M"] (.endBlock [1] nBase)
def kBN : Cont := .seq [gInner, .goto "B", .goto "M"] (.endBlock [1] nBase)

/-- **Without a volatile parameter nothing changes:** the function runs
its body, `goto B` seeks in it, and continues with the body's frames on
the parameters' block, no `volEntry` frame. -/
theorem novol_goto_back (E : EnvSpec) (stk : List Frame) (m : Mem) (s' : State) :
    Step LU E log (.stmt (.goto "B") kBackN actN stk m) none s' ↔ s' = .stmt (.label "B" sx) kBN actN stk m := by
  have hv : hasVolParam actN.body = false := rfl
  have hs : seek (.label "B") (if hasVolParam actN.body then volEntry actN.body else actN.body.body) =
      some ([.block ["x"], .seq [gInner, .goto "B", .goto "M"]], .label "B" sx) := rfl
  have hk : keptPart actN kBackN.scopes [.block ["x"], .seq [gInner, .goto "B", .goto "M"]] kBackN.base = (kBN, []) := rfl
  constructor
  · intro h
    cases h with
    | gotoLeave h₁ h₂ h₃ =>
      rw [hs] at h₁; cases h₁
      rw [hk] at h₂; cases h₂
      obtain ⟨b, hb, hb'⟩ := h₃
      exact absurd (by simpa [kBackN, kBN, nBase, Cont.scopes] using hb) hb'
    | gotoS h₁ h₂ _ hen =>
      rw [hs] at h₁; cases h₁
      rw [hk] at h₂; cases h₂
      cases hen; rfl
    | gotoUB h₁ h₂ _ _ hne =>
      rw [hs] at h₁; cases h₁
      rw [hk] at h₂; cases h₂
      exact (hne ⟨_, _, _, .nil⟩).elim
    | gotoInLeave h₁ | gotoInS h₁ | gotoInUB h₁ => simp [kBackN, nBase, Cont.seekIn] at h₁
  · rintro rfl
    exact .gotoS hs hk (by decide) .nil

end VerifiedCC.C.SemTestsVolGoto
