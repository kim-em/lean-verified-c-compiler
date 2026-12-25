/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCC.Proof.CStep.CallInMono
import VerifiedCC.Proof.CStep.EraseMarks

/-!
# Tests: a call in's target is judged after its operations (issue #487)

A call in's operations can make its callee callable: in this fixture, a
read of a fragment of a pointer to the callee's live block exposes it
(see `ExposeFrags`), and the read's closure shares it (see
`ExposeClosure`, `Reachable`).
So `Step.callIn`, `Step.callInVol`, `Step.callInUB` judge the target in
the memory after the operations; for `EnvViolation`'s arms, see
`EnvViolation`.

* **A target before the operations still steps** (`callIn_of_before`,
  `callInVol_of_before`, `callInUB_of_before`; see their premises): a
  target before the operations is one after them
  (`callInTarget_envOps`). With a target only after them, the volatile
  and undefined variants can step (`callInVol_after_ops`,
  `callInUB_after_ops`).
* **An attempt to free the callee is the environment's violation**
  (`free_callee_envWrong`). For what permitted operations keep, and under
  which premises, see `callInTarget_envOps`.
* **A call in whose own read makes its callee callable steps** (`callIn_after_reads`):
  a static function's pointer, its bytes at stride 2 in a shared buffer
  (no whole pointer for the closure to see), one fragment of it read by
  the environment in the call in's own operations, at top level. However the read's closure
  goes, the call in is no violation (`callIn_after_reads_ok`), and an
  argument `f` does not take is no violation and has no step
  (`callIn_after_reads_arity`). Its uncovered variant is the
  environment's violation after the read, not before it
  (`uncovered_after_reads`).
  Without the read, the `callIn` event is the environment's violation
  (`callIn_no_read_envWrong`).
-/

namespace VerifiedCC.C.SemTestsCallInVis

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Proof.CStep

variable (log : List Event)

/-! ### A target before the operations still steps -/

/-- **A call in whose target is already there before the operations
still enters its callee**, under `MInv` and when no block at the address
has owner `.envHeap` (`callInTarget_envOps`). -/
theorem callIn_of_before {L : Linked} {E : EnvSpec} {stk m f args ops lo top u d body m₁ m₂ vs dest a' m₃ bs}
    (hw : MInv m) (hown : ∀ b blk, m.blocks b = some blk → blk.addr = some f → blk.owner ≠ .envHeap)
    (hc : ContractOK L E log m₁ stk (.callIn f args ops lo top)) (ht : CallInTarget L m f u d body)
    (hcov : DefCovered L.target (L.comps u) (L.enums u) d.type body = true) (hops : m.EnvOps (E.area log) ops m₁)
    (hv : InArgs L m₁ u d body args m₂ vs dest)
    (hvol : hasVolParam body = false) (hb : BindParams L (Act.startIn u d body dest) m₂ body.params.toList vs a' m₃ bs)
    (hbr : ¬ m₁.EnvMeets lo top) :
    Step L E log (.wait stk m) (some (.callIn f args ops lo top))
      (.stmt body.body (.endBlock bs .stop) a' (recordEv stk (.callIn f args ops lo top)) m₃) :=
  .callIn hc (callInTarget_envOps hops hw hown ht) hcov hops hv hvol hb hbr

/-- **The same for `Step.callInVol`.** -/
theorem callInVol_of_before {L : Linked} {E : EnvSpec} {stk m f args ops lo top u d body m₁ m₂ vs dest a' m₃ bs}
    (hw : MInv m) (hown : ∀ b blk, m.blocks b = some blk → blk.addr = some f → blk.owner ≠ .envHeap)
    (hc : ContractOK L E log m₁ stk (.callIn f args ops lo top)) (ht : CallInTarget L m f u d body)
    (hcov : DefCovered L.target (L.comps u) (L.enums u) d.type body = true) (hops : m.EnvOps (E.area log) ops m₁)
    (hv : InArgs L m₁ u d body args m₂ vs dest)
    (hvol : hasVolParam body = true) (hb : BindParams L (Act.startIn u d body dest) m₂ body.params.toList vs a' m₃ bs)
    (hbr : ¬ m₁.EnvMeets lo top) :
    Step L E log (.wait stk m) (some (.callIn f args ops lo top))
      (.stmt (volEntry body) (.endBlock bs .stop) a' (recordEv stk (.callIn f args ops lo top)) m₃) :=
  .callInVol hc (callInTarget_envOps hops hw hown ht) hcov hops hv hvol hb hbr

/-- **The same for `Step.callInUB`**: the step to `.wrong` is kept. -/
theorem callInUB_of_before {L : Linked} {E : EnvSpec} {stk m f args ops lo top u d body m₁ m₂ vs dest}
    (hw : MInv m) (hown : ∀ b blk, m.blocks b = some blk → blk.addr = some f → blk.owner ≠ .envHeap)
    (hc : ContractOK L E log m₁ stk (.callIn f args ops lo top)) (ht : CallInTarget L m f u d body)
    (hcov : DefCovered L.target (L.comps u) (L.enums u) d.type body = true) (hops : m.EnvOps (E.area log) ops m₁)
    (hv : InArgs L m₁ u d body args m₂ vs dest)
    (hno : ¬ ∃ a' m₃ bs, BindParams L (Act.startIn u d body dest) m₂ body.params.toList vs a' m₃ bs)
    (hbr : ¬ m₁.EnvMeets lo top) :
    Step L E log (.wait stk m) (some (.callIn f args ops lo top)) .wrong :=
  .callInUB hc (callInTarget_envOps hops hw hown ht) hcov hops hv hno hbr

/-! ### Only after the operations -/

/-- **`Step.callInVol` with a target only after the operations**: a
callback with volatile parameters whose operations make its callee
callable (as `callIn_after_reads` for `Step.callIn`) starts. The
premises on the target and the operations hold together
(`after_ops_premises`). Target visibility and parameter binding are
separate premises: the binding, `hb`, is of the selected target's
parameters from `m₂`, the memory the decoding gives in the operations'
outcome, and is met as in `SemTestsAtomics.callInVol_atomic_param`. -/
theorem callInVol_after_ops {L : Linked} {E : EnvSpec} {stk m f args ops lo top u d body m₁ m₂ vs dest a' m₃ bs}
    (_h0 : ¬ ∃ u d body, CallInTarget L m f u d body)
    (hc : ContractOK L E log m₁ stk (.callIn f args ops lo top)) (ht : CallInTarget L m₁ f u d body)
    (hcov : DefCovered L.target (L.comps u) (L.enums u) d.type body = true) (hops : m.EnvOps (E.area log) ops m₁)
    (hv : InArgs L m₁ u d body args m₂ vs dest)
    (hvol : hasVolParam body = true) (hb : BindParams L (Act.startIn u d body dest) m₂ body.params.toList vs a' m₃ bs)
    (hbr : ¬ m₁.EnvMeets lo top) :
    Step L E log (.wait stk m) (some (.callIn f args ops lo top))
      (.stmt (volEntry body) (.endBlock bs .stop) a' (recordEv stk (.callIn f args ops lo top)) m₃) :=
  .callInVol hc ht hcov hops hv hvol hb hbr

/-- **`Step.callInUB` with a target only after the operations**: such a
callback whose parameters cannot be placed is undefined. The
premises on the target and the operations hold together
(`after_ops_premises`); the failure to bind, `hno`, is an additional
premise about `m₂`, the memory the decoding gives in the operations'
outcome, as in `Step.callInUB`. The operations can decide it:
`SemTestsCallSpec.rk_not_admits` has a read that makes a target callable
whose resulting memory cannot bind its parameter. No test yet gives a
concrete instance of this lemma's premises; #350 tracks it. -/
theorem callInUB_after_ops {L : Linked} {E : EnvSpec} {stk m f args ops lo top u d body m₁ m₂ vs dest}
    (_h0 : ¬ ∃ u d body, CallInTarget L m f u d body)
    (hc : ContractOK L E log m₁ stk (.callIn f args ops lo top)) (ht : CallInTarget L m₁ f u d body)
    (hcov : DefCovered L.target (L.comps u) (L.enums u) d.type body = true) (hops : m.EnvOps (E.area log) ops m₁)
    (hv : InArgs L m₁ u d body args m₂ vs dest)
    (hno : ¬ ∃ a' m₃ bs, BindParams L (Act.startIn u d body dest) m₂ body.params.toList vs a' m₃ bs)
    (hbr : ¬ m₁.EnvMeets lo top) :
    Step L E log (.wait stk m) (some (.callIn f args ops lo top)) .wrong :=
  .callInUB hc ht hcov hops hv hno hbr

/-! ### The program: `static void f(void) {}` -/

def voidTy : QualType := .mk .void {} none
def fTy : FunType := .mk voidTy [] false true
def fBody : FunctionBody := { params := #[], locals := #[], body := .ret none }
def fDecl : FunctionDecl :=
  { name := "f", symbol := "f", type := fTy, linkage := .internal, definition := .external, isInline := false,
    noreturn := false, body := some fBody, loc := default }
def unitF : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[fDecl]
def LF : Linked := { target := Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitF] }

/-- `f`'s block, at 64, neither exposed nor shared. -/
def fBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 64, exposed := false, born := 0,
    died := none, shared := false, kind := .function (some 0) "f", owner := .unit, ty := .untyped }
/-- A buffer (`char[16]`) shared with the environment, at 128, holding the bytes of a
pointer to `f` at stride 2 (a synthetic wait state; see `ReadOK`): no 8
consecutive bytes are the whole pointer (see `WordReach`). -/
def bufBlk : Block :=
  { size := 16, align := 1, contents := fun j => if j % 2 = 0 ∧ j < 16 then .frag (.blk 0 0 .whole) (j / 2) else .int 0,
    alive := true, addr := some 128, exposed := true, born := 0, died := none, shared := true,
    kind := .object true, owner := .unit,
    ty := .declared { target := .x86_64_linux, unit := 0, comps := #[], enums := #[], type := .mk (.array (.mk (.int .char) {} none) (.fixed 16)) {} none } }
def mem (f : Block) : Mem :=
  { blocks := fun b => if b = 0 then some f else if b = 1 then some bufBlk else none, next := 2, clock := 1, retMasks := [], handoffViews := [],
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }
/-- Before the call in. -/
def m₀ : Mem := mem fBlk
/-- After the environment reads the buffer's first byte: `f` is exposed
and shared. -/
def m₂ : Mem := mem { fBlk with exposed := true, shared := true }

/-- **The environment cannot call `f` before reading**: `f` is not shared. -/
theorem no_target_m₀ {L : Linked} : ¬ ∃ u d body, CallInTarget L m₀ 64 u d body := by
  rintro ⟨u, d, body, b, blk, x, hb, -, hsh, -, hk, -⟩
  by_cases h0 : b = 0
  · subst h0; simp only [m₀, mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [fBlk] at hsh
  · by_cases h1 : b = 1
    · subst h1; simp only [m₀, mem, h0, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [bufBlk] at hk
    · simp [m₀, mem, h0, h1] at hb

/-- **Reading the buffer's first byte exposes and shares `f`** (`ReadOK`):
the byte is a fragment of the pointer to `f` (`ExposeFrags`), whose
block the closure then shares, being exposed (`Reachable`). -/
theorem read_shares : Mem.ReadOK m₀ 128 64 m₂ := by
  refine ⟨1, bufBlk, 128, m₀.update 0 { fBlk with exposed := true },
    ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩, ?_, .inl rfl, ?_⟩
  · refine .fragLive ⟨fBlk, rfl, rfl⟩ (.blk rfl (Nat.zero_le _) (.mk (.known rfl rfl rfl) rfl)) .nil
  · refine .step (.mk (b := 0) ⟨⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩⟩ rfl rfl (.mk (.known rfl rfl rfl) rfl)) ?_
    have hm : (m₀.update 0 { fBlk with exposed := true }).update 0
        { fBlk with exposed := true, shared := true } = m₂ := by
      simp only [m₂, mem, m₀, Mem.update, Mem.mk.injEq, and_true]
      funext b; by_cases h0 : b = 0 <;> simp [h0]
    rw [hm]
    refine .done fun b blk _ hb => ?_
    by_cases h0 : b = 0
    · subst h0; simp only [m₂, mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; rfl
    · by_cases h1 : b = 1
      · subst h1; simp only [m₂, mem, h0, ↓reduceIte, Option.some.injEq] at hb; subst hb; rfl
      · simp [m₂, mem, h0, h1] at hb

/-- `f` is the target at 64 after the read. -/
theorem target_m₂ : CallInTarget LF m₂ 64 0 fDecl fBody := ⟨0, _, "f", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### A call in whose own read makes its callee callable steps -/

/-- **The environment's top-level call of `f`, whose own operations read
the buffer's first byte, enters `f`** (`Step.callIn`, issue #487): the
target is judged after the read. Judged before it, there is none
(`no_target_m₀`). -/
theorem callIn_after_reads :
    Step LF EnvSpec.any log (.wait [] m₀) (some (.callIn 64 [] [.read 128 64] 0 0))
      (.stmt fBody.body (.endBlock [] .stop) (Act.start 0 fDecl fBody)
        (recordEv [] (.callIn 64 [] [.read 128 64] 0 0)) m₂) :=
  .callIn trivial target_m₂ rfl (.read read_shares .nil) (.scalar rfl .nil) rfl .nil (Mem.not_envMeets_zero _ _)

/-! ### Whichever closure the environment's read takes -/

/-- Every block of `m'` is a block of `m` of the same kind, and every
live, exposed, revealed block of `m` stays so, at the same address and
of the same kind. -/
def Keeps (m m' : Mem) : Prop :=
  (∀ b blk', m'.blocks b = some blk' → ∃ blk, m.blocks b = some blk ∧ blk'.kind = blk.kind) ∧
  ∀ b blk a, m.blocks b = some blk → blk.alive = true → blk.exposed = true → blk.addr = some a →
    ∃ blk', m'.blocks b = some blk' ∧ blk'.alive = true ∧ blk'.exposed = true ∧ blk'.addr = some a ∧
      blk'.kind = blk.kind

theorem Keeps.refl (m : Mem) : Keeps m m :=
  ⟨fun _ blk' h => ⟨blk', h, rfl⟩, fun _ blk _ h ha he hr => ⟨blk, h, ha, he, hr, rfl⟩⟩

theorem Keeps.trans {m₁ m₂ m₃ : Mem} (h₁ : Keeps m₁ m₂) (h₂ : Keeps m₂ m₃) : Keeps m₁ m₃ := by
  refine ⟨fun b blk₃ h => ?_, fun b blk a h ha he hr => ?_⟩
  · obtain ⟨blk₂, h₂', hk₂⟩ := h₂.1 b blk₃ h
    obtain ⟨blk₁, h₁', hk₁⟩ := h₁.1 b blk₂ h₂'
    exact ⟨blk₁, h₁', hk₂.trans hk₁⟩
  · obtain ⟨blk₂, hb₂, ha₂, he₂, hr₂, hk₂⟩ := h₁.2 b blk a h ha he hr
    obtain ⟨blk₃, hb₃, ha₃, he₃, hr₃, hk₃⟩ := h₂.2 b blk₂ a hb₂ ha₂ he₂ hr₂
    exact ⟨blk₃, hb₃, ha₃, he₃, hr₃, hk₃.trans hk₂⟩

theorem keeps_update {m : Mem} {x : BlockId} {bx bx' : Block} (hx : m.blocks x = some bx)
    (hk : bx'.kind = bx.kind) (ha : bx'.alive = bx.alive) (he : bx.exposed = true → bx'.exposed = true)
    (hr : ∀ a, bx.addr = some a → bx'.addr = some a) : Keeps m (m.update x bx') := by
  refine ⟨fun b blk' h => ?_, fun b blk a h hal hex hra => ?_⟩
  · by_cases hb : b = x
    · subst hb; rw [update_self] at h; cases h; exact ⟨bx, hx, hk⟩
    · rw [update_ne _ _ hb] at h; exact ⟨blk', h, rfl⟩
  · by_cases hb : b = x
    · subst hb; rw [hx] at h; cases h
      exact ⟨bx', update_self _ _ _, ha ▸ hal, he hex, hr a hra, hk⟩
    · exact ⟨blk, by rw [update_ne _ _ hb]; exact h, hal, hex, hra, rfl⟩

theorem keeps_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Reveal m b m' a) : Keeps m m' := by
  cases h with
  | known => exact Keeps.refl m
  | fresh hb _ hn _ => exact keeps_update hb rfl rfl id fun a' h => by rw [hn] at h; cases h

theorem keeps_share {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Share m b m' a) : Keeps m m' := by
  cases h with
  | mk hr hb => exact (keeps_reveal hr).trans (keeps_update hb rfl rfl (fun _ => rfl) fun _ h => h)

theorem keeps_exposeClosure {roots : List Val} {m m' : Mem} (h : Mem.ExposeClosure roots m m') :
    Keeps m m' := by
  induction h with
  | done => exact Keeps.refl _
  | step hs _ ih => cases hs with | mk _ _ _ hsh => exact (keeps_share hsh).trans ih

/-- A closure ends with everything reachable shared. -/
theorem exposeClosure_final {roots : List Val} {m m' : Mem} (h : Mem.ExposeClosure roots m m') :
    ∀ b blk, Mem.Reachable m' roots b → m'.blocks b = some blk → blk.shared = true := by
  induction h with
  | done h => exact h
  | step _ _ ih => exact ih

/-- **After the read, however the environment's closure goes, `f` is the
target at 64, and every target there is `f`.** -/
theorem read_target {m' : Mem} (h : Mem.ReadOK m₀ 128 64 m') :
    CallInTarget LF m' 64 0 fDecl fBody ∧ ∀ u d body, CallInTarget LF m' 64 u d body → d = fDecl ∧ body = fBody := by
  obtain ⟨b, blk, base, m₁, ⟨hb, -, hobj, -, hra, -⟩, hf, -, hc⟩ := h
  by_cases h0 : b = 0
  · subst h0; simp only [m₀, mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [fBlk, Block.isObject] at hobj
  have h1 : b = 1 := Classical.byContradiction fun h1 => by simp [m₀, mem, h0, h1] at hb
  subst h1; simp only [m₀, mem, h0, ↓reduceIte, Option.some.injEq] at hb; subst hb
  simp only [bufBlk, Option.some.injEq] at hra; subst hra
  have hfr : bufBlk.contents (128 - 128) = .frag (.blk 0 0 .whole) 0 := rfl
  rw [hfr] at hf
  -- the read exposes `f`
  have hm₁ : m₁ = m₀.update 0 { fBlk with exposed := true } := by
    cases hf with
    | fragLive _ hp hrest =>
      cases hrest
      change Mem.PtrToInt m₀ (.blk 0 0 .whole) _ _ at hp
      cases hp with
      | blk _ _ hex =>
        cases hex with
        | mk hrev hb' =>
          cases hrev with
          | known => simp only [m₀, mem, ↓reduceIte, Option.some.injEq] at hb'; subst hb'; rfl
          | fresh hb'' _ hn _ => simp only [m₀, mem, ↓reduceIte, Option.some.injEq] at hb''; subst hb''; cases hn
    | fragDead hl _ => exact absurd ⟨fBlk, rfl, rfl⟩ hl
    | other hne _ => exact absurd rfl (hne _ _)
  subst hm₁
  have hk := keeps_exposeClosure hc
  obtain ⟨blk', hb', hal', hex', hr', hk'⟩ := hk.2 0 { fBlk with exposed := true } 64 (update_self _ _ _) rfl rfl rfl
  have hsh' := exposeClosure_final hc 0 blk' ⟨⟨blk', hb', hal'⟩, .inl ⟨blk', hb', hex'⟩⟩ hb'
  refine ⟨⟨0, blk', "f", hb', hal', hsh', hr', hk', rfl, rfl⟩, ?_⟩
  rintro u d body ⟨b, bk, x, hb, -, -, -, hkd, hdef, -⟩
  obtain ⟨bk₁, hb₁, hk₁⟩ := hk.1 b bk hb
  by_cases h0 : b = 0
  · subst h0; rw [update_self] at hb₁; cases hb₁
    rw [hkd] at hk₁; cases hk₁
    cases hdef; exact ⟨rfl, rfl⟩
  · rw [update_ne _ _ h0] at hb₁
    by_cases h1 : b = 1
    · subst h1; simp only [m₀, mem, h0, ↓reduceIte, Option.some.injEq] at hb₁; subst hb₁
      rw [hkd] at hk₁; cases hk₁
    · simp [m₀, mem, h0, h1] at hb₁

/-- **The same call in is no violation**: whatever memory the read
leaves, `f` is the target and its arguments, none, are read. Judged
before the read, there is no target, and the call in would be one. -/
theorem callIn_after_reads_ok :
    ¬ EnvViolation LF EnvSpec.any log [] m₀ (.callIn 64 [] [.read 128 64] 0 0) := by
  rintro (⟨-, hb⟩ | ⟨m', hops, -, hc | hno | ⟨u, d, body, ht, hno⟩ | hbr⟩)
  rotate_right; · exact Mem.not_envMeets_zero _ _ hbr
  · cases hb with
    | readBad h => exact h 1 bufBlk 128 ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩
    | read _ h => cases h
  · exact hc trivial
  · cases hops with | read hr hn => cases hn; exact hno ⟨_, _, _, (read_target hr).1⟩
  · cases hops with
    | read hr hn =>
      cases hn
      obtain ⟨rfl, rfl⟩ := (read_target hr).2 _ _ _ ht
      exact hno ⟨_, _, _, .scalar rfl .nil⟩

/-- **An argument `f` does not take is no violation after the read, and
no step takes it**: the shape rule is judged after the read, where the
target is `f`, of no parameters. -/
theorem callIn_after_reads_arity (x : BitVec 32) :
    ¬ EnvViolation LF EnvSpec.any log [] m₀ (.callIn 64 [.mk 32 x] [.read 128 64] 0 0) ∧
      ∀ s, ¬ Step LF EnvSpec.any log (.wait [] m₀) (some (.callIn 64 [.mk 32 x] [.read 128 64] 0 0)) s := by
  have hnv : ¬ EnvViolation LF EnvSpec.any log [] m₀ (.callIn 64 [.mk 32 x] [.read 128 64] 0 0) := by
    rintro (⟨-, hb⟩ | ⟨m', hops, hsh, -⟩)
    · cases hb with
      | readBad h => exact h 1 bufBlk 128 ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩
      | read _ h => cases h
    · cases hops with
      | read hr hn =>
        cases hn
        rcases hsh with hn | ⟨u, d, body, ht, -, hs⟩
        · exact hn ⟨_, _, _, (read_target hr).1⟩
        · obtain ⟨rfl, rfl⟩ := (read_target hr).2 _ _ _ ht
          cases hs
  refine ⟨hnv, fun s h => ?_⟩
  cases h with
  | callIn _ ht _ hops hv =>
    cases hops with | read hr hn => cases hn; obtain ⟨rfl, rfl⟩ := (read_target hr).2 _ _ _ ht; rcases hv with ⟨-, hl⟩ | ⟨hm⟩ <;> first | cases hl | exact nomatch hm
  | callInVol _ ht _ hops hv =>
    cases hops with | read hr hn => cases hn; obtain ⟨rfl, rfl⟩ := (read_target hr).2 _ _ _ ht; rcases hv with ⟨-, hl⟩ | ⟨hm⟩ <;> first | cases hl | exact nomatch hm
  | callInUB _ ht _ hops hv =>
    cases hops with | read hr hn => cases hn; obtain ⟨rfl, rfl⟩ := (read_target hr).2 _ _ _ ht; rcases hv with ⟨-, hl⟩ | ⟨hm⟩ <;> first | cases hl | exact nomatch hm
  | envBad h => exact hnv h
  | envPlaceUB he _ _ _ hno =>
    simp only [envRespOps, Option.some.injEq] at he; subst he; exact hno (Mem.envOps_eraseEnvMarks' ⟨_, .read read_shares .nil⟩)
  | asmBad h => cases h

/-- **Without the read, the call in is the environment's violation**: no
function may be called at 64 (`no_target_m₀`). -/
theorem callIn_no_read_envWrong :
    Step LF EnvSpec.any log (.wait [] m₀) (some (.callIn 64 [] [] 0 0)) .envWrong :=
  .envBad (.inr ⟨m₀, .nil, .inl no_target_m₀, .inr (.inl no_target_m₀)⟩)

/-! ### The uncovered variant -/

def ldTy : QualType := .mk (.float .longDouble) {} none
def pX : Param := ⟨{ name := "x", type := ldTy, align := 16, loc := default }, ldTy, false, none⟩
def gBody : FunctionBody := { params := #[pX], locals := #[], body := .ret none }
/-- `static void f(long double x) {}`: outside the ABI relation's domain
(`DefCovered`). -/
def gDecl : FunctionDecl := { fDecl with type := .mk voidTy [ldTy] false true, body := some gBody }
def LG : Linked := { LF with units := [{ unitF with functions := #[gDecl] }] }

/-- **A call in to the uncovered `f` whose own read makes it callable is
the environment's violation** (`callInUncovered`, judged after the
read); **without the read it is none**: there is no target. -/
theorem uncovered_after_reads :
    Step LG EnvSpec.any log (.wait [] m₀) (some (.callInUncovered 64 [.read 128 64])) .envWrong ∧
      ¬ EnvViolation LG EnvSpec.any log [] m₀ (.callInUncovered 64 []) := by
  refine ⟨.envBad (.inr ⟨m₂, .read read_shares .nil, 0, gDecl, gBody,
    ⟨0, _, "f", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by decide⟩), ?_⟩
  rintro (⟨ops₁, ops₂, m', he, hops, ⟨u, d, body, ht, -⟩, -⟩ | ⟨m', hops, u, d, body, ht, -⟩)
  · obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 he.symm
    cases hops; exact no_target_m₀ ⟨u, d, body, ht⟩
  · cases hops; exact no_target_m₀ ⟨u, d, body, ht⟩

theorem target_m₂G : CallInTarget LG m₂ 64 0 gDecl gBody := ⟨0, _, "f", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The same call in, its read followed by an operation the environment
may not make, is the environment's violation** (a zero-sized allocation,
`EnvBadOps.allocBad`): `callInUncovered`'s `EnvBadOps` arm judges the
target after the read, the prefix of the operations the environment may
make, where `f` is callable (Codex's pre-existing instance, Quake Q5 PR
C2, F2 round 3). -/
theorem uncovered_after_reads_alloc0 :
    Step LG EnvSpec.any log (.wait [] m₀) (some (.callInUncovered 64 [.read 128 64, .alloc 8192 0])) .envWrong :=
  .envBad (.inl ⟨[.read 128 64], [.alloc 8192 0], m₂, rfl, .read read_shares .nil, ⟨0, gDecl, gBody, target_m₂G, by decide⟩,
    .allocBad (.inl rfl)⟩)

/-! ### The uncovered variant with a returned call out's result buffer -/

/-- A synthetic stand-in for a returned call out's result buffer: `bufBlk`
(a shared, exposed `char[16]`) moved to 4096 and marked
(`Block.envNoWrite`, as `Step.extRet` marks one), not the untyped,
unexposed block `CallStep.externalMem` allocates; only the mark and the
sharing matter here. -/
def resBlk : Block := { bufBlk with addr := some 4096, contents := fun _ => .int 0, envNoWrite := true }
def memR (f : Block) : Mem := { mem f with blocks := fun b => if b = 2 then some resBlk else (mem f).blocks b, next := 3 }
/-- `m₀` with the marked buffer as block 2. -/
def m₀R : Mem := memR fBlk
/-- `m₂` with the marked buffer as block 2. -/
def m₂R : Mem := memR { fBlk with exposed := true, shared := true }

/-- `read_shares` with the marked buffer. -/
theorem read_sharesR : Mem.ReadOK m₀R 128 64 m₂R := by
  refine ⟨1, bufBlk, 128, m₀R.update 0 { fBlk with exposed := true },
    ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩, ?_, .inl rfl, ?_⟩
  · refine .fragLive ⟨fBlk, rfl, rfl⟩ (.blk rfl (Nat.zero_le _) (.mk (.known rfl rfl rfl) rfl)) .nil
  · refine .step (.mk (b := 0) ⟨⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩⟩ rfl rfl (.mk (.known rfl rfl rfl) rfl)) ?_
    have hm : (m₀R.update 0 { fBlk with exposed := true }).update 0
        { fBlk with exposed := true, shared := true } = m₂R := by
      simp only [m₂R, memR, mem, m₀R, Mem.update, Mem.mk.injEq, and_true]
      funext b; by_cases h0 : b = 0 <;> simp [h0]
    rw [hm]
    refine .done fun b blk _ hb => ?_
    by_cases h0 : b = 0
    · subst h0; simp [m₂R, memR, mem] at hb; subst hb; rfl
    · by_cases h1 : b = 1
      · subst h1; simp [m₂R, memR, mem] at hb; subst hb; rfl
      · by_cases h2 : b = 2
        · subst h2; simp only [m₂R, memR, ↓reduceIte, Option.some.injEq] at hb; subst hb; rfl
        · simp [m₂R, memR, mem, h0, h1, h2] at hb

/-- The write of the marked buffer after the read is one the environment
may not make (`EnvBadOps.writeBad`). -/
theorem write_res_bad {A : Nat → Prop} : m₂R.EnvBadOps A [.write 4096 1] := by
  refine .writeBad fun b blk base hsa hw => ?_
  obtain ⟨hb, -, hobj, -, hra, hle, hlt⟩ := hsa
  by_cases h0 : b = 0
  · subst h0; simp [m₂R, memR, mem] at hb; subst hb
    simp [fBlk, Block.isObject] at hobj
  · by_cases h1 : b = 1
    · subst h1; simp [m₂R, memR, mem] at hb; subst hb
      simp only [bufBlk, Option.some.injEq] at hra; subst hra; simp [bufBlk] at hlt
    · by_cases h2 : b = 2
      · subst h2; simp only [m₂R, memR, ↓reduceIte, Option.some.injEq] at hb; subst hb
        simp [Block.EnvWritable, resBlk] at hw
      · simp [m₂R, memR, mem, h0, h1, h2] at hb

/-- **A call in to the uncovered `f` whose own read makes it callable,
then a write of a returned call out's result buffer, is the
environment's violation** (Quake Q5 PR C2, F2 round 3): the write is
not permitted (`write_res_bad`), and `callInUncovered`'s `EnvBadOps` arm
judges the target after the read, where `f` is callable. Without the
mark, the operations complete and the `EnvOps` arm applies. -/
theorem uncovered_after_reads_marked :
    Step LG EnvSpec.any log (.wait [] m₀R) (some (.callInUncovered 64 [.read 128 64, .write 4096 1])) .envWrong :=
  .envBad (.inl ⟨[.read 128 64], [.write 4096 1], m₂R, rfl, .read read_sharesR .nil,
    ⟨0, gDecl, gBody, ⟨0, _, "f", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by decide⟩, write_res_bad⟩)

/-! ### The visibility premises of `callInVol_after_ops` and `callInUB_after_ops` are satisfiable -/

def vIntTy : QualType := .mk (.int .int) { volatile := true } none
def pV : Param := ⟨{ name := "x", type := vIntTy, align := 4, loc := default }, vIntTy, false, none⟩
def vBody : FunctionBody := { params := #[pV], locals := #[], body := .ret none }
/-- `static void f(volatile int x) {}`, at `f`'s block: as the frontend
elaborates it, `volatile` is on the parameter (`pV`), not in the function
type (C17 6.7.6.3p15). -/
def vDecl : FunctionDecl := { fDecl with type := .mk voidTy [.mk (.int .int) {} none] false true, body := some vBody }
def LV : Linked := { LF with units := [{ unitF with functions := #[vDecl] }] }

/-- **A target only after the operations, of a covered callee with a
volatile parameter and its argument read**: of the premises of
`callInVol_after_ops` and `callInUB_after_ops`, those on the target, the
operations, coverage, volatility and the argument read. Not `ContractOK`,
which depends on the contract, nor the binding premises. -/
theorem after_ops_premises : (¬ ∃ u d body, CallInTarget LV m₀ 64 u d body) ∧ m₀.EnvOps EnvSpec.any.imageArea [.read 128 64] m₂ ∧
    CallInTarget LV m₂ 64 0 vDecl vBody ∧
    DefCovered LV.target (LV.comps 0) (LV.enums 0) vDecl.type vBody = true ∧ hasVolParam vBody = true ∧
    ∃ m₃ vs dest, InArgs LV m₂ 0 vDecl vBody [.mk 32 1] m₃ vs dest :=
  ⟨no_target_m₀, .read read_shares .nil, ⟨0, _, "f", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by decide, rfl,
    _, _, _, .scalar rfl (.cons (.int (k := .int) (n := 4) (v := 1) (by decide) rfl rfl) .nil)⟩

/-! ### An attempt to free the callee -/

/-- **A call in whose operations attempt to free `f`'s block has only the step to
`envWrong`**: `EnvOps.free` needs a live block with owner `.envHeap` at
the address, and `f`'s block has owner `.unit`, so the free is
`EnvBadOps.freeBad` and this response is the environment's violation.
For the premises under which a target survives permitted operations, see
`callInTarget_envOps`. -/
theorem free_callee_envWrong (s : State) :
    Step LF EnvSpec.any log (.wait [] m₂) (some (.callIn 64 [] [.free 64] 0 0)) s ↔ s = .envWrong := by
  have hnf : ∀ b blk, m₂.blocks b = some blk → blk.owner ≠ .envHeap := by
    intro b blk hb
    by_cases h0 : b = 0
    · subst h0; simp only [m₂, mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [fBlk]
    · by_cases h1 : b = 1
      · subst h1; simp only [m₂, mem, h0, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [bufBlk]
      · simp [m₂, mem, h0, h1] at hb
  have hno : ∀ m', ¬ m₂.EnvOps (EnvSpec.any.area log) [.free 64] m' := by
    intro m' h; cases h with | free hb _ ho _ _ => exact hnf _ _ hb ho
  constructor
  · intro h
    cases h with
    | callIn _ _ _ hops => exact absurd hops (hno _)
    | callInVol _ _ _ hops => exact absurd hops (hno _)
    | callInUB _ _ _ hops => exact absurd hops (hno _)
    | envPlaceUB he _ _ hf =>
      simp only [envRespOps, Option.some.injEq] at he; subst he
      cases hf with | free hb _ ho _ _ => exact absurd ho (hnf _ _ hb)
    | envBad => rfl
    | asmBad => rfl
  · rintro rfl
    exact .envBad (.inl ⟨.inr ⟨0, fDecl, fBody, target_m₂, rfl, rfl⟩,
      .freeBad fun b blk hb _ ho _ => hnf b blk hb ho⟩)

end VerifiedCC.C.SemTestsCallInVis
