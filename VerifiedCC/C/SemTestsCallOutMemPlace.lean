/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsRetMemFixtures

/-!
# Tests: a call out whose result is returned in memory, on the fixture alone

`SemTestsCallOutMem`'s tests of `CallStep.placeMemRefused` (`call_mem_refused`,
`refused_needs_pre`) and of `Step.extRet`'s reset of `Act.outDest`
(`extRet_outDest`), in a module that imports only the semantics,
`SemTestsRetMemFixtures` and the tactics of `WritableTactics` (none of
them a test module with a proof of a step rule), so that the mutants named against them
(scripts/mutation_check.py) are not hidden by a proof in another test
module that they also break. `q5-placemem-refused`, which makes the
refusal `.wrong`, breaks `SemTestsVarargs.vaCallOut_no_ub`'s proof,
which `SemTestsCallOutMem` imports through `SemTestsRetMem`;
`q5-extret-reset` can break `Progress/Pres.lean`'s rewrite of the reset,
which it imports through `Proof.Lower.DesigMem`. `q5-placemem-noplace`
shares `call_mem_refused`, and `q5-placemem-pre` breaks
`call_mem_refused`'s proof too, so its test is beside it here, not in a
module that imports this one. `q5-envops-write-mark` (the environment's
write ignores `Block.envNoWrite`) breaks `Proof.CStep.envOps_widen`, so
its test `no_env_write_marked` is here too, and so is
`marked_write_no_fallback`, the test of `q5-envplace-erase` (the
placement fallback's "no execution completes" clause judged on the
marked memory), which breaks the proofs of the tests in
`SemTestsCallInVis`, `SemTestsDeep` and `SemTestsCallSpec` that use the
erased clause; its fixture (`pMem`) rebuilds `SemTestsCallSpec.mFrI`.
-/
namespace VerifiedCC.C.SemTestsCallOutMem

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C.SemTestsRetMem

variable (log : List Event)

/-! ### The resumed activation -/

/-- **A return from the environment into an expression resumes with
`Act.outDest` cleared** (`Step.extRet`); the temporary itself is still
among the full expression's temporaries (`ret_then_end`). -/
theorem extRet_outDest {E : EnvSpec} {f : String} {args : List AbiVal} {hist : List Event} {rt : QualType} {e : RExpr}
    {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem} {l : Option Event} {e' : RExpr} {c' : ExprCont}
    {k' : Cont} {a' : Act} {stk' : List Frame} {m' : Mem}
    (hs : Step LS E log (.wait (.pending f args hist rt e c k a :: stk) m) l (.expr e' c' k' a' stk' m')) :
    a'.outDest = none := by
  cases hs with
  | extRet => rfl

/-! ### A temporary that cannot be placed -/

/-- `wall`: live, neither exposed nor shared, at address 16, filling the
rest of the address space; `[1, 16)` is left for the function blocks
(the callee's among them). -/
def wallBlk : Block :=
  { size := Mem.addrBound - 16, align := 1, contents := fun _ => .undef, alive := true, addr := some 16,
    exposed := false, born := 0, died := none, shared := false, kind := .object true, owner := .unit,
    ty := .unknown }

/-- **No address fits a temporary beside `wall`**: a fresh block of at
least 16 bytes at any positive address whose end is at or below
`Mem.addrBound` overlaps it, and `Mem.ValidAddr` allows no other, so its
block cannot be placed (`Mem.Reveal`). -/
theorem temp_unplaceable {m : Mem} {w : BlockId} (hw : m.blocks w = some wallBlk) (hne : w ≠ m.next)
    {n : Nat} (hn : 16 ≤ n) (al : Nat) (t : DeclTy) :
    ¬ ∃ m₄ a₀, (m.alloc n al t (.object true) .unit false).1.Reveal (m.alloc n al t (.object true) .unit false).2 m₄ a₀ := by
  rintro ⟨m₄, a₀, hr⟩
  cases hr with
  | known hb' _ ha => simp [Mem.alloc, Mem.update] at hb'; subst hb'; simp at ha
  | fresh hb' _ _ hv =>
    simp only [Mem.alloc, Mem.update, ↓reduceIte, Option.some.injEq] at hb'
    subst hb'
    obtain ⟨-, hpos, hle, hdis, -⟩ := hv
    have hw' : (m.alloc n al t (.object true) .unit false).1.blocks w = some wallBlk := by
      simp [Mem.alloc, Mem.update, hne, hw]
    have hab : Mem.addrBound = 140737488355328 := rfl
    rcases hdis w wallBlk 16 hne hw' rfl trivial with h | h <;> simp [wallBlk, hab] at h hle <;> omega

/-- **A call out whose temporary cannot be placed is refused**
(`CallStep.placeMemRefused`): a call from unit 0 with a `struct t`
result, its arguments shared and resolved to a memory with `wall`. -/
theorem call_mem_refused {E : EnvSpec} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    {fn args fty gen ty kids e' p vs fps b s blk sym h t knr m₁ abis m₂} {m₃ : Mem} {w : BlockId}
    (ha : a.unit = 0) (hrt : fty.ret.ty = .composite 0)
    (hp : Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e')
    (hv : valsOf kids = some (.ptr p :: vs, fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0 s) (hb : m.blocks b = some blk) (hal : blk.alive) (hk : blk.kind = .function none sym)
    (hx : ExtCallOK LS E m a.unit sym fty (args.toList.map (·.ty.ty)) vs h t knr)
    (hva : ¬ VarAggs t.params.length (args.toList.map (·.ty.ty)))
    (hpre : (E.contract sym).pre (LS.profile a.unit).std (Event.eraseLog (m₃.histView log))
      (m₃.argViewsAt LS.target (LS.comps a.unit) (LS.enums a.unit) (args.toList.map (·.ty.ty)) vs) m₃.sharedView)
    (hta : ToAbiList LS.target (LS.comps a.unit) (LS.enums a.unit) m ((args.toList.map (·.ty.ty)).zip vs) m₁ abis)
    (hl : abis.length = vs.length) (hcl : m₁.ExposeClosure vs m₂) (hrs : m₂.RevealShared m₃)
    (hw : m₃.blocks w = some wallBlk) (hne : w ≠ m₃.next) :
    CallStep LS E log e c k a stk m none .refused :=
  .placeMemRefused (n := 24) (al := 8) hp hv hnc hn hb hal hk hx (by rw [hrt]; rfl) hva hpre hta hl hcl hrs
    (by rw [ha, hrt]; rfl) (by rw [ha, hrt]; rfl) (by rw [ha, hrt]; rfl) rfl
    (temp_unplaceable hw hne (by decide) _ _)

/-! ### The precondition is judged first -/

/-- **Where the precondition fails, no call is refused**: with a
contract whose precondition never holds, neither refusal
(`CallStep.placeRefused`, `CallStep.placeMemRefused`) applies, whether
or not the temporary can be placed. -/
theorem refused_needs_pre {L : Linked} {E : EnvSpec} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} (hE : ∀ f std h args sv, ¬ (E.contract f).pre std h args sv) :
    ¬ CallStep L E log e c k a stk m none .refused := by
  intro hs
  cases hs with
  | placeRefused _ _ _ _ _ _ _ _ _ _ hps => obtain ⟨_, _, _, _, _, _, -, -, -, -, hp⟩ := hps; exact hE _ _ _ _ _ hp
  | placeMemRefused _ _ _ _ _ _ _ _ _ _ hpre => exact hE _ _ _ _ _ hpre

/-! ### The mark of a returned call's buffer (Quake Q5 PR C2, F2) -/

/-- **The environment's write operation needs the byte unmarked**: where
every shared block at `a` is marked (`Block.envNoWrite`, as `Step.extRet`
marks a returned call out's result buffer), a write of `a` is no
operation of the environment (`Mem.EnvOps.write` needs
`Block.EnvWritable`). Here, not in `SemTestsCallOutMem`, so that the
mutant `q5-envops-write-mark` is not hidden by a proof it also breaks
(`Proof.CStep.envOps_widen`). -/
theorem no_env_write_marked {A : Nat → Prop} {m m' : Mem} {a : Nat} {v : BitVec 8}
    (hmark : ∀ b blk base, Mem.SharedAt m a b blk base → blk.envNoWrite = true) :
    ¬ m.EnvOps A [.write a v] m' := by
  intro h
  cases h with
  | write hs hw _ => simp [Block.EnvWritable, hmark _ _ _ hs] at hw

/-! ### A marked write after a read with a placement failure

The fixture of `SemTestsCallSpec.mFrI`, rebuilt here so that this module
imports no test module that `q5-envplace-erase` breaks: a read at
`2 ^ 47 - 8`, where two shared blocks overlap (a memory no placement
makes consistent), fails for want of a placement through one of them
(a fragment of a pointer to a block with no address left) and completes
through the other; with both marked (`Block.envNoWrite`, `mk`), a write
of the address after it has no outcome. -/

/-- A shared object at 1 filling the addresses below the fragment's. -/
def pBig : Block :=
  { size := Mem.addrBound - 9, align := 1, contents := fun _ => .undef, alive := true, addr := some 1,
    exposed := true, born := 0, died := none, shared := true, kind := .object true, owner := .unit, ty := .unknown }
/-- A shared eight-byte object at `2 ^ 47 - 8` whose first byte is a
fragment of a pointer to block 2. -/
def pFrag : Block :=
  { size := 8, align := 8, contents := fun i => if i = 0 then .frag (.blk 2 0 .whole) 0 else .int 0, alive := true,
    addr := some (Mem.addrBound - 8), exposed := true, born := 0, died := none, shared := true, kind := .object true,
    owner := .unit, ty := .unknown }
/-- A one-byte object, not revealed and not shared. -/
def pOne : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := none,
    exposed := false, born := 0, died := none, kind := .object true, owner := .unit, ty := .unknown }
/-- A shared `char` 0 at `2 ^ 47 - 8`, overlapping `pFrag`. -/
def pInt : Block :=
  { size := 1, align := 1, contents := fun _ => .int 0, alive := true, addr := some (Mem.addrBound - 8),
    exposed := true, born := 0, died := none, shared := true, kind := .object true, owner := .unit, ty := .unknown }
/-- The memory, with the two blocks at `2 ^ 47 - 8` marked when `mk`. -/
def pMem (mk : Bool) : Mem :=
  { blocks := fun b => if b = 0 then some pBig else if b = 1 then some { pFrag with envNoWrite := mk }
      else if b = 2 then some pOne else if b = 3 then some { pInt with envNoWrite := mk } else none,
    next := 4, clock := 1, retMasks := [], handoffViews := [], ambRep := id, vaSlots := fun _ _ => none,
    vaLive := fun _ _ => false }

theorem pMem_erase : (pMem true).eraseEnvMarks = pMem false := by
  simp only [Mem.eraseEnvMarks, pMem]
  congr 1
  funext b
  rcases b with _ | _ | _ | _ | b <;> rfl

/-- Block 2 has no address left. -/
theorem pMem_no_reveal (mk : Bool) : ¬ ∃ m' a, (pMem mk).Reveal 2 m' a := by
  rintro ⟨m', a, h⟩
  cases h with
  | known hb _ ha => simp [pMem] at hb; subst hb; cases ha
  | fresh hb _ _ hv =>
    simp [pMem] at hb; subst hb
    obtain ⟨-, h0, h1, hd, -⟩ := hv
    have e0 := hd 0 pBig 1 (by decide) rfl rfl trivial
    have e1 := hd 1 { pFrag with envNoWrite := mk } (Mem.addrBound - 8) (by decide) rfl rfl trivial
    simp [pBig, pFrag, pOne, Mem.addrBound] at h1 e0 e1
    omega

theorem pMem_no_expose (mk : Bool) : ¬ ∃ m₁, Mem.ExposeFrags (pMem mk) [.frag (.blk 2 0 .whole) 0] m₁ := by
  rintro ⟨m₁, he⟩
  cases he with
  | fragLive _ hp _ =>
    cases hp with
    | blk _ _ he => cases he with | mk hr _ => exact pMem_no_reveal mk ⟨_, _, hr⟩
  | fragDead hnl => exact hnl ⟨pOne, rfl, rfl⟩
  | other h => exact h _ _ rfl

/-- Every block the environment reaches is shared: only one isolated
fragment refers to block 2. -/
theorem pMem_reach_shared (mk : Bool) :
    ∀ b blk, Mem.Reachable (pMem mk) [] b → (pMem mk).blocks b = some blk → blk.shared = true := by
  intro b blk hr hb
  rcases b with _ | _ | _ | _ | b <;> simp [pMem] at hb <;> subst hb
  · rfl
  · rfl
  · exfalso
    obtain ⟨-, ⟨blk, hb, hex⟩ | ⟨v, hv, -⟩ | ⟨b', blk', i, hb', -, hsh, hi, p, hw, -⟩⟩ := hr
    · simp [pMem] at hb; subst hb; simp [pOne] at hex
    · simp at hv
    · rcases b' with _ | _ | _ | _ | b' <;> simp [pMem] at hb' <;> subst hb'
      · simp [Mem.getBytes, Mem.wholePtr, pBig, List.range_succ] at hw
      · simp [pFrag] at hi
        subst hi
        simp [Mem.getBytes, Mem.wholePtr, pFrag, List.range_succ] at hw
      · simp [pOne] at hsh
      · simp [pInt] at hi
  · rfl

/-- The read completes through block 3, leaving the memory as it is. -/
theorem pMem_readOK (mk : Bool) : (pMem mk).ReadOK (Mem.addrBound - 8) 0 (pMem mk) :=
  ⟨3, { pInt with envNoWrite := mk }, Mem.addrBound - 8, pMem mk, ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
    by simp [pInt, Mem.addrBound]⟩, .other (by simp [pInt]) .nil, .inl (by simp [pInt, Mem.intByte]),
    .done (pMem_reach_shared mk)⟩

/-- The read and then write of the fragment's address, an `envStep`. -/
def rwOps : List EnvOp := [.read (Mem.addrBound - 8) 0, .write (Mem.addrBound - 8) 1]

/-- The operations fail for want of a placement, through block 1. -/
theorem pMem_place_fails {A : Nat → Prop} (mk : Bool) : (pMem mk).EnvPlaceFail A rwOps := by
  refine .readExpose (b := 1) (blk := { pFrag with envNoWrite := mk }) (base := Mem.addrBound - 8)
    ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by simp [pFrag, Mem.addrBound]⟩
    (fun p i hm _ => by
      simp only [pFrag, List.mem_singleton] at hm
      cases hm; exact ⟨pOne, rfl, by decide⟩) ?_ fun ⟨m₁, he⟩ => ?_
  · have := (0 : BitVec 8).isLt
    refine ⟨fun b => if b = 0 then 1 else if b = 1 then Mem.addrBound - 8 else if b = 2 then 256
        else Mem.addrBound - 8, fun b blk hb => ?_, fun c hc => by simp [pMem] at hc, fun b blk hb hp => ?_, ?_⟩
    · rcases b with _ | _ | _ | _ | b <;> simp [pMem] at hb <;> subst hb <;>
        simp [pBig, pFrag, pOne, pInt, Block.Fits, Mem.addrBound]
    · rcases hp with ⟨_, hp⟩ | ⟨_, _, hp⟩ <;> simp [Mem.norm] at hp
      obtain ⟨rfl, -⟩ := hp; simp [pMem] at hb; subst hb; simp [pOne, Mem.addrBound]
    · simp [Mem.norm, Mem.locOf, bytesOfInt]
  · simp only [pFrag, Nat.sub_self, ite_true] at he
    exact pMem_no_expose mk ⟨_, he⟩

/-- With the marks, the operations have no outcome: the read completes
only through block 3 and leaves the memory as it is, and the write is
then of a marked block (block 1 or 3), which `EnvOps.write` refuses. -/
theorem pMem_no_outcome {A : Nat → Prop} : ¬ ∃ m₁, (pMem true).EnvOps A rwOps m₁ := by
  rintro ⟨m₁, h⟩
  cases h with
  | @read _ m₂ _ _ _ _ hr hw =>
    obtain ⟨b, blk, base, m₃, ⟨hb, -, -, hsh, hra, hle, hlt⟩, he, -, hc⟩ := hr
    have hm₂ : m₂ = pMem true := by
      rcases b with _ | _ | _ | _ | b <;> simp [pMem] at hb <;> subst hb
      · simp [pBig] at hra; subst hra; simp [pBig, Mem.addrBound] at hlt
      · simp [pFrag] at hra; subst hra
        simp only [pFrag, Nat.sub_self, ite_true] at he
        exact absurd ⟨_, he⟩ (pMem_no_expose true)
      · simp [pOne] at hsh
      · cases he with
        | other _ hn =>
          cases hn
          cases hc with
          | done => rfl
          | step hs _ =>
            exfalso
            cases hs with
            | @mk b' blk' _ hr' hb' hsh' _ => rw [pMem_reach_shared true b' blk' hr' hb'] at hsh'; cases hsh'
    subst hm₂
    cases hw with
    | @write _ _ _ _ _ b blk base hs hwr _ =>
      obtain ⟨hb, -, -, hsh, hra, hle, hlt⟩ := hs
      rcases b with _ | _ | _ | _ | b <;> simp [pMem] at hb <;> subst hb
      · simp [pBig] at hra; subst hra; simp [pBig, Mem.addrBound] at hlt
      · exact absurd hwr.2 (by simp)
      · simp [pOne] at hsh
      · exact absurd hwr.2 (by simp)

/-- **The premises `Step.envPlaceUB` would have if its "no execution
completes" clause were judged on the marked memory**: from a pending
external call in `pMem true`, the `envStep` of `rwOps` is allowed
(`EnvSpec.any`), is a response to the call, fails for want of a
placement (`pMem_place_fails`), and has no outcome in the marked memory
(`pMem_no_outcome`). With the clause judged there, these give the step
to `.wrong` that `marked_write_no_fallback` excludes. -/
theorem marked_write_fallback_premises {L : Linked} {log : List Event} {f args hist rt e c k a stk} :
    ContractOK L EnvSpec.any log (pMem true) (.pending f args hist rt e c k a :: stk) (.envStep rwOps) ∧
      EnvRespOK L (.pending f args hist rt e c k a :: stk) (pMem true) (.envStep rwOps) ∧
      (pMem true).EnvPlaceFail (EnvSpec.any.area log) rwOps ∧
      ¬ ∃ m₁, (pMem true).EnvOps (EnvSpec.any.area log) rwOps m₁ :=
  ⟨trivial, ⟨_, _, _, _, _, _, _, _, _, rfl⟩, pMem_place_fails true, pMem_no_outcome⟩

/-- **A write of a marked buffer does not make `Step.envPlaceUB` apply**
(Quake Q5 PR C2, F2; `Mem.eraseEnvMarks`): from a pending external call
in `pMem true`, the `envStep` of `rwOps` has the fallback's other
premises (`marked_write_fallback_premises`), but with the marks erased
its operations complete (the read through block 3, `pMem_readOK`, then
the write of block 3), so there is no step to `.wrong`: the write of
the marked block is the environment's violation (`envBad`). The mutant
`q5-envplace-erase` (the clause judged on the marked memory) makes this
false; it is here so that the proofs elsewhere that the mutant also
breaks do not hide it (module documentation).
`SemTestsCallSpec.envPlace_marked_write_not_fallback` is the case of
`EnvPlaceStep`. -/
theorem marked_write_no_fallback {L : Linked} {log : List Event} {f args hist rt e c k a stk} :
    ¬ Step L EnvSpec.any log (.wait (.pending f args hist rt e c k a :: stk) (pMem true)) (some (.envStep rwOps))
      .wrong := by
  intro h
  cases h with
  | envPlaceUB he _ _ _ hno =>
    simp only [envRespOps, Option.some.injEq] at he; subst he
    rw [pMem_erase] at hno
    exact hno ⟨_, .read (pMem_readOK false) (.write (b := 3) (blk := pInt) (base := Mem.addrBound - 8)
      ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by simp [pInt, Mem.addrBound]⟩ (by env_writable) .nil)⟩

/-- **The same response is the environment's violation** (`Step.envBad`):
the read completes through block 3 (`pMem_readOK`), after which the write
of the address is of a marked block (block 1 or 3), so the operations
are not permitted (`Mem.EnvBadOps.read`, then `Mem.EnvBadOps.writeBad`). -/
theorem marked_write_envWrong {L : Linked} {log : List Event} {f args hist rt e c k a stk} :
    Step L EnvSpec.any log (.wait (.pending f args hist rt e c k a :: stk) (pMem true)) (some (.envStep rwOps))
      .envWrong := by
  refine .envBad (.inl (.read (pMem_readOK true) (.writeBad fun b blk base hs hw => ?_)))
  obtain ⟨hb, -, -, hsh, hra, hle, hlt⟩ := hs
  rcases b with _ | _ | _ | _ | b <;> simp [pMem] at hb <;> subst hb
  · simp [pBig] at hra; subst hra; simp [pBig, Mem.addrBound] at hlt
  · exact absurd hw.2 (by simp)
  · simp [pOne] at hsh
  · exact absurd hw.2 (by simp)

end VerifiedCC.C.SemTestsCallOutMem
