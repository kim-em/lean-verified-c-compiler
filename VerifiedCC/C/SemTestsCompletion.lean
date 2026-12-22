/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsDeep
import VerifiedCC.C.SemTestsR4
import VerifiedCC.C.SemTestsRetMemRefused

/-!
# Tests: a contract's precondition where no resolution exists (#1132 (iii))

Definitions-only tests of the completions of a call's shared view
(`Mem.viewCompletion`): where a call to the environment's function fails
for want of a placement (`ExtPrepShape` holds, `ExtPrep` does not), it is
refused (`CallStep.placeRefused`) if its contract's precondition holds at
some completion (`ExtPreSome`) and undefined (`Step.callPreCompUB`) if
it fails at every one. `scripts/mutation-check.sh` checks that each
rejects its mutation (docs/design/MUTATIONS.md, *#1132 (iii)*):

* `call_completion_refused`: the precondition reads only a shared byte
  that is a fragment of an unplaceable block's pointer, and holds at a
  completion giving that byte 7: refused;
* `call_completion_ub`: the precondition asks that byte to be masked,
  which fails at every completion: undefined, and
  `call_completion_not_refused`: not refused (`ExtPreSome`'s premise of
  `CallStep.placeRefused`);
* `call_noshape_not_refused`: a call whose sharing fails at every choice
  of addresses is not refused, whatever its contract (`ExtPreSome`'s
  shape);
* `extPreOK_of_resolved`: where a resolution exists, `ExtPreOK` asks
  only that the precondition hold at every resolution (its completion
  clause applies only where none exists);
* `main_ret_comp_ub`: `main`'s return refused for want of a placement,
  `exit`'s precondition failing at every completion: undefined
  (`CStep.mainRetCompUB`); `main_noshape_refused`,
  `main_noshape_not_wrong`: one refused without a placement-free shape
  (`ExitShape`) stays refused.
-/

namespace VerifiedCC.C.SemTestsCompletion

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsR4 VerifiedCC.C.SemTestsDeep

variable (log : List Event)

/-! ### The fixture -/

/-- The environment's `f`, revealed and shared. -/
def fBlkE : Block := blk0 .untyped 1 1 (.function none "f") .env (some 16) true

/-- `SemTestsDeep.mFr` (a shared byte at `2 ^ 47 - 8` that is a fragment
of a pointer to block 2, a live object no address fits) with `f` as
block 3. -/
def mFrF : Mem :=
  { blocks := fun b => if b = 0 then some bigSh else if b = 1 then some fragSh else if b = 2 then some oneBlk
      else if b = 3 then some fBlkE else none, next := 4, clock := 1, retMasks := [], handoffViews := [],
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem mFrF_no_reveal : ¬ ∃ m' a, mFrF.Reveal 2 m' a := by
  rintro ⟨m', a, h⟩
  cases h with
  | known hb _ ha => simp [mFrF] at hb; subst hb; cases ha
  | fresh hb _ _ hv =>
    simp [mFrF] at hb; subst hb
    obtain ⟨-, h0, h1, hd, -⟩ := hv
    have e0 := hd 0 bigSh 1 (by decide) rfl rfl trivial
    have e1 := hd 1 fragSh (Mem.addrBound - 8) (by decide) rfl rfl trivial
    simp [bigSh, fragSh, ptrSh, oneBlk, Mem.addrBound] at h1 e0 e1
    omega

/-- The shared byte, at any choice of addresses. -/
theorem mFrF_shared_at (f : BlockId → Option Nat) :
    (mFrF.withAddrs f).SharedAt (Mem.addrBound - 8) 1 fragSh (Mem.addrBound - 8) :=
  ⟨by simp [mFrF, Mem.withAddrs, fragSh, ptrSh], rfl, rfl, rfl, rfl, Nat.le_refl _,
    by simp [fragSh, ptrSh, Mem.addrBound]⟩

/-- At any choice of addresses, what the environment can reach is
shared: block 2, the only unshared block, is not reachable (one byte of
a pointer is no whole pointer). -/
theorem mFrF_reach_shared (f : BlockId → Option Nat) {b : BlockId} {blk : Block}
    (hr : (mFrF.withAddrs f).Reachable [] b) (hb : (mFrF.withAddrs f).blocks b = some blk) :
    blk.shared = true := by
  obtain ⟨-, hx⟩ := hr
  rcases b with _ | _ | _ | _ | b <;> simp [mFrF, Mem.withAddrs] at hb <;> subst hb <;>
    simp [bigSh, fragSh, ptrSh, fBlkE, blk0] <;> try simp at hb
  rcases hx with ⟨blk', hb', hex⟩ | ⟨v, hv, -⟩ | ⟨b', blk', i, hb', -, hsh', hsz, p, hw, -⟩
  · simp [mFrF, Mem.withAddrs, oneBlk] at hb'; subst hb'; simp at hex
  · simp at hv
  · rcases b' with _ | _ | _ | _ | b' <;> simp [mFrF, Mem.withAddrs] at hb' <;> subst hb'
    · simp [Mem.getBytes, bigSh, Mem.wholePtr, List.range_succ] at hw
    · simp [fragSh, ptrSh] at hsz; subst hsz
      simp [Mem.getBytes, fragSh, Mem.wholePtr, List.range_succ] at hw
    · simp [oneBlk] at hsh'
    · simp [fBlkE, blk0] at hsz

theorem mFrF_closure_done (f : BlockId → Option Nat) : (mFrF.withAddrs f).ExposeClosure [] (mFrF.withAddrs f) :=
  .done fun _ _ hr hb => mFrF_reach_shared f hr hb

theorem mFrF_closure_eq (f : BlockId → Option Nat) {m₂ : Mem} (h : (mFrF.withAddrs f).ExposeClosure [] m₂) :
    m₂ = mFrF.withAddrs f := by
  cases h with
  | done => rfl
  | step hs _ =>
    cases hs with
    | mk hr hb hsh _ => rw [mFrF_reach_shared f hr hb] at hsh; cases hsh

/-- The only shared fragment is that byte's. -/
theorem mFrF_sharedFrag {p : Ptr} (h : mFrF.SharedFrag p) : p = .blk 2 0 := by
  obtain ⟨a, b, blk, base, i, ⟨hb, -, hob, hsh, -, -, -⟩, hc⟩ := h
  rcases b with _ | _ | _ | _ | b <;> simp [mFrF] at hb <;> subst hb
  · simp [bigSh] at hc
  · simp only [fragSh] at hc; split at hc <;> cases hc; rfl
  · simp [oneBlk] at hsh
  · simp [fBlkE, blk0, Block.isObject] at hob

/-- **No resolution exists**: the fragment's block has no address and
none fits it. -/
theorem mFrF_no_resolve : ¬ ∃ m', mFrF.RevealShared m' := by
  rintro ⟨m', h⟩
  cases h with
  | done hr =>
    have := hr (.blk 2 0) ⟨_, _, _, _, 0, by simpa using mFrF_shared_at (fun _ => none), by simp [fragSh]⟩ 2 0 oneBlk rfl rfl
    simp [oneBlk] at this
  | step hf hdd _ =>
    obtain rfl := mFrF_sharedFrag hf
    change Mem.RevealDead mFrF (.blk 2 0) _ at hdd
    cases hdd with
    | known hb hal => simp [mFrF] at hb; subst hb; simp [oneBlk] at hal
    | fresh hb hal => simp [mFrF] at hb; subst hb; simp [oneBlk] at hal
    | none hb => simp [mFrF] at hb
    | other hne => exact absurd rfl (hne _ _)
  | live hf hq hv _ =>
    obtain rfl := mFrF_sharedFrag hf
    cases hq
    exact mFrF_no_reveal ⟨_, _, hv⟩

/-- The byte is unresolved at the choice of no address. -/
theorem mFrF_unresolved : (mFrF.withAddrs fun _ => none).UnresolvedAt (Mem.addrBound - 8) :=
  ⟨1, fragSh, _, .blk 2 0, 0, mFrF_shared_at _, by simp [fragSh], by simp [Mem.intByte, Mem.fragAddr, Mem.norm, mFrF, oneBlk]⟩

/-- So the call's preparation fails. -/
theorem mFrF_no_prep (u₀ : Nat) : ¬ ExtPrep LO u₀ mFrF [] [] := fun ⟨m₁, abis, m₂, m₃, hto, _, hcl, hrs⟩ => by
  cases hto
  obtain rfl := mFrF_closure_eq (fun _ => none) (by simpa using hcl)
  exact mFrF_no_resolve ⟨m₃, by simpa using hrs⟩

/-- ... but its placement-free shape holds. -/
theorem mFrF_shape (u₀ : Nat) : ExtPrepShape LO u₀ mFrF [] [] :=
  ⟨fun _ => none, _, [], _, .nil, rfl, mFrF_closure_done _⟩

/-- The call `f()` is to the environment's `int f(void)`. -/
theorem mFrF_callOK (E : EnvSpec) (hE : (E.contract "f").type = none) (u : Nat) (hu : u = 0) :
    ExtCallOK LO E mFrF u "f" voidFty [] [] 0 voidFty false := by
  subst hu
  refine ⟨⟨by decide, rfl, by decide, ?_, ?_⟩, fun d hd => by simp [mFrF] at hd, Linked.compatBy_none (by decide),
    fun _ => .nil⟩
  · intro _ _ h; rw [hE] at h; cases h
  · intro d hd
    have : LO.funDecls ⟨none, "f"⟩ = [(0, { fd "f" .external .none none with type := voidFty })] := rfl
    rw [this] at hd; simp at hd; subst hd; exact Linked.compatBy_none (by decide)

/-! ### Refused: the precondition holds at a completion -/

/-- `f` requires the shared byte at `2 ^ 47 - 8` to be 7. -/
def byteSpec : EnvSpec :=
  { contract := fun g => if g = "f" then { pre := fun _ _ _ V => V.byte (Mem.addrBound - 8) 7 } else Contract.any }

/-- **A call whose precondition reads only an unresolved byte and holds
at some completion is refused** (#1132 (iii)): `f()` from `mFrF`, where
no resolution of the byte exists (`mFrF_no_prep`), and the completion
giving it 7 meets `f`'s precondition. -/
theorem call_completion_refused (c : ExprCont) (k : Cont) (a : Act) (ha : a.unit = 0) (stk : List Frame) :
    CallStep LO byteSpec log (.op callF intTy [.val (.ptr (.blk 3 0)) []]) c k a stk mFrF none .refused := by
  refine .placeRefused (sym := "f") (h := 0) (t := voidFty) (knr := false) .here rfl ?_ rfl rfl rfl rfl
    (mFrF_callOK _ rfl _ ha) rfl ?_ ?_ (mFrF_no_prep _)
  · exact noConflict_empty _ (by simp)
  · exact fun ⟨_, ht, _⟩ => by simp at ht
  · exact ⟨fun _ => none, _, [], _, fun _ => 7, .nil, rfl, mFrF_closure_done _, .inr ⟨mFrF_unresolved, rfl⟩⟩

/-! ### Undefined: the precondition fails at every completion -/

/-- `f` requires the shared byte at `2 ^ 47 - 8` to be masked: it holds
at `mFrF`'s shared view, but at no completion of it. -/
def maskSpec : EnvSpec :=
  { contract := fun g => if g = "f" then { pre := fun _ _ _ V => ∀ v, ¬ V.byte (Mem.addrBound - 8) v }
      else Contract.any }

/-- At every shape of the call, every completion has a byte at
`2 ^ 47 - 8`. -/
theorem mFrF_no_presome (u₀ : Nat) : ¬ ExtPreSome LO maskSpec log u₀ "f" mFrF [] [] := by
  rintro ⟨f, m₁, abis, m₂, c, hto, -, hcl, hpre⟩
  cases hto
  obtain rfl := mFrF_closure_eq f hcl
  simp only [maskSpec, ↓reduceIte] at hpre
  cases hb : (mFrF.withAddrs f).intByte (.frag (.blk 2 0) 0) with
  | some v => exact hpre v (.inl ⟨1, fragSh, _, mFrF_shared_at f, by simpa [fragSh] using hb⟩)
  | none => exact hpre (c _) (.inr ⟨⟨1, fragSh, _, .blk 2 0, 0, mFrF_shared_at f, by simp [fragSh], hb⟩, rfl⟩)

/-- **A call whose preparation fails for want of a placement and whose
precondition fails at every completion is undefined**
(`Step.callPreCompUB`, #1132 (iii)). -/
theorem call_completion_ub (c : ExprCont) (k : Cont) (a : Act) (ha : a.unit = 0) (stk : List Frame) :
    Step LO maskSpec log (.expr (.op callF intTy [.val (.ptr (.blk 3 0)) []]) c k a stk mFrF) none .wrong := by
  refine .callPreCompUB (sym := "f") (h := 0) (t := voidFty) (knr := false) .here rfl ?_ rfl rfl rfl rfl
    (mFrF_callOK _ rfl _ ha) rfl (by simp) ?_ (mFrF_shape _) (mFrF_no_prep _) (mFrF_no_presome log _) rfl
  · exact noConflict_empty _ (by simp)
  · exact fun ⟨_, ht, _⟩ => by simp at ht

/-- **... and not refused** (`ExtPreSome`'s premise of
`CallStep.placeRefused`). -/
theorem call_completion_not_refused (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) :
    ¬ CallStep LO maskSpec log (.op callF intTy [.val (.ptr (.blk 3 0)) []]) c k a stk mFrF none .refused := by
  intro h
  cases h with
  | placeRefused hp hv _ hn hb _ hk _ _ _ hsome _ =>
    cases hp with
    | here =>
      simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
      simp only [Mem.norm, VerifiedCC.Spike.Ptr.blk.injEq] at hn
      obtain ⟨rfl, -⟩ := hn
      simp [mFrF] at hb
      subst hb
      simp only [fBlkE, blk0, BlockKind.function.injEq, true_and] at hk
      subst hk
      exact mFrF_no_presome log _ hsome
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi => cases hi; cases hp'

/-! ### Not refused: the shape fails -/

/-- `f` (block 0) and infinitely many live exposed unshared blocks. -/
def mInfF : Mem :=
  { blocks := fun b => if b = 0 then some fBlkE else some { oneBlk with exposed := true }, next := 0, clock := 1,
    retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- **A call whose sharing fails at every choice of addresses is not
refused**, whatever its contract (`ExtPreSome`'s shape, #1132): `f()`
from `mInfF`, which the environment reaches infinitely many unshared
blocks of, has no placement-free shape (`SemTestsDeep.InfUnshared`), so
no placement would help. -/
theorem call_noshape_not_refused (E : EnvSpec) (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) :
    ¬ CallStep LO E log (.op callF intTy [.val (.ptr (.blk 0 0)) []]) c k a stk mInfF none .refused := by
  intro h
  cases h with
  | placeRefused hp hv _ _ _ _ _ _ _ _ hsome _ =>
    cases hp with
    | here =>
      simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
      obtain ⟨f, m₁, abis, m₂, c, hto, -, hcl, -⟩ := hsome
      cases hto
      exact InfUnshared.no_closure hcl ⟨1, fun (b : Nat) (hb : 1 ≤ b) => ⟨{ oneBlk with exposed := true, addr := f b },
        by simp [mInfF, Mem.withAddrs, show b ≠ 0 by omega, oneBlk], rfl, rfl, rfl⟩⟩
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi => cases hi; cases hp'

/-! ### Where a resolution exists -/

/-- **Where a resolution exists, `ExtPreOK` asks only that the
precondition hold at every resolution** (#1132 (iii)): its completion
clause applies only where no resolution exists, so a call outside the
domain (`FltCallOut`, `CallReady`) that C defines at every resolution is
not made undefined by its completions. -/
theorem extPreOK_of_resolved {L : Linked} {E : EnvSpec} {u₀ : Nat} {sym : String} {m : Mem} {ts : List CType}
    {vs : List Val}
    (hr : ∃ m₁ m₂ m₃, m.ExposeFrags (argFrags vs) m₁ ∧ m₁.ExposeClosure vs m₂ ∧ m₂.RevealShared m₃) :
    ExtPreOK L E log u₀ sym m ts vs ↔
      ∀ m₁ m₂ m₃, m.ExposeFrags (argFrags vs) m₁ → m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ →
        (E.contract sym).pre (L.profile u₀).std (Event.eraseLog (m₃.histView log))
          (m₃.argViewsAt L.target (L.comps u₀) ts vs) m₃.sharedView :=
  ⟨And.left, fun h => ⟨h, fun _ hno => absurd hr hno⟩⟩

/-! ### `main`'s return -/

/-- `exit` may not be called. -/
def noExit : EnvSpec :=
  { contract := fun f => if f = "exit" then { pre := fun _ _ _ _ => False } else Contract.any }

/-- **A return from `main` refused for want of a placement, where
`exit`'s precondition fails at every completion, is undefined**
(`CStep.mainRetCompUB`, #1132 (iii)): `SemTestsDeep.ret_out_share_refused`'s
return, closed. -/
theorem main_ret_comp_ub :
    CStep SemTests.L2 noExit (.run (.ret (.int 0) .stop SemTests.actA [] mSh) log) none (.run .wrong log) :=
  .mainRetCompUB (ret_out_share_refused _ _)
    (by
      obtain ⟨m₃, hcl⟩ := mSh_fill_closure
      exact ⟨fun _ => some 1, _, _, m₃, .val (.int rfl), by simpa [Cont.scopes, Mem.freeAll] using hcl⟩)
    fun ⟨_, _, _, _, _, _, _, h⟩ => by simp [noExit] at h

/-- `SemTestsRetMem`'s `s`, declared to return a `long double`, with its
result object: the missing value of such a function has no ABI value
(`ToAbiRet`). -/
def sFL : FunctionDecl := { SemTestsRetMem.sF with type := .mk (.mk (.float .longDouble) {} none) [] false true }

def aL : Act := Act.startIn 0 sFL SemTestsRetMem.sBody (some (.blk 1 0))

/-- So a missing-value return from it has no placement-free shape. -/
theorem aL_no_shape (k : Cont) (m : Mem) : ¬ ExitShape SemTestsRetMem.LS .void k aL m :=
  fun ⟨_, _, _, _, hto, _⟩ => by
    change ToAbiRet _ _ _ _ (.float .longDouble) _ _ _ at hto
    cases hto with
    | val h => cases h
    | missing _ hw => cases hw
    | missingFlt hf => cases hf

open SemTestsRetMemRefused in
/-- That return from `mH`, whose shared byte cannot be resolved, is
refused (`Step.retOutMemMissingRefused`), and only refused. -/
theorem retL_only_refused {E : EnvSpec} {log : List Event} {l : Option Event} {s' : State}
    (h : Step SemTestsRetMem.LS E log (.ret .void .stop aL [] mH) l s') : l = none ∧ s' = .refused := by
  cases h with
  | retOut _ hd | retOutRefused _ hd | retOutUB _ hd | retOutShareUB _ hd => cases hd
  | retNoreturnUB h => rcases h with h | ⟨h, -⟩ <;> exact absurd h (by decide)
  | retOutMemMissingRefused => exact ⟨rfl, rfl⟩
  | retOutMemMissing _ _ hc hrs =>
    obtain rfl := likeR_expose_eq likeR_mH rfl hc
    exact absurd ⟨_, hrs⟩ (huge_no_reveal likeR_mH)
  | retOutMemMissingShareUB _ _ hne =>
    exact absurd ⟨fun _ => none, _, by rw [Mem.withAddrs_none]; exact likeR_expose_done likeR_mH rfl _⟩ hne
  | retOutMem _ _ hv => cases hv
  | retOutMemShareUB _ _ hv => cases hv
  | retOutMemRefused _ _ hv => cases hv
  | retOutMemGone _ _ hv => exact absurd rfl hv

open SemTestsRetMemRefused in
/-- **A return from `main` refused without a placement-free shape stays
refused** (#1132): the missing-value return of `aL` from `mH` is
forwarded to `State.refused` (`CStep.step`: `ExitShape` fails), ... -/
theorem main_noshape_refused (E : EnvSpec) :
    CStep SemTestsRetMem.LS E (.run (.ret .void .stop aL [] mH) log) none (.run .refused log) := by
  have h := CStep.step (log := log) (l := none)
    (Step.retOutMemMissingRefused (f := fun _ => none) (fun _ _ _ _ _ h => by cases h) rfl
      (by rw [Mem.withAddrs_none]; exact likeR_expose_done likeR_mH rfl _)
      fun ⟨_, _, hc, hrs⟩ => by
        obtain rfl := likeR_expose_eq likeR_mH rfl hc
        exact huge_no_reveal likeR_mH ⟨_, hrs⟩ : Step SemTestsRetMem.LS E log (.ret .void .stop aL [] mH) none .refused)
    (by simp) (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
    (fun _ _ _ h => by cases h) (fun _ _ _ _ he _ hs => by cases he; exact absurd hs (aL_no_shape _ _))
  simpa using h

/-- **... and not undefined** (`CStep.mainRetCompUB` needs the shape). -/
theorem main_noshape_not_wrong (E : EnvSpec) :
    ¬ CStep SemTestsRetMem.LS E (.run (.ret .void .stop aL [] SemTestsRetMemRefused.mH) log) none (.run .wrong log) := by
  intro h
  generalize ht : CState.run .wrong log = t at h
  cases h with
  | step hs =>
    injection ht with h1
    subst h1
    exact nomatch (retL_only_refused hs).2
  | mainRetUB hs => exact nomatch (retL_only_refused hs).1
  | mainRetCompUB _ hsh => exact aL_no_shape _ _ hsh

end VerifiedCC.C.SemTestsCompletion
