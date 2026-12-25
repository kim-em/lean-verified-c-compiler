/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsDeep
import VerifiedCC.C.SemTestsR4
import VerifiedCC.C.SemTestsRetMemRefused
import VerifiedCCSpec.C.Libc.Stdio
import VerifiedCC.C.SemTestsFloat
import VerifiedCC.C.SemTestsStructAbi

/-!
# Tests: a contract's precondition where no resolution exists (#1132 (iii))

Definitions-only tests of the completions of a call's shared view
(`Mem.viewCompletion`): where a call to the environment's function fails
for want of a placement (`ExtPrepShape` holds, `ExtPrep` does not), it is
refused (`CallStep.placeRefused`) if its contract's precondition holds at
some completion (`ExtPreSome`) and undefined (`Step.callPreCompUB`) if
it fails at every one. `scripts/mutation-check.sh` checks that
`call_completion_not_refused`, `call_noshape_not_refused`,
`main_noshape_not_wrong` and `buf_no_presome` each reject their mutation
(docs/design/MUTATIONS.md, *#36's snapshot part*, the `c2c-` rows; the
two mutants that invert `CallStep.placeRefused` and `Step.callPreCompUB`
are #1290's):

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
  (`CStep.mainRetCompUB`); `main_ret_byte_refused`,
  `main_ret_byte_not_wrong`: `exit`'s precondition reading the byte the
  placement gives, which a shape makes what it asks: refused and not
  undefined; `main_noshape_refused`, `main_noshape_not_wrong`: a direct
  test of the closing relation at a return state, of a `long double`
  function, refused without a placement-free shape (`ExitShape`): it
  stays refused;
* `buf_no_presome`: the shapes' addresses could be a placement
  (`Mem.ShapeAddrs`), so a block a shape places overlaps no other, and
  an unterminated buffer has no string at any completion;
  `buf_call_ub`, `buf_call_not_refused`: the call on it is undefined,
  not refused;
* `mixed_amb_unresolved`: where one shared fragment's placement fails,
  no resolution exists and an ambiguous pointer's fragment is
  unresolved too (`Mem.UnresolvedAt`), a byte the completions fill;
* `undef_str_refused`, `undef_str_not_wrong`: an indeterminate shared
  byte is filled too, so a call asking a string there is refused, not
  undefined; `undef_str_preOK`, `undef_str_ld_not_wrong`: for a call
  `FltCallOut` exempts, `ExtPreOK` holds and the call is not undefined;
* `main_ret_comp_not_refused`: `main`'s return undefined at every
  completion is not also refused.
-/

namespace VerifiedCC.C.SemTestsCompletion

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsR4 VerifiedCC.C.SemTestsDeep

variable (log : List Event)

/-! ### The fixture -/

/-- The environment's `f`, revealed at `2 ^ 47 - 9` and shared. -/
def fBlkE : Block := blk0 .untyped 1 1 (.function none "f") .env (some (Mem.addrBound - 9)) true

/-- `SemTestsDeep.bigSh`, one byte shorter (from 1 to `2 ^ 47 - 9`), so
that `f` fits after it. -/
def bigShF : Block := { bigSh with size := Mem.addrBound - 10 }

/-- `SemTestsDeep.mFr` (a shared byte at `2 ^ 47 - 8` that is a fragment
of a pointer to block 2, a live object no address fits) with `f` as
block 3, between the filler and the byte. -/
def mFrF : Mem :=
  { blocks := fun b => if b = 0 then some bigShF else if b = 1 then some fragSh else if b = 2 then some oneBlk
      else if b = 3 then some fBlkE else none, next := 4, clock := 1, retMasks := [], handoffViews := [],
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem mFrF_no_reveal : ¬ ∃ m' a, mFrF.Reveal 2 m' a := by
  rintro ⟨m', a, h⟩
  cases h with
  | known hb _ ha => simp [mFrF] at hb; subst hb; cases ha
  | fresh hb _ _ hv =>
    simp [mFrF] at hb; subst hb
    obtain ⟨-, h0, h1, hd, -⟩ := hv
    have e0 := hd 0 bigShF 1 (by decide) rfl rfl trivial
    have e1 := hd 1 fragSh (Mem.addrBound - 8) (by decide) rfl rfl trivial
    have e3 := hd 3 fBlkE (Mem.addrBound - 9) (by decide) rfl rfl trivial
    simp [bigShF, bigSh, fragSh, ptrSh, oneBlk, fBlkE, blk0, Mem.addrBound] at h1 e0 e1 e3
    omega

/-- A placement of `mFrF` but for the bound: block 2 past it. -/
def plF (b : BlockId) : Nat :=
  if b = 0 then 1 else if b = 1 then Mem.addrBound - 8 else if b = 2 then Mem.addrBound else Mem.addrBound - 9

/-- **`mFrF` is consistent** (`Mem.Consistent`): its blocks are disjoint,
`f` included, and so is block 2 past the bound. -/
theorem mFrF_consistent : mFrF.Consistent plF := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by simp [mFrF] at hc⟩
  · rcases b with _ | _ | _ | _ | b <;> simp [mFrF] at hb <;> subst hb <;>
      simp [plF, bigShF, bigSh, fragSh, ptrSh, oneBlk, fBlkE, blk0, Block.Fits, Mem.addrBound]
  · rcases b with _ | _ | _ | _ | b <;> simp [mFrF] at hb <;> subst hb <;>
      rcases b' with _ | _ | _ | _ | b' <;> simp [mFrF] at hb' <;> subst hb' <;>
      simp_all [plF, bigShF, bigSh, fragSh, ptrSh, oneBlk, fBlkE, blk0, Mem.addrBound]

/-- So choosing no address could be a placement (`Mem.ShapeAddrs`). -/
theorem mFrF_shapeAddrs : mFrF.ShapeAddrs fun _ => none := Mem.shapeAddrs_none ⟨_, mFrF_consistent⟩

/-- The shared byte, at any choice of addresses. -/
theorem mFrF_shared_at (f : BlockId → Option Nat) :
    (mFrF.withAddrs f).SharedAt (Mem.addrBound - 8) 1 fragSh (Mem.addrBound - 8) :=
  ⟨by simp [mFrF, Mem.withAddrs, fragSh, ptrSh], rfl, rfl, rfl, rfl, Nat.le_refl _,
    by simp [fragSh, ptrSh, Mem.addrBound]⟩

/-- At any choice of addresses, what the environment can reach from roots
that reach no block themselves is shared: block 2, the only unshared
block, is not reachable (one byte of a pointer is no whole pointer). -/
theorem mFrF_reach_shared_of (f : BlockId → Option Nat) {roots : List Val}
    (h0 : ∀ v ∈ roots, ∀ b, ¬ (mFrF.withAddrs f).ValReach v b) {b : BlockId} {blk : Block}
    (hr : (mFrF.withAddrs f).Reachable roots b) (hb : (mFrF.withAddrs f).blocks b = some blk) :
    blk.shared = true := by
  obtain ⟨-, hx⟩ := hr
  rcases b with _ | _ | _ | _ | b <;> simp [mFrF, Mem.withAddrs] at hb <;> subst hb <;>
    simp [bigShF, bigSh, fragSh, ptrSh, fBlkE, blk0] <;> try simp at hb
  rcases hx with ⟨blk', hb', hex⟩ | ⟨v, hv, hvr⟩ | ⟨b', blk', i, hb', -, hsh', hsz, p, hw, -⟩
  · simp [mFrF, Mem.withAddrs, oneBlk] at hb'; subst hb'; simp at hex
  · exact (h0 v hv _ hvr).elim
  · rcases b' with _ | _ | _ | _ | b' <;> simp [mFrF, Mem.withAddrs] at hb' <;> subst hb'
    · simp [Mem.getBytes, bigShF, bigSh, Mem.wholePtr, List.range_succ] at hw
    · simp [fragSh, ptrSh] at hsz; subst hsz
      simp [Mem.getBytes, fragSh, Mem.wholePtr, List.range_succ] at hw
    · simp [oneBlk] at hsh'
    · simp [fBlkE, blk0] at hsz

theorem mFrF_reach_shared (f : BlockId → Option Nat) {b : BlockId} {blk : Block}
    (hr : (mFrF.withAddrs f).Reachable [] b) (hb : (mFrF.withAddrs f).blocks b = some blk) :
    blk.shared = true :=
  mFrF_reach_shared_of f (fun _ h => by simp at h) hr hb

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
theorem mFrF_sharedFrag {p : Ptr} (h : mFrF.SharedFrag p) : p = .blk 2 0 .whole := by
  obtain ⟨a, b, blk, base, i, ⟨hb, -, hob, hsh, -, -, -⟩, hc⟩ := h
  rcases b with _ | _ | _ | _ | b <;> simp [mFrF] at hb <;> subst hb
  · simp [bigShF, bigSh] at hc
  · simp only [fragSh] at hc; split at hc <;> cases hc; rfl
  · simp [oneBlk] at hsh
  · simp [fBlkE, blk0, Block.isObject] at hob

/-- **No resolution exists**: the fragment's block has no address and
none fits it. -/
theorem mFrF_no_resolve : ¬ ∃ m', mFrF.RevealShared m' := by
  rintro ⟨m', h⟩
  cases h with
  | done hr =>
    have := hr (.blk 2 0 .whole) ⟨_, _, _, _, 0, by simpa using mFrF_shared_at (fun _ => none), by simp [fragSh]⟩ 2 0 .whole oneBlk rfl rfl
    simp [oneBlk] at this
  | step hf hdd _ =>
    obtain rfl := mFrF_sharedFrag hf
    change Mem.RevealDead mFrF (.blk 2 0 .whole) _ at hdd
    cases hdd with
    | known hb hal => simp [mFrF] at hb; subst hb; simp [oneBlk] at hal
    | fresh hb hal => simp [mFrF] at hb; subst hb; simp [oneBlk] at hal
    | none hb => simp [mFrF] at hb
    | other hne => exact absurd rfl (hne _ _ _)
  | live hf hq hv _ =>
    obtain rfl := mFrF_sharedFrag hf
    cases hq
    exact mFrF_no_reveal ⟨_, _, hv⟩

/-- The byte is unresolved at the choice of no address. -/
theorem mFrF_unresolved : (mFrF.withAddrs fun _ => none).UnresolvedAt (Mem.addrBound - 8) :=
  ⟨1, fragSh, _, mFrF_shared_at _, by simp [fragSh, Mem.intByte, Mem.fragAddr, Mem.norm, mFrF, oneBlk]⟩

/-- So the call's preparation fails. -/
theorem mFrF_no_prep (u₀ : Nat) : ¬ ExtPrep LO u₀ mFrF [] [] := fun ⟨m₁, abis, m₂, m₃, hto, _, hcl, hrs⟩ => by
  cases hto
  obtain rfl := mFrF_closure_eq (fun _ => none) (by simpa using hcl)
  exact mFrF_no_resolve ⟨m₃, by simpa using hrs⟩

/-- ... but its placement-free shape holds. -/
theorem mFrF_shape (u₀ : Nat) : ExtPrepShape LO u₀ mFrF [] [] :=
  ⟨fun _ => none, _, [], _, mFrF_shapeAddrs, .nil, rfl, mFrF_closure_done _⟩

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
    CallStep LO byteSpec log (.op callF intTy [.val (.ptr (.blk 3 0 .whole)) []]) c k a stk mFrF none .refused := by
  refine .placeRefused (sym := "f") (h := 0) (t := voidFty) (knr := false) .here rfl ?_ rfl rfl rfl rfl
    (mFrF_callOK _ rfl _ ha) rfl ?_ ?_ (mFrF_no_prep _)
  · exact noConflict_empty _ (by simp)
  · exact fun ⟨_, ht, _⟩ => by simp at ht
  · exact ⟨fun _ => none, _, [], _, fun _ => 7, fun _ _ => some 0, mFrF_shapeAddrs, .nil, rfl, mFrF_closure_done _,
      .inr ⟨mFrF_unresolved, rfl⟩⟩

/-! ### Undefined: the precondition fails at every completion -/

/-- `f` requires the shared byte at `2 ^ 47 - 8` to be masked: it holds
at `mFrF`'s shared view, but at no completion of it. -/
def maskSpec : EnvSpec :=
  { contract := fun g => if g = "f" then { pre := fun _ _ _ V => ∀ v, ¬ V.byte (Mem.addrBound - 8) v }
      else Contract.any }

/-- At every shape of the call, every completion has a byte at
`2 ^ 47 - 8`. -/
theorem mFrF_no_presome (u₀ : Nat) : ¬ ExtPreSome LO maskSpec log u₀ "f" mFrF [] [] := by
  rintro ⟨f, m₁, abis, m₂, c, _, -, hto, -, hcl, hpre⟩
  cases hto
  obtain rfl := mFrF_closure_eq f hcl
  simp only [maskSpec, ↓reduceIte] at hpre
  cases hb : (mFrF.withAddrs f).intByte (.frag (.blk 2 0 .whole) 0) with
  | some v => exact hpre v (.inl ⟨1, fragSh, _, mFrF_shared_at f, by simpa [fragSh] using hb⟩)
  | none => exact hpre (c _) (.inr ⟨⟨1, fragSh, _, mFrF_shared_at f, by simpa [fragSh] using hb⟩, rfl⟩)

/-- **A call whose preparation fails for want of a placement and whose
precondition fails at every completion is undefined**
(`Step.callPreCompUB`, #1132 (iii)). -/
theorem call_completion_ub (c : ExprCont) (k : Cont) (a : Act) (ha : a.unit = 0) (stk : List Frame) :
    Step LO maskSpec log (.expr (.op callF intTy [.val (.ptr (.blk 3 0 .whole)) []]) c k a stk mFrF) none .wrong := by
  refine .callPreCompUB (sym := "f") (h := 0) (t := voidFty) (knr := false) .here rfl ?_ rfl rfl rfl rfl
    (mFrF_callOK _ rfl _ ha) rfl (by simp) ?_ (mFrF_shape _) (mFrF_no_prep _) (mFrF_no_presome log _) rfl
  · exact noConflict_empty _ (by simp)
  · exact fun ⟨_, ht, _⟩ => by simp at ht

/-- **... and not refused** (`ExtPreSome`'s premise of
`CallStep.placeRefused`). -/
theorem call_completion_not_refused (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) :
    ¬ CallStep LO maskSpec log (.op callF intTy [.val (.ptr (.blk 3 0 .whole)) []]) c k a stk mFrF none .refused := by
  intro h
  cases h with
  | placeMemRefused hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
    cases hp with
    | here => cases hr
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi => cases hi; cases hp'
  | placeRefused hp hv _ hn hb _ hk _ _ _ hsome _ =>
    cases hp with
    | here =>
      simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
      simp only [Mem.norm, VerifiedCC.C.Ptr.blk.injEq] at hn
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
    ¬ CallStep LO E log (.op callF intTy [.val (.ptr (.blk 0 0 .whole)) []]) c k a stk mInfF none .refused := by
  intro h
  cases h with
  | placeMemRefused hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
    cases hp with
    | here => cases hr
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi => cases hi; cases hp'
  | placeRefused hp hv _ _ _ _ _ _ _ _ hsome _ =>
    cases hp with
    | here =>
      simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
      obtain ⟨f, m₁, abis, m₂, c, -, -, hto, -, hcl, -⟩ := hsome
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
          (m₃.argViewsAt L.target (L.comps u₀) (L.enums u₀) ts vs) m₃.sharedView :=
  ⟨And.left, fun h => ⟨h, fun _ hno => absurd hr hno⟩⟩

/-! ### `main`'s return -/

/-- `exit` may not be called. -/
def noExit : EnvSpec :=
  { contract := fun f => if f = "exit" then { pre := fun _ _ _ _ => False } else Contract.any }

/-- `mSh`'s block 2 at `x`, the other blocks as they are. -/
def fAt (x : Nat) : BlockId → Option Nat := fun b => if b = 2 then some x else none

/-- A placement of `mSh` but for the bound, block 2 at `x`. -/
def plAt (x : Nat) (b : BlockId) : Nat := if b = 0 then 1 else if b = 1 then Mem.addrBound - 8 else x

/-- **Block 2 at any address past the bound could be a placement of
`mSh`** but for the bound (`Mem.ShapeAddrs`). -/
theorem mSh_shapeAt (x : Nat) (hx : Mem.addrBound ≤ x) : mSh.ShapeAddrs (fAt x) := by
  refine ⟨plAt x, ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by simp [mSh] at hc⟩,
    fun b a h => ?_⟩
  · rcases b with _ | _ | _ | b <;> simp [mSh] at hb <;> subst hb <;>
      simp [plAt, bigSh, ptrSh, oneBlk, Block.Fits, Mem.addrBound] at hx ⊢ <;> omega
  · rcases b with _ | _ | _ | b <;> simp [mSh] at hb <;> subst hb <;>
      rcases b' with _ | _ | _ | b' <;> simp [mSh] at hb' <;> subst hb' <;>
      simp_all [plAt, bigSh, ptrSh, oneBlk, Mem.addrBound] <;> omega
  · by_cases hb : b = 2 <;> simp [fAt, hb] at h
    subst hb; simp [plAt, h]

theorem mSh_reachAt (x : Nat) : (mSh.withAddrs (fAt x)).Reachable [.int 0] 2 :=
  ⟨⟨{ oneBlk with addr := some x }, rfl, rfl⟩,
    .inr (.inr ⟨1, ptrSh, 0, rfl, rfl, rfl, by decide, ⟨.blk 2 0 .whole, by decide, .inl ⟨0, _, rfl⟩⟩⟩)⟩

/-- With block 2 at `x`, the return's sharing shares it. -/
theorem mSh_fillAt_closure (x : Nat) :
    (mSh.withAddrs (fAt x)).ExposeClosure [.int 0]
      ((mSh.withAddrs (fAt x)).update 2 { oneBlk with addr := some x, exposed := true, shared := true }) :=
  .step (.mk (b := 2) (mSh_reachAt x) rfl rfl (.mk (.known rfl rfl rfl) rfl)) (.done fun b blk _ hb => by
    rcases b with _ | _ | _ | b <;> simp [mSh, Mem.withAddrs, Mem.update, bigSh, ptrSh, oneBlk, fAt] at hb <;>
      subst hb <;> rfl)

/-- **A return from `main` refused for want of a placement, where
`exit`'s precondition fails at every completion, is undefined**
(`CStep.mainRetCompUB`, #1132 (iii)): `SemTestsDeep.ret_out_share_refused`'s
return, closed, its shape placing block 2 past the bound. -/
theorem main_ret_comp_ub :
    CStep SemTests.L2 noExit (.run (.ret (.int 0) .stop SemTests.actA [] mSh) log) none (.run .wrong log) :=
  .mainRetCompUB (ret_out_share_refused _ _)
    ⟨fAt Mem.addrBound, _, _, _, mSh_shapeAt _ (Nat.le_refl _), .val (.int rfl),
      by simpa [Cont.scopes, Mem.freeAll] using mSh_fillAt_closure _⟩
    fun ⟨_, _, _, _, _, _, _, _, h⟩ => by simp [noExit] at h

/-- `exit` requires the shared byte at `2 ^ 47 - 8` to be 7: the first
byte of the pointer to block 2 that `mSh`'s `ptrSh` holds. -/
def byteExit : EnvSpec :=
  { contract := fun f => if f = "exit" then { pre := fun _ _ _ V => V.byte (Mem.addrBound - 8) 7 } else Contract.any }

/-- At the shape placing block 2 at `2 ^ 47 + 7`, that byte is 7. -/
theorem mSh_exitPreSome : ExitPreSome SemTests.L2 byteExit log (.int 0) .stop SemTests.actA mSh := by
  refine ⟨fAt (Mem.addrBound + 7), _, _, _, fun _ => 0, mSh_shapeAt _ (by simp [Mem.addrBound]), .val (.int rfl),
    by simpa [Cont.scopes, Mem.freeAll] using mSh_fillAt_closure _, ?_⟩
  simp only [byteExit, ↓reduceIte]
  refine .inl ⟨1, ptrSh, Mem.addrBound - 8,
    ⟨by simp [Mem.update, Mem.withAddrs, mSh, ptrSh], rfl, rfl, rfl, rfl, Nat.le_refl _, by simp [ptrSh, Mem.addrBound]⟩, ?_⟩
  simp [Mem.intByte, Mem.fragAddr, Mem.norm, Mem.update, ptrSh, oneBlk]
  decide

/-- **A return from `main` refused for want of a placement, where
`exit`'s precondition holds at some completion, stays refused**
(`CStep.step`, #1132 (iii)): `exit` reads the byte the placement of
block 2 gives, which a shape past the bound makes 7. -/
theorem main_ret_byte_refused :
    CStep SemTests.L2 byteExit (.run (.ret (.int 0) .stop SemTests.actA [] mSh) log) none (.run .refused log) := by
  have h := CStep.step (log := log) (l := none) (ret_out_share_refused byteExit log) (by simp)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
    (fun _ _ _ h => by cases h) (fun _ _ _ _ he _ _ => by cases he; exact mSh_exitPreSome log)
  simpa using h

/-- **... and is not undefined** (`CStep.mainRetCompUB` needs the
precondition to fail at every completion, `ExitPreSome`). -/
theorem main_ret_byte_not_wrong :
    ¬ CStep SemTests.L2 byteExit (.run (.ret (.int 0) .stop SemTests.actA [] mSh) log) none (.run .wrong log) := by
  intro h
  generalize ht : CState.run .wrong log = t at h
  cases h with
  | step hs =>
    injection ht with h1
    subst h1
    exact nomatch (ret_out_share_only_refused hs).2
  | mainRetUB hs => exact nomatch (ret_out_share_only_refused hs).1
  | mainRetCompUB _ _ hno => exact hno (mSh_exitPreSome log)

/-- `SemTestsRetMem`'s `s`, declared to return a `long double`, with its
result object: the missing value of such a function has no ABI value
(`ToAbiRet`). -/
def sFL : FunctionDecl := { SemTestsRetMem.sF with type := .mk (.mk (.float .longDouble) {} none) [] false true }

def aL : Act := Act.startIn 0 sFL SemTestsRetMem.sBody (some (.blk 1 0 .whole))

/-- So a missing-value return from it has no placement-free shape. -/
theorem aL_no_shape (k : Cont) (m : Mem) : ¬ ExitShape SemTestsRetMem.LS .void k aL m :=
  fun ⟨_, _, _, _, _, hto, _⟩ => by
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
/-- **A return refused without a placement-free shape stays refused**
(#1132), a direct test of the closing relation at a return state (not
one `MainDef` boots, which returns an `int`): the missing-value return
of `aL`, a `long double` function, from `mH` is forwarded to
`State.refused` (`CStep.step`: `ExitShape` fails), ... -/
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

/-! ### No completion at overlapping addresses (#1294, Codex round 1)

`f(buf)` for a one-byte `buf` holding `'X'`, no string, that no address
within the bound fits, where `f` requires a string at its argument as
`puts` does (`Libc.StrAt`). A shape that put `buf` over the shared
zero-filled object would find a terminator there, and the call would be
refused. The shapes' addresses could be a placement but for the bound
(`Mem.ShapeAddrs`), so `buf` lies past the bound, alone, and no
completion holds a string at it (`buf_no_presome`): the call, to the
declared `int f(int *)` (`LB`), is undefined (`Step.callPreCompUB`,
`buf_call_ub`), not refused (`buf_call_not_refused`). -/

/-- A shared zero-filled object at `[1, 2 ^ 47 - 1)`. -/
def fillZ : Block := blk0 .untyped (Mem.addrBound - 2) 1 (.object true) .unit (some 1) true
/-- The environment's `f`, at `2 ^ 47 - 1`. -/
def fBuf : Block := blk0 .untyped 1 1 (.function none "f") .env (some (Mem.addrBound - 1)) true
/-- `buf`: one byte `'X'`, live, private, with no address. -/
def bufX : Block := blk0 .untyped 1 1 (.object true) .unit none false (.int 88)

def mBuf : Mem :=
  { blocks := fun b => if b = 0 then some fillZ else if b = 1 then some fBuf else if b = 2 then some bufX else none,
    next := 3, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id,
    vaLive := fun _ _ => false }

/-- `f` requires a string at its one argument (`Libc.StrAt`). -/
def strSpec : EnvSpec :=
  { contract := fun g => if g = "f" then { pre := fun _ _ args V => ∃ p s, args = [.ptr p] ∧ Libc.StrAt V p s }
      else Contract.any }

def bufArgs : List Val := [.ptr (.blk 2 0 .whole)]
def bufTys : List CType := [.pointer intTy]

/-- `int *`. -/
def ptrQ : QualType := .mk (.pointer intTy) {} none

/-- `int f(int *)`. -/
def bufFty : FunType := .mk intTy [ptrQ] false true

/-- `int f(int *);` -/
def unitB : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[{ fd "f" .external .none none with type := bufFty }]

def LB : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitB] }

/-- `f(buf)`. -/
def callB : ExprNode := .call (ex (.var (.global "f"))) #[.mk (.var (.global "buf")) ptrQ .rvalue default] bufFty false

/-- A block's address, contents, size, liveness and kind. -/
def fields (x : Block) := (x.addr, x.contents, x.size, x.alive, x.kind)

/-- The blocks of `m` are those of `W` but for their exposure and
sharing. -/
def SameAs (W m : Mem) : Prop := ∀ b, (m.blocks b).map fields = (W.blocks b).map fields

theorem SameAs.update {W m : Mem} (h : SameAs W m) {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk)
    (hf : fields blk' = fields blk) : SameAs W (m.update b blk') := by
  intro b'
  by_cases hb' : b' = b
  · subst hb'; rw [← h b', hb]; simp [Mem.update, hf]
  · simp only [Mem.update, hb', ↓reduceIte]; exact h b'

theorem SameAs.get {W m : Mem} (h : SameAs W m) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    ∃ blkW, W.blocks b = some blkW ∧ fields blk = fields blkW := by
  have := h b
  rw [hb] at this
  cases hW : W.blocks b with
  | none => rw [hW] at this; cases this
  | some blkW => rw [hW] at this; exact ⟨blkW, rfl, Option.some.inj this⟩

/-- Where every block of `W` has an address, a reveal changes nothing. -/
theorem SameAs.reveal {W m m' : Mem} (h : SameAs W m) (hall : ∀ b blk, W.blocks b = some blk → blk.addr.isSome)
    {b : BlockId} {a : Nat} (hr : m.Reveal b m' a) : m' = m := by
  cases hr with
  | known => rfl
  | fresh hb _ hn _ =>
    obtain ⟨blkW, hW, hf⟩ := h.get hb
    have := hall b blkW hW
    simp only [fields, Prod.mk.injEq] at hf
    rw [← hf.1, hn] at this
    cases this

/-- So a sharing closure keeps the blocks. -/
theorem SameAs.closure {W m m' : Mem} {roots : List Val} (h : SameAs W m)
    (hall : ∀ b blk, W.blocks b = some blk → blk.addr.isSome) (hc : m.ExposeClosure roots m') : SameAs W m' := by
  revert h
  induction hc with
  | done => exact id
  | step hs _ ih =>
    intro h
    cases hs with
    | mk _ _ _ hsh =>
      cases hsh with
      | mk hr hb' =>
        obtain rfl := h.reveal hall hr
        exact ih (h.update hb' rfl)

/-- `mBuf`'s blocks at a choice of addresses. -/
theorem mBuf_withAddrs (f : BlockId → Option Nat) (b : BlockId) :
    (mBuf.withAddrs f).blocks b = if b = 0 then some fillZ else if b = 1 then some fBuf
      else if b = 2 then some { bufX with addr := f 2 } else none := by
  rcases b with _ | _ | _ | b <;> simp [mBuf, Mem.withAddrs, fillZ, fBuf, bufX, blk0]

/-- **Where the shapes' addresses could be a placement, no completion
holds a string at `buf`** (#1294): the conversion reveals `buf` at the
address the shape gives it, which lies past the bound, since a
placement keeps it apart from the zero-filled object and from `f`; the
only shared object there is `buf`, whose byte is `'X'`. -/
theorem buf_no_presome (u₀ : Nat) : ¬ ExtPreSome LB strSpec log u₀ "f" mBuf bufTys bufArgs := by
  rintro ⟨f, m₁, abis, m₂, c, d, ⟨pl, hc, hpl⟩, hto, -, hcl, hpre⟩
  -- The conversion: `f` gives `buf` an address `x`.
  obtain ⟨x, hx, hs₁⟩ : ∃ x, f 2 = some x ∧ SameAs (mBuf.withAddrs f) m₁ := by
    cases hto with
    | cons ht hrest =>
      cases hrest
      cases ht with
      | ptr _ hpi =>
        cases hpi with
        | blk hb _ he =>
          cases he with
          | mk hr hb' =>
            cases hr with
            | known hb2 _ ha =>
              exact ⟨_, by rw [mBuf_withAddrs] at hb2; simp at hb2; subst hb2; exact ha,
                SameAs.update (fun _ => rfl) hb' rfl⟩
            | fresh hb2 _ hn hv =>
              exfalso
              rw [mBuf_withAddrs] at hb2; simp at hb2; subst hb2
              obtain ⟨-, h0, h1, hd, -⟩ := hv
              have e0 := hd 0 fillZ 1 (by decide) (by rw [mBuf_withAddrs]; rfl) rfl trivial
              have e1 := hd 1 fBuf (Mem.addrBound - 1) (by decide) (by rw [mBuf_withAddrs]; rfl) rfl trivial
              simp [fillZ, fBuf, bufX, blk0, Mem.addrBound] at h1 e0 e1
              omega
  have hall : ∀ b blk, (mBuf.withAddrs f).blocks b = some blk → blk.addr.isSome := by
    intro b blk hb
    rw [mBuf_withAddrs] at hb
    rcases b with _ | _ | _ | b <;> simp at hb <;> subst hb <;> simp [fillZ, fBuf, blk0, hx]
  have hs₂ := hs₁.closure hall hcl
  -- `x` is past the bound.
  have hpx : pl 2 = x := hpl 2 x hx
  have hp0 : pl 0 = 1 := (hc.1 0 fillZ rfl).2.2.2 1 rfl
  have hp1 : pl 1 = Mem.addrBound - 1 := (hc.1 1 fBuf rfl).2.2.2 _ rfl
  have hpos := (hc.1 2 bufX rfl).2.1
  have d0 := hc.2.1 2 0 bufX fillZ (by decide) rfl rfl trivial trivial
  have d1 := hc.2.1 2 1 bufX fBuf (by decide) rfl rfl trivial trivial
  simp only [hpx, hp0, hp1, bufX, fillZ, fBuf, blk0, Mem.addrBound] at d0 d1 hpos
  have hxb : Mem.addrBound ≤ x := by simp only [Mem.addrBound]; omega
  -- The argument designates `buf` alone, one byte at `x`.
  simp only [strSpec, ↓reduceIte] at hpre
  obtain ⟨p, s, hargs, a, B, hpa, hB, -, hle, hlt, hbytes⟩ := hpre
  simp [Mem.argViewsFill, Mem.argViewFill, Mem.argView, bufTys, bufArgs] at hargs
  subst hargs
  cases hb2 : m₂.blocks 2 with
  | none => simp [Mem.ptrView, Mem.norm, Mem.shBlock?, hb2] at hB
  | some blk2 =>
    obtain ⟨blkW, hW, hf⟩ := hs₂.get hb2
    rw [mBuf_withAddrs] at hW; simp at hW; subst hW
    simp only [fields, Prod.mk.injEq] at hf
    obtain ⟨ha2, hc2, hz2, -, -⟩ := hf
    simp only [bufX, blk0] at ha2 hc2 hz2
    rw [hx] at ha2
    simp [Mem.ptrView, Mem.norm, Mem.shBlock?, hb2, ha2, hz2] at hB hpa
    obtain ⟨-, rfl⟩ := hB
    obtain ⟨-, rfl⟩ := hpa
    simp at hle hlt
    have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs0
    -- So `f` needs a zero byte at `x`, which no shared object there holds.
    have hz := hbytes.2
    simp only [List.length_nil, Nat.add_zero] at hz
    rcases hz with ⟨b, blk, base, ⟨hb, -, -, -, hab, hbl, hbu⟩, hib⟩ | ⟨⟨b, blk, base, ⟨hb, -⟩, hci⟩, -⟩
    · obtain ⟨blkW, hW, hf⟩ := hs₂.get hb
      simp only [fields, Prod.mk.injEq] at hf
      obtain ⟨hfa, hfc, hfz, -, -⟩ := hf
      rw [mBuf_withAddrs] at hW
      rcases b with _ | _ | _ | b <;> simp at hW <;> subst hW
      · simp [fillZ, blk0] at hfa hfz; rw [hfa] at hab; cases hab; rw [hfz] at hbu
        simp [Mem.addrBound] at hbu hxb; omega
      · simp [fBuf, blk0] at hfa hfz; rw [hfa] at hab; cases hab; rw [hfz] at hbu
        simp [Mem.addrBound] at hbu hxb; omega
      · rw [hfc] at hib; simp [bufX, blk0, Mem.intByte] at hib
    · obtain ⟨blkW, hW, hf⟩ := hs₂.get hb
      simp only [fields, Prod.mk.injEq] at hf
      obtain ⟨-, hfc, -, -, -⟩ := hf
      rw [mBuf_withAddrs] at hW
      rcases b with _ | _ | _ | b <;> simp at hW <;> subst hW <;> rw [hfc] at hci <;>
        simp [fillZ, fBuf, bufX, blk0, Mem.intByte] at hci

/-- A placement of `mBuf` but for the bound, `buf` at `2 ^ 47`. -/
def plB (b : BlockId) : Nat := if b = 0 then 1 else if b = 1 then Mem.addrBound - 1 else Mem.addrBound

/-- **`buf` at `2 ^ 47` could be a placement of `mBuf`** but for the
bound (`Mem.ShapeAddrs`). -/
theorem mBuf_shapeAddrs : mBuf.ShapeAddrs (fAt Mem.addrBound) := by
  refine ⟨plB, ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by simp [mBuf] at hc⟩,
    fun b a h => ?_⟩
  · rcases b with _ | _ | _ | b <;> simp [mBuf] at hb <;> subst hb <;>
      simp [plB, fillZ, fBuf, bufX, blk0, Block.Fits, Mem.addrBound]
  · rcases b with _ | _ | _ | b <;> simp [mBuf] at hb <;> subst hb <;>
      rcases b' with _ | _ | _ | b' <;> simp [mBuf] at hb' <;> subst hb' <;>
      simp_all [plB, fillZ, fBuf, bufX, blk0, Mem.addrBound]
  · by_cases hb : b = 2 <;> simp [fAt, hb] at h
    subst hb; simp [plB, h]

/-- `buf` revealed at `2 ^ 47` and exposed. -/
def bufE : Block := { bufX with addr := some Mem.addrBound, exposed := true }

theorem mBuf_reachB :
    ((mBuf.withAddrs (fAt Mem.addrBound)).update 2 bufE).Reachable bufArgs 2 :=
  ⟨by simp [Mem.isAlive, Mem.update, bufE, bufX, blk0], .inl ⟨bufE, by simp [Mem.update], rfl⟩⟩

/-- **The call's shape holds** (`ExtPrepShape`): `buf` at `2 ^ 47`,
converted, exposed and shared. -/
theorem mBuf_shape (u₀ : Nat) : ExtPrepShape LB u₀ mBuf bufTys bufArgs := by
  have hb2 : (mBuf.withAddrs (fAt Mem.addrBound)).blocks 2 = some { bufX with addr := some Mem.addrBound } := by
    rw [mBuf_withAddrs]; rfl
  have hE : ((mBuf.withAddrs (fAt Mem.addrBound)).update 2 bufE).blocks 2 = some bufE := by simp [Mem.update]
  refine ⟨fAt Mem.addrBound, (mBuf.withAddrs (fAt Mem.addrBound)).update 2 bufE, [_], _, mBuf_shapeAddrs,
    .cons (.ptr (by simp [Mem.LivePtr, Mem.norm, Mem.isAlive, hb2, bufX, blk0])
      (.blk hb2 (by simp [bufX, blk0]) (.mk (.known hb2 rfl rfl) hb2))) .nil, rfl,
    .step (.mk (b := 2) (blk := bufE) mBuf_reachB hE rfl (.mk (.known hE rfl rfl) hE))
      (.done fun b blk _ hb => ?_)⟩
  rcases b with _ | _ | _ | b <;> simp [Mem.update, Mem.withAddrs, mBuf, fillZ, fBuf, bufE, bufX, blk0] at hb <;>
    subst hb <;> rfl

/-- **No preparation at `mBuf` itself**: no address within the bound
fits `buf`. -/
theorem mBuf_no_prep (u₀ : Nat) : ¬ ExtPrep LB u₀ mBuf bufTys bufArgs := by
  rintro ⟨m₁, abis, m₂, m₃, hto, -, -, -⟩
  cases hto with
  | cons ht _ =>
    cases ht with
    | ptr _ hpi =>
      cases hpi with
      | blk hb _ he =>
        cases he with
        | mk hr _ =>
          cases hr with
          | known hb2 _ ha => simp [mBuf] at hb2; subst hb2; simp [bufX, blk0] at ha
          | fresh hb2 _ _ hv =>
            simp [mBuf] at hb2; subst hb2
            obtain ⟨-, h0, h1, hd, -⟩ := hv
            have e0 := hd 0 fillZ 1 (by decide) rfl rfl trivial
            have e1 := hd 1 fBuf (Mem.addrBound - 1) (by decide) rfl rfl trivial
            simp [fillZ, fBuf, bufX, blk0, Mem.addrBound] at h1 e0 e1
            omega

/-- The call `f(buf)` is to the environment's `int f(int *)`. -/
theorem mBuf_callOK (E : EnvSpec) (hE : (E.contract "f").type = none) (u : Nat) (hu : u = 0) :
    ExtCallOK LB E mBuf u "f" bufFty bufTys bufArgs 0 bufFty false := by
  subst hu
  refine ⟨⟨by decide, rfl, by decide, ?_, ?_⟩, fun d hd => by simp [mBuf] at hd, Linked.compatBy_none (by decide),
    fun _ => .cons (.inl (Linked.compatBy_none (by decide))) .nil⟩
  · intro _ _ h; rw [hE] at h; cases h
  · intro d hd
    have : LB.funDecls ⟨none, "f"⟩ = [(0, { fd "f" .external .none none with type := bufFty })] := rfl
    rw [this] at hd; simp at hd; subst hd; exact Linked.compatBy_none (by decide)

/-- **`f(buf)` is undefined** (`Step.callPreCompUB`): the shape holds,
the preparation at `mBuf` does not, and no completion at any shape
holds a string at `buf` (`buf_no_presome`). -/
theorem buf_call_ub (c : ExprCont) (k : Cont) (a : Act) (ha : a.unit = 0) (stk : List Frame) :
    Step LB strSpec log
      (.expr (.op callB intTy [.val (.ptr (.blk 1 0 .whole)) [], .val (.ptr (.blk 2 0 .whole)) []]) c k a stk mBuf) none .wrong := by
  refine .callPreCompUB (sym := "f") (h := 0) (t := bufFty) (knr := false) .here rfl ?_ rfl rfl rfl rfl
    (mBuf_callOK _ rfl _ ha) rfl (by simp [ptrQ]; rfl) ?_ (mBuf_shape _) (mBuf_no_prep _)
    (buf_no_presome log _) rfl
  · exact noConflict_empty _ (by simp)
  · exact fun ⟨_, ht, _⟩ => by change _ ∈ ([] : List CType) at ht; simp at ht

/-- **... and not refused** (`CallStep.placeRefused` needs
`ExtPreSome`). -/
theorem buf_call_not_refused (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) :
    ¬ CallStep LB strSpec log (.op callB intTy [.val (.ptr (.blk 1 0 .whole)) [], .val (.ptr (.blk 2 0 .whole)) []]) c k a stk
      mBuf none .refused := by
  intro h
  cases h with
  | placeMemRefused hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
    cases hp with
    | here => cases hr
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi => cases hi; cases hp'
      | 1, hi => cases hi; cases hp'
  | placeRefused hp hv _ hn hb _ hk _ _ _ hsome _ =>
    cases hp with
    | here =>
      simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
      simp only [Mem.norm, VerifiedCC.C.Ptr.blk.injEq] at hn
      obtain ⟨rfl, -⟩ := hn
      simp [mBuf] at hb
      subst hb
      simp only [fBuf, blk0, BlockKind.function.injEq, true_and] at hk
      subst hk
      exact buf_no_presome log _ hsome
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi => cases hi; cases hp'
      | 1, hi => cases hi; cases hp'

/-! ### The completions fill an ambiguous fragment too where another fails

`mFrF` with a second shared byte, at `2 ^ 47 - 7`, a fragment of an
ambiguous pointer (`.amb 2 4 0`) whose candidates are both live and
unplaced: no resolution exists, for the first byte's sake, and the
second is unresolved too (`Mem.UnresolvedAt`), so it is a byte a
completion fills (C-SEMANTICS `c17-1137-2`, #1295). The test stops
there: no call on the fixture is shown refused. -/

def fragMix : Block :=
  { ptrSh with contents := fun i => if i = 0 then .frag (.blk 2 0 .whole) 0 else if i = 1 then .frag (.amb 2 4 0 .whole) 0 else .int 0 }

def mMix : Mem :=
  { mFrF with blocks := fun b => if b = 1 then some fragMix else if b = 4 then some oneBlk else mFrF.blocks b, next := 5 }

theorem mMix_norm : mMix.norm (.amb 2 4 0 .whole) = .amb 2 4 0 .whole := by
  simp [Mem.norm, Mem.choiceOf, Mem.aliveB, mMix, mFrF, oneBlk]

theorem mMix_sharedFrag {p : Ptr} (h : mMix.SharedFrag p) : p = .blk 2 0 .whole ∨ p = .amb 2 4 0 .whole := by
  obtain ⟨a, b, blk, base, i, ⟨hb, -, hob, hsh, -, -, -⟩, hc⟩ := h
  rcases b with _ | _ | _ | _ | _ | b <;> simp [mMix, mFrF] at hb <;> subst hb
  · simp [bigShF, bigSh] at hc
  · simp only [fragMix] at hc; split at hc
    · cases hc; exact .inl rfl
    · split at hc
      · cases hc; exact .inr rfl
      · cases hc
  · simp [oneBlk] at hsh
  · simp [fBlkE, blk0, Block.isObject] at hob
  · simp [oneBlk] at hsh

theorem mMix_no_reveal : ¬ ∃ m' a, mMix.Reveal 2 m' a := by
  rintro ⟨m', a, h⟩
  cases h with
  | known hb _ ha => simp [mMix, mFrF] at hb; subst hb; cases ha
  | fresh hb _ _ hv =>
    simp [mMix, mFrF] at hb; subst hb
    obtain ⟨-, h0, h1, hd, -⟩ := hv
    have e0 := hd 0 bigShF 1 (by decide) rfl rfl trivial
    have e1 := hd 1 fragMix (Mem.addrBound - 8) (by decide) rfl rfl trivial
    have e3 := hd 3 fBlkE (Mem.addrBound - 9) (by decide) rfl rfl trivial
    simp [bigShF, bigSh, fragMix, ptrSh, oneBlk, fBlkE, blk0, Mem.addrBound] at h1 e0 e1 e3
    omega

theorem mMix_shared_at : mMix.SharedAt (Mem.addrBound - 8) 1 fragMix (Mem.addrBound - 8) :=
  ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by simp [fragMix, ptrSh, Mem.addrBound]⟩

theorem mMix_no_resolve {m m' : Mem} (h : m.RevealShared m') : m = mMix → False := by
  induction h with
  | done hr =>
    intro he; subst he
    have := hr (.blk 2 0 .whole) ⟨_, _, _, _, 0, mMix_shared_at, by simp [fragMix]⟩ 2 0 .whole oneBlk rfl rfl
    simp [oneBlk] at this
  | step hf hdd _ ih =>
    intro he; subst he
    rcases mMix_sharedFrag hf with rfl | rfl
    · change Mem.RevealDead mMix (.blk 2 0 .whole) _ at hdd
      cases hdd with
      | known hb hal => simp [mMix, mFrF] at hb; subst hb; simp [oneBlk] at hal
      | fresh hb hal => simp [mMix, mFrF] at hb; subst hb; simp [oneBlk] at hal
      | none hb => simp [mMix, mFrF] at hb
      | other hne => exact absurd rfl (hne _ _ _)
    · rw [mMix_norm] at hdd
      cases hdd with
      | other => exact ih rfl
  | live hf hq hv _ =>
    intro he; subst he
    rcases mMix_sharedFrag hf with rfl | rfl
    · cases hq; exact mMix_no_reveal ⟨_, _, hv⟩
    · rw [mMix_norm] at hq; cases hq

/-- **No resolution of `mMix` exists**, and the ambiguous fragment's
byte is unresolved at the choice of no address: in the mixed case, it
is a byte the completions fill (#1294, round 1). -/
theorem mixed_amb_unresolved :
    (¬ ∃ m', mMix.RevealShared m') ∧ (mMix.withAddrs fun _ => none).UnresolvedAt (Mem.addrBound - 7) := by
  refine ⟨?_, ⟨1, fragMix, Mem.addrBound - 8, ?_, ?_⟩⟩
  · rintro ⟨m', h⟩
    exact mMix_no_resolve h rfl
  · simpa using (show mMix.SharedAt (Mem.addrBound - 7) 1 fragMix (Mem.addrBound - 8) from
      ⟨rfl, rfl, rfl, rfl, rfl, by simp [Mem.addrBound], by simp [fragMix, ptrSh, Mem.addrBound]⟩)
  · have : Mem.addrBound - 7 - (Mem.addrBound - 8) = 1 := by simp [Mem.addrBound]
    simp only [Mem.withAddrs, mMix, this]
    simp [fragMix, Mem.intByte, Mem.fragAddr, Mem.ptrAddr, Mem.norm, Mem.choiceOf, Mem.aliveB, mMix, mFrF, oneBlk]

/-! ### An indeterminate shared byte is filled too (#1294, Codex round 3)

`mFrF`'s shared filler holds `.undef` bytes, which a character read may
read as any byte (C17 6.2.6.1p4-6; `Mem.ReadOK`). Where no resolution
exists (the unrelated fragment at `2 ^ 47 - 8`), the completions fill
them (`Mem.UnresolvedAt`), so a precondition that asks a string there
holds at some completion: a call out is refused, not undefined, and a
call that `FltCallOut` exempts (a `long double` result) stays outside the
domain, not undefined (`ExtPreOK`). The view at a resolution still masks
such a byte (`Step.callPreUB`, C-SEMANTICS `c17-1312`, #1312). -/

/-- `f` requires a string at address 1. -/
def strOneSpec : EnvSpec :=
  { contract := fun g => if g = "f" then { pre := fun _ _ _ V => ∃ s, Libc.BytesAt V 1 s } else Contract.any }

/-- Address 1, the first byte of the shared filler, holds `.undef`: no
integer value, so the completions fill it (`Mem.UnresolvedAt`, #1294
round 3). -/
theorem mFrF_undef_at (f : BlockId → Option Nat) : (mFrF.withAddrs f).UnresolvedAt 1 :=
  ⟨0, { bigShF with addr := some 1 }, 1,
    ⟨by simp [mFrF, Mem.withAddrs, bigShF, bigSh], rfl, rfl, rfl, rfl, Nat.le_refl _,
      by simp [bigShF, bigSh, Mem.addrBound]⟩, by simp [bigShF, bigSh, Mem.intByte]⟩

/-- The completion giving it 0 has an empty string at 1. -/
theorem undef_str_presome (u₀ : Nat) : ExtPreSome LO strOneSpec log u₀ "f" mFrF [] [] :=
  ⟨fun _ => none, _, [], _, fun _ => 0, fun _ _ => some 0, mFrF_shapeAddrs, .nil, rfl, mFrF_closure_done _,
    by simp only [strOneSpec, ↓reduceIte]; exact ⟨[], fun i h => absurd h (by simp), .inr ⟨mFrF_undef_at _, rfl⟩⟩⟩

/-- **A call whose precondition reads a string at an indeterminate
shared byte is refused, not undefined, where an unrelated fragment
cannot be placed** (#1294 round 3): `f()` from `mFrF`, where `f` asks,
as `puts` does of its argument (`Libc.StrAt`, through `Libc.BytesAt`),
for a string at 1, whose byte is `.undef`: a character read gives it
some byte (C17 6.2.6.1p4-6), and the completion giving it 0 meets the
precondition (an empty string, 7.1.1p1). -/
theorem undef_str_refused (c : ExprCont) (k : Cont) (a : Act) (ha : a.unit = 0) (stk : List Frame) :
    CallStep LO strOneSpec log (.op callF intTy [.val (.ptr (.blk 3 0 .whole)) []]) c k a stk mFrF none .refused := by
  refine .placeRefused (sym := "f") (h := 0) (t := voidFty) (knr := false) .here rfl ?_ rfl rfl rfl rfl
    (mFrF_callOK _ rfl _ ha) rfl ?_ (undef_str_presome log _) (mFrF_no_prep _)
  · exact noConflict_empty _ (by simp)
  · exact fun ⟨_, ht, _⟩ => by simp at ht

/-- **... and has no step to `.wrong`**: neither `Step.callPreCompUB`
(the precondition holds at a completion), nor `Step.callPreUB` (no
resolution), nor `Step.callUB` (the call has a step), nor any other
rule, outside an `asm` operand. -/
theorem undef_str_not_wrong (c : ExprCont) (hasm : ∀ info outs ins res i, c ≠ .asmOp info outs ins res i) (hac : ∀ fp, ¬ c.asmConflict fp)
    (k : Cont) (a : Act) (ha : a.unit = 0) (stk : List Frame) :
    ¬ Step LO strOneSpec log (.expr (.op callF intTy [.val (.ptr (.blk 3 0 .whole)) []]) c k a stk mFrF) none .wrong := by
  have kidv : ∀ {i : Nat} {q : RExpr}, [RExpr.val (.ptr (.blk 3 0 .whole)) []][i]? = some q →
      q = .val (.ptr (.blk 3 0 .whole)) [] := fun h => by
    have := List.mem_of_getElem? h; simp at this; exact this
  intro h
  generalize hs : State.expr (.op callF intTy [.val (.ptr (.blk 3 0 .whole)) []]) c k a stk mFrF = s at h
  generalize hw : State.wrong = w at h
  cases h with
  | callUB hp _ _ _ _ hno =>
    cases hs
    cases hp with
    | here => exact hno ⟨_, _, undef_str_refused log _ _ _ ha _⟩
    | kid hi hp' => rename_i i _ _; match i, hi with | 0, hi => cases hi; cases hp'
  | callPreUB hp hv _ hn hb _ hk _ _ _ _ _ hto _ hcl hrs =>
    cases hs
    cases hp with
    | here =>
      simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
      exact mFrF_no_prep 0 ⟨_, _, _, _, ha ▸ hto, by cases hto; rfl, hcl, hrs⟩
    | kid hi hp' => rename_i i _ _; match i, hi with | 0, hi => cases hi; cases hp'
  | callPreCompUB hp hv _ hn hb _ hk _ _ _ _ _ _ hno =>
    cases hs
    cases hp with
    | here =>
      simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
      simp only [Mem.norm, VerifiedCC.C.Ptr.blk.injEq] at hn
      obtain ⟨rfl, -⟩ := hn
      simp [mFrF] at hb
      subst hb
      simp only [fBlkE, blk0, BlockKind.function.injEq, true_and] at hk
      subst hk
      exact hno (undef_str_presome log _)
    | kid hi hp' => rename_i i _ _; match i, hi with | 0, hi => cases hi; cases hp'
  | call _ hcs => subst hw; cases hcs
  | asmConflictUB | asmUB | asmVolUB | asmPlaceUB => cases hs; exact absurd rfl (hasm _ _ _ _ _)
  | asmConflictTmpsUB hx => cases hs; exact hac _ hx
  | exprUB hp hin _ =>
    cases hs
    cases hp with
    | here => exact absurd hin.2 (by simp [NodeInSlice, callF])
    | kid hi hp' => obtain rfl := kidv hi; cases hp'; simp [RedInSlice] at hin
  | exprUBSome hp hu =>
    cases hs
    cases hp with
    | here =>
      cases hu <;> first | (rename_i hb _ _; cases hb; done) | (simp_all [RedInSlice, NodeInSlice, callF, accessed, bfAccessed, vaAccessed, NullptrRedex])
    | kid hi hp' =>
      obtain rfl := kidv hi; cases hp'
      cases hu <;> first | (rename_i hb _ _; cases hb; done) | (simp_all [RedInSlice, accessed, bfAccessed, vaAccessed, NullptrRedex])
  | exprConflictUB hx =>
    cases hs
    obtain ⟨_, _, _, _, _, hp, hk⟩ := hx
    cases hp with
    | here =>
      obtain ⟨_, _, ki, _, -, hi, -, x, hx', -⟩ := hk.of_unseq
      obtain rfl := kidv hi
      cases hx'
    | kid hi hp' => obtain rfl := kidv hi; cases hp'
  | volUB hp hvr _ _ =>
    cases hs
    cases hp with
    | here => simp [VolRedex, callF] at hvr
    | kid hi hp' => obtain rfl := kidv hi; cases hp'; simp [VolRedex] at hvr
  | atomicUB hp har _ _ _ _ | atomicVolUB hp har _ _ _ _ | atomicHitUB hp har _ _ _ _ _ _ =>
    cases hs
    cases hp with
    | here => simp [AtomicRedex, AtomicNodeIn, callF] at har
    | kid hi hp' => obtain rfl := kidv hi; cases hp'; simp [AtomicRedex] at har
  | atomicUBSome hp hu _ =>
    cases hs
    cases hp with
    | here => cases hu
    | kid hi hp' => obtain rfl := kidv hi; cases hp'; cases hu
  | exprAggUB hp _ hn _ _ =>
    cases hs
    cases hp with
    | here => simp [AggNodeIn, callF] at hn
    | kid hi hp' => obtain rfl := kidv hi; cases hp'
  | allocaUB _ hp _ _ _ =>
    cases hs
    cases hp with
    | kid hi hp' => obtain rfl := kidv hi; cases hp'
  | stmtExprUB _ hp _ _ _ =>
    cases hs
    cases hp with
    | kid hi hp' => obtain rfl := kidv hi; cases hp'
  | _ => first | (cases hs; done) | (cases hw; done)

/-- `long double`. -/
def ldQ : QualType := .mk (.float .longDouble) {} none

/-- `long double f(void)`. -/
def ldFty : FunType := .mk ldQ [] false true

/-- `long double f(void);` -/
def unitLd : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[{ fd "f" .external .none none with type := ldFty }]

def LLd : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitLd] }

/-- `f()`, through `long double (*)(void)`. -/
def callLd : ExprNode := .call (ex (.var (.global "f"))) #[] ldFty false

/-- The call `f()` is to the environment's `long double f(void)`. -/
theorem mFrF_callOK_ld (E : EnvSpec) (hE : (E.contract "f").type = none) (u : Nat) (hu : u = 0) :
    ExtCallOK LLd E mFrF u "f" ldFty [] [] 0 ldFty false := by
  subst hu
  refine ⟨⟨by decide, rfl, by decide, ?_, ?_⟩, fun d hd => by simp [mFrF] at hd, Linked.compatBy_none (by decide),
    fun _ => .nil⟩
  · intro _ _ h; rw [hE] at h; cases h
  · intro d hd
    have : LLd.funDecls ⟨none, "f"⟩ = [(0, { fd "f" .external .none none with type := ldFty })] := rfl
    rw [this] at hd; simp at hd; subst hd; exact Linked.compatBy_none (by decide)

/-- **`ExtPreOK` holds** for `f()` from `mFrF`: no resolution exists, and
the completion that gives the indeterminate byte at 1 the value 0 has
an empty string there. -/
theorem undef_str_preOK (u₀ : Nat) : ExtPreOK LLd strOneSpec log u₀ "f" mFrF [] [] := by
  refine ⟨fun m₁ m₂ m₃ hx hcl hrs => ?_, fun _ _ => ⟨fun _ => none, _, _, fun _ => 0, fun _ _ => some 0, mFrF_shapeAddrs, .nil,
    mFrF_closure_done _, ?_⟩⟩
  · cases hx
    obtain rfl := mFrF_closure_eq (fun _ => none) (by simpa using hcl)
    exact absurd ⟨m₃, by simpa using hrs⟩ mFrF_no_resolve
  · simp only [strOneSpec, ↓reduceIte]
    exact ⟨[], fun i h => absurd h (by simp), .inr ⟨mFrF_undef_at _, rfl⟩⟩

/-- So the call is outside the domain (`FltCallOut`: a `long double`
result). -/
theorem undef_str_fltCallOut (u₀ : Nat) (hu : u₀ = 0) :
    FltCallOut LLd strOneSpec log u₀ mFrF #[] ldFty [.val (.ptr (.blk 3 0 .whole)) []] :=
  ⟨.blk 3 0 .whole, [], [[]], 3, .whole, fBlkE, rfl, noConflict_empty _ (by simp), rfl, rfl, rfl, fun _ h => by simp at h,
    "f", 0, ldFty, false, rfl, mFrF_callOK_ld _ rfl _ hu, undef_str_preOK log _, .inr rfl⟩

/-- **... and not undefined** (`SemTestsFloat.fltCallOut_no_ub`). -/
theorem undef_str_ld_not_wrong (c : ExprCont) (hasm : ∀ info outs ins res i, c ≠ .asmOp info outs ins res i) (hac : ∀ fp, ¬ c.asmConflict fp)
    (k : Cont) (a : Act) (ha : a.unit = 0) (stk : List Frame) :
    ¬ Step LLd strOneSpec log (.expr (.op callLd ldQ [.val (.ptr (.blk 3 0 .whole)) []]) c k a stk mFrF) none .wrong := by
  have kidv : ∀ {i : Nat} {q : RExpr}, [RExpr.val (.ptr (.blk 3 0 .whole)) []][i]? = some q →
      q = .val (.ptr (.blk 3 0 .whole)) [] := fun h => by
    have := List.mem_of_getElem? h; simp at this; exact this
  refine SemTestsFloat.fltCallOut_no_ub LLd strOneSpec log (fun _ _ h => by cases h) hasm hac
    (fun r r' e' hp => ?_) (fun n ty kids r' e' hp => ?_) (fun n ty kids r' e' hp hn => ?_)
    (fun fn args fty gen ty kids r' e' hp => ?_) (fun b args nm fe ty kids r' e' hp => ?_)
    (fun xs body v ty cat loc r' e' hp => ?_) (fun r r' e' hp => ?_)
  · cases hp with
    | here =>
      refine ⟨fun h => absurd h.2 (by simp [NodeInSlice, callLd]), fun hu => ?_, fun h => by simp [VolRedex, callLd] at h⟩
      cases hu <;> first | (rename_i hb _ _; cases hb; done) | (simp_all [RedInSlice, NodeInSlice, callLd, accessed, bfAccessed, vaAccessed, NullptrRedex])
    | kid hi hp' =>
      obtain rfl := kidv hi; cases hp'
      refine ⟨fun h => by simp [RedInSlice] at h, fun hu => ?_, fun h => by simp [VolRedex] at h⟩
      cases hu <;> first | (rename_i hb _ _; cases hb; done) | (simp_all [RedInSlice, accessed, bfAccessed, vaAccessed, NullptrRedex])
  · rintro ⟨_, _, ki, _, -, hi, -, x, hx', -⟩
    cases hp with
    | here => obtain rfl := kidv hi; cases hx'
    | kid hi' hp' => obtain rfl := kidv hi'; cases hp'
  · cases hp with
    | here => simp [AggNodeIn, callLd] at hn
    | kid hi hp' => obtain rfl := kidv hi; cases hp'
  · cases hp with
    | here => exact undef_str_fltCallOut log _ ha
    | kid hi hp' => obtain rfl := kidv hi; cases hp'
  · cases hp with
    | kid hi hp' => obtain rfl := kidv hi; cases hp'
  · cases hp with
    | kid hi hp' => obtain rfl := kidv hi; cases hp'
  · cases hp with
    | here => exact ⟨fun h => by simp [AtomicRedex, AtomicNodeIn, callLd] at h, fun h => by cases h⟩
    | kid hi hp' =>
      obtain rfl := kidv hi; cases hp'
      exact ⟨fun h => by simp [AtomicRedex] at h, fun h => by cases h⟩

/-! ### An indeterminate byte of a structure argument is filled too (#1294, Codex round 4)

A structure argument's indeterminate bytes, and its padding, become
some bytes at the boundary (`ToAbi.agg`: `AbiBytes`, `PadStore`), so the
completions' argument views fill them (`Mem.argViewsFill`): a call out
whose precondition asks such a byte for a value is refused where no
resolution exists, not undefined, and one that `FltCallOut` exempts
stays outside the domain. The view at a resolution still masks an
indeterminate member (`.undef`; `Step.callPreUB`, C-SEMANTICS
`c17-1312`, #1312) and shows a padding byte as it is held (`5` in
`ptBytes`, below). -/

open VerifiedCC.C.SemTestsStructAbi (cs2 bcComp laidOut_bc bc_noPad padStore_noPad)

/-- `struct bc` (`SemTestsStructAbi.cs2`, entry 4: `_Bool b; char c;`). -/
def bcQ : QualType := .mk (.composite 4) {} none

/-- `int f(struct bc)`. -/
def bcFty : FunType := .mk intTy [bcQ] false true

/-- `enum E`, an incomplete table entry (compatible with `unsigned int`
once complete): the enumerated member of `cs2`'s `struct e` (entry 11).
Incomplete so that `struct e` has no layout (`e_noLayout`): since E1b a
member of a complete enumerated type is sized as its compatible type
(`SemTestsStructAbi.layoutSize_enum_member`), and the structure would
be laid out. -/
def enumE : EnumInfo :=
  { tag := some "E", compatible := .uint, fixedUnderlying := false, enumerators := #[],
    complete := false }

def unitBc (t : FunType) : Program where
  target := "x86_64-linux"
  composites := cs2
  enums := #[enumE]
  strings := #[]
  globals := #[]
  functions := #[{ fd "f" .external .none none with type := t }]

def LBc (t : FunType) : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitBc t] }

/-- `{ 1, c }` with `c` indeterminate. -/
def bcArgs : List Val := [.agg [.int 1, .undef]]
def bcTys : List CType := [.composite 4]

/-- `f` requires its argument to be `{ 1, v }` for some byte `v`. -/
def bcSpec : EnvSpec :=
  { contract := fun g => if g = "f" then { pre := fun _ _ args _ => ∃ v, args = [.agg [.int 1, .int v]] }
      else Contract.any }

/-- The argument is no pointer: it reaches no block. -/
theorem bc_noReach (f : BlockId → Option Nat) : ∀ v ∈ bcArgs, ∀ b, ¬ (mFrF.withAddrs f).ValReach v b := by
  intro v hv b h; simp [bcArgs] at hv; subst hv; exact h

theorem bc_closure_done (f : BlockId → Option Nat) : (mFrF.withAddrs f).ExposeClosure bcArgs (mFrF.withAddrs f) :=
  .done fun _ _ hr hb => mFrF_reach_shared_of f (bc_noReach f) hr hb

/-- Sharing what it reaches changes nothing. -/
theorem bc_closure_eq (f : BlockId → Option Nat) {m₂ : Mem} (h : (mFrF.withAddrs f).ExposeClosure bcArgs m₂) :
    m₂ = mFrF.withAddrs f := by
  cases h with
  | done => rfl
  | step hs _ =>
    cases hs with
    | mk hr hb hsh _ => rw [mFrF_reach_shared_of f (bc_noReach f) hr hb] at hsh; cases hsh

/-- Its bytes hold no pointer fragment. -/
theorem bc_expose (m : Mem) : m.ExposeFrags [.int 1, .undef] m :=
  .other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h) .nil)

/-- Its conversion gives the indeterminate byte any value. -/
theorem bc_toAbi {es : Array EnumInfo} (m : Mem) (v : BitVec 8) :
    ToAbiList T cs2 es m (bcTys.zip bcArgs) m [.agg [1, v]] :=
  .cons (.agg rfl (padStore_noPad laidOut_bc bc_noPad) (bc_expose m) (.cons (.inl rfl) (.cons (.inr rfl) .nil))) .nil

/-- A conversion of the argument changes nothing. -/
theorem bc_toAbi_eq {es : Array EnumInfo} {m m₁ : Mem} {abis : List AbiVal} (h : ToAbiList T cs2 es m (bcTys.zip bcArgs) m₁ abis) :
    m₁ = m := by
  cases h with
  | cons ht hr =>
    cases hr
    cases ht with
    | agg _ hp hx _ =>
      obtain rfl := SemTestsStructAbi.padStore_noPad_eq bc_noPad hp
      cases hx with
      | other _ hx => cases hx with
        | other _ hx => cases hx; rfl

/-- `f(s)`, `s` a `struct bc`. -/
def callBc (t : FunType) : ExprNode := .call (ex (.var (.global "f"))) #[.mk (.var (.local "s")) bcQ .rvalue default] t false

/-- A check of `t`'s types holds with the relation of `struct bc` to itself. -/
theorem compatBy_bc (t : FunType) {P : (Nat → Nat → Bool) → Bool} (h : P (fun a b => a == 4 && b == 4) = true) :
    (LBc t).CompatBy 0 0 P := by
  refine ⟨fun a b => a == 4 && b == 4, ?_, fun _ a b h => ?_, h⟩
  · intro a b h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨bcComp, bcComp, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, by
      show _ ∧ _; rw [show (LBc t).enumRel 0 0 = (LBc bcFty).enumRel 0 0 from rfl]; decide⟩⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; omega

/-- `long double f(struct bc)`. -/
def ldBcFty : FunType := .mk ldQ [bcQ] false true

/-- The call `f(s)` is to the environment's `f`, of either type. -/
theorem mFrF_callOK_bc (t : FunType) (E : EnvSpec) (hE : (E.contract "f").type = none) (u : Nat) (hu : u = 0)
    (ht : t = bcFty ∨ t = ldBcFty) :
    ExtCallOK (LBc t) E mFrF u "f" t bcTys bcArgs 0 t false := by
  subst hu
  have hd' : (LBc t).funDecls ⟨none, "f"⟩ = [(0, { fd "f" .external .none none with type := t })] := rfl
  rcases ht with rfl | rfl <;>
  refine ⟨⟨by decide, rfl, by decide, ?_, ?_⟩, fun d hd => by simp [mFrF] at hd, compatBy_bc _ (by decide),
    fun _ => .cons (.inl (compatBy_bc _ (by decide))) .nil⟩ <;>
  first
  | (intro _ _ h; rw [hE] at h; cases h)
  | (intro d hd; rw [hd'] at hd; simp at hd; subst hd; exact compatBy_bc _ (by decide))

/-- `struct bc` is laid out, in the units' table. -/
theorem bc_laidOutL (t : FunType) : LaidOut (LBc t).target ((LBc t).comps 0) ((LBc t).enums 0) (.composite 4) := laidOut_bc

/-- `struct bc` has no padding, in the units' table. -/
theorem bc_noPadL (t : FunType) (i : Nat) : ¬ PadAt (LBc t).target ((LBc t).comps 0) ((LBc t).enums 0) (.composite 4) i := bc_noPad i

/-- The completion giving the indeterminate member 0 meets the
precondition (`Mem.argViewsFill`). -/
theorem bc_presome (t : FunType) (u₀ : Nat) (hu : u₀ = 0) : ExtPreSome (LBc t) bcSpec log u₀ "f" mFrF bcTys bcArgs := by
  subst hu
  refine ⟨fun _ => none, _, _, _, fun _ => 0, fun _ _ => some 0, mFrF_shapeAddrs, bc_toAbi _ 0, rfl, bc_closure_done _, ?_⟩
  simp only [bcSpec, ↓reduceIte]
  refine ⟨0, ?_⟩
  simp [Mem.argViewsFill, Mem.argViewFill, bcArgs, bcTys, Mem.intByte, Mem.byteViewRes, Mem.byteView, bc_noPadL, bc_laidOutL]

/-- No preparation at `mFrF` itself: no resolution exists. -/
theorem bc_no_prep (t : FunType) (u₀ : Nat) (hu : u₀ = 0) : ¬ ExtPrep (LBc t) u₀ mFrF bcTys bcArgs :=
  fun ⟨m₁, abis, m₂, m₃, hto, _, hcl, hrs⟩ => by
    subst hu
    obtain rfl := bc_toAbi_eq hto
    obtain rfl := bc_closure_eq (fun _ => none) (by simpa using hcl)
    exact mFrF_no_resolve ⟨m₃, by simpa using hrs⟩

/-- The callee and its argument. -/
def bcKids : List RExpr := [.val (.ptr (.blk 3 0 .whole)) [], .val (.agg [.int 1, .undef]) []]

/-- **A call whose precondition asks a structure argument's
indeterminate member for a value is refused, not undefined, where an
unrelated fragment cannot be placed** (#1294 round 4): `f(s)` from
`mFrF`, `s` a `struct bc` whose `c` is `.undef`; the argument's conversion
gives that byte any value (`AbiBytes`), and the completion giving it 0
meets the precondition. -/
theorem bc_refused (c : ExprCont) (k : Cont) (a : Act) (ha : a.unit = 0) (stk : List Frame) :
    CallStep (LBc bcFty) bcSpec log (.op (callBc bcFty) intTy bcKids) c k a stk mFrF none .refused := by
  refine .placeRefused (sym := "f") (h := 0) (t := bcFty) (knr := false) .here rfl ?_ rfl rfl rfl rfl
    (mFrF_callOK_bc _ _ rfl _ ha (.inl rfl)) rfl ?_ (bc_presome log _ _ ha) (bc_no_prep _ _ ha)
  · exact noConflict_empty _ (by simp)
  · exact fun ⟨_, ht, _⟩ => by change _ ∈ ([] : List CType) at ht; simp at ht

/-- **... and has no step to `.wrong`**, outside an `asm` operand. -/
theorem bc_not_wrong (c : ExprCont) (hasm : ∀ info outs ins res i, c ≠ .asmOp info outs ins res i) (hac : ∀ fp, ¬ c.asmConflict fp)
    (k : Cont) (a : Act) (ha : a.unit = 0) (stk : List Frame) :
    ¬ Step (LBc bcFty) bcSpec log (.expr (.op (callBc bcFty) intTy bcKids) c k a stk mFrF) none .wrong := by
  have kidv : ∀ {i : Nat} {q : RExpr}, bcKids[i]? = some q →
      q = .val (.ptr (.blk 3 0 .whole)) [] ∨ q = .val (.agg [.int 1, .undef]) [] := fun h => by
    have := List.mem_of_getElem? h; simpa [bcKids] using this
  have hv' : ∀ {p vs fps}, valsOf bcKids = some (.ptr p :: vs, fps) → p = .blk 3 0 .whole ∧ vs = bcArgs := fun hv => by
    simp only [bcKids, valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
    exact ⟨hv.1.1.symm, hv.1.2.symm⟩
  intro h
  generalize hs : State.expr (.op (callBc bcFty) intTy bcKids) c k a stk mFrF = s at h
  generalize hw : State.wrong = w at h
  cases h with
  | callUB hp _ _ _ _ hno =>
    cases hs
    cases hp with
    | here => exact hno ⟨_, _, bc_refused log _ _ _ ha _⟩
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp'
  | callPreUB hp hv _ hn hb _ hk _ _ _ _ _ hto hlen hcl hrs =>
    cases hs
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hv' hv
      exact bc_no_prep bcFty a.unit ha ⟨_, _, _, _, hto, hlen, hcl, hrs⟩
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp'
  | callPreCompUB hp hv _ hn hb _ hk _ _ _ _ _ _ hno =>
    cases hs
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hv' hv
      simp only [Mem.norm, VerifiedCC.C.Ptr.blk.injEq] at hn
      obtain ⟨rfl, -⟩ := hn
      simp [mFrF] at hb
      subst hb
      simp only [fBlkE, blk0, BlockKind.function.injEq, true_and] at hk
      subst hk
      exact hno (bc_presome log _ _ ha)
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp'
  | call _ hcs => subst hw; cases hcs
  | asmConflictUB | asmUB | asmVolUB | asmPlaceUB => cases hs; exact absurd rfl (hasm _ _ _ _ _)
  | asmConflictTmpsUB hx => cases hs; exact hac _ hx
  | exprUB hp hin _ =>
    cases hs
    cases hp with
    | here => exact absurd hin.2 (by simp [NodeInSlice, callBc])
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp' <;> simp [RedInSlice] at hin
  | exprUBSome hp hu =>
    cases hs
    cases hp with
    | here =>
      cases hu <;> first | (rename_i hb _ _; cases hb; done) | (simp_all [RedInSlice, NodeInSlice, callBc, accessed, vaAccessed])
    | kid hi hp' =>
      rcases kidv hi with rfl | rfl <;> cases hp' <;>
      cases hu <;> first | (rename_i hb _ _; cases hb; done) | (simp_all [accessed])
  | exprConflictUB hx =>
    cases hs
    obtain ⟨_, _, _, _, _, hp, hk⟩ := hx
    cases hp with
    | here =>
      obtain ⟨_, _, ki, _, -, hi, -, x, hx', -⟩ := hk.of_unseq
      rcases kidv hi with rfl | rfl <;> cases hx'
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp'
  | volUB hp hvr _ _ =>
    cases hs
    cases hp with
    | here => simp [VolRedex, callBc] at hvr
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp' <;> simp [VolRedex] at hvr
  | atomicUB hp har _ _ _ _ | atomicVolUB hp har _ _ _ _ | atomicHitUB hp har _ _ _ _ _ _ =>
    cases hs
    cases hp with
    | here => simp [AtomicRedex, AtomicNodeIn, callBc] at har
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp' <;> simp [AtomicRedex] at har
  | atomicUBSome hp hu _ =>
    cases hs
    cases hp with
    | here => cases hu
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp' <;> cases hu
  | exprAggUB hp _ hn _ _ =>
    cases hs
    cases hp with
    | here => simp [AggNodeIn, callBc] at hn
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp'
  | allocaUB _ hp _ _ _ =>
    cases hs
    cases hp with
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp'
  | stmtExprUB _ hp _ _ _ =>
    cases hs
    cases hp with
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp'
  | _ => first | (cases hs; done) | (cases hw; done)

/-- The argument's bytes, all kept (no padding). -/
theorem bc_fragsAt (t : FunType) : argFragsAt (LBc t).target ((LBc t).comps 0) ((LBc t).enums 0) bcTys bcArgs = [.int 1, .undef] := by
  simp [argFragsAt, bcTys, bcArgs, bc_noPadL, List.zipIdx]

/-- **`ExtPreOK` holds** for `f(s)` to `long double f(struct bc)`: no
resolution exists, and the completion giving the indeterminate member 0
meets the precondition. -/
theorem bc_preOK (u₀ : Nat) (hu : u₀ = 0) : ExtPreOK (LBc ldBcFty) bcSpec log u₀ "f" mFrF bcTys bcArgs := by
  subst hu
  refine ⟨fun m₁ m₂ m₃ hx hcl hrs => ?_, fun _ _ => ⟨fun _ => none, _, _, fun _ => 0, fun _ _ => some 0, mFrF_shapeAddrs,
    by rw [bc_fragsAt]; exact bc_expose _, bc_closure_done _, ?_⟩⟩
  · obtain rfl : m₁ = mFrF := by
      cases hx with
      | other _ hx => cases hx with
        | other _ hx => cases hx; rfl
    obtain rfl := bc_closure_eq (fun _ => none) (by simpa using hcl)
    exact absurd ⟨m₃, by simpa using hrs⟩ mFrF_no_resolve
  · simp only [bcSpec, ↓reduceIte]
    refine ⟨0, ?_⟩
    simp [Mem.argViewsFill, Mem.argViewFill, bcArgs, bcTys, Mem.intByte, Mem.byteViewRes, Mem.byteView, bc_noPadL, bc_laidOutL]

/-- So the call is outside the domain (`FltCallOut`: a `long double`
result). -/
theorem bc_fltCallOut (u₀ : Nat) (hu : u₀ = 0) :
    FltCallOut (LBc ldBcFty) bcSpec log u₀ mFrF #[.mk (.var (.local "s")) bcQ .rvalue default] ldBcFty bcKids :=
  ⟨.blk 3 0 .whole, bcArgs, [[], []], 3, .whole, fBlkE, rfl, noConflict_empty _ (by simp), rfl, rfl, rfl,
    fun v hv => by simp [bcArgs] at hv; subst hv; exact ⟨by simp [Passable, Val.Indet], by simp⟩,
    "f", 0, ldBcFty, false, rfl, mFrF_callOK_bc _ _ rfl _ hu (.inr rfl), bc_preOK log _ hu, .inr rfl⟩

/-- **... and not undefined** (`SemTestsFloat.fltCallOut_no_ub`). -/
theorem bc_ld_not_wrong (c : ExprCont) (hasm : ∀ info outs ins res i, c ≠ .asmOp info outs ins res i) (hac : ∀ fp, ¬ c.asmConflict fp)
    (k : Cont) (a : Act) (ha : a.unit = 0) (stk : List Frame) :
    ¬ Step (LBc ldBcFty) bcSpec log (.expr (.op (callBc ldBcFty) ldQ bcKids) c k a stk mFrF) none .wrong := by
  have kidv : ∀ {i : Nat} {q : RExpr}, bcKids[i]? = some q →
      q = .val (.ptr (.blk 3 0 .whole)) [] ∨ q = .val (.agg [.int 1, .undef]) [] := fun h => by
    have := List.mem_of_getElem? h; simpa [bcKids] using this
  refine SemTestsFloat.fltCallOut_no_ub _ bcSpec log (fun _ _ h => by cases h) hasm hac
    (fun r r' e' hp => ?_) (fun n ty kids r' e' hp => ?_) (fun n ty kids r' e' hp hn => ?_)
    (fun fn args fty gen ty kids r' e' hp => ?_) (fun b args nm fe ty kids r' e' hp => ?_)
    (fun xs body v ty cat loc r' e' hp => ?_) (fun r r' e' hp => ?_)
  · cases hp with
    | here =>
      refine ⟨fun h => absurd h.2 (by simp [NodeInSlice, callBc]), fun hu => ?_, fun h => by simp [VolRedex, callBc] at h⟩
      cases hu <;> first | (rename_i hb _ _; cases hb; done) | (simp_all [RedInSlice, NodeInSlice, callBc, accessed, vaAccessed])
    | kid hi hp' =>
      rcases kidv hi with rfl | rfl <;> cases hp' <;>
      refine ⟨fun h => by simp [RedInSlice] at h, fun hu => ?_, fun h => by simp [VolRedex] at h⟩ <;>
      cases hu <;> first | (rename_i hb _ _; cases hb; done) | (simp_all [accessed])
  · rintro ⟨_, _, ki, _, -, hi, -, x, hx', -⟩
    cases hp with
    | here => rcases kidv hi with rfl | rfl <;> cases hx'
    | kid hi' hp' => rcases kidv hi' with rfl | rfl <;> cases hp'
  · cases hp with
    | here => simp [AggNodeIn, callBc] at hn
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp'
  · cases hp with
    | here => exact bc_fltCallOut log _ ha
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp'
  · cases hp with
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp'
  · cases hp with
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp'
  · cases hp with
    | here => exact ⟨fun h => by simp [AtomicRedex, AtomicNodeIn, callBc] at h, fun h => by cases h⟩
    | kid hi hp' =>
      rcases kidv hi with rfl | rfl <;> cases hp' <;>
      exact ⟨fun h => by simp [AtomicRedex] at h, fun h => by cases h⟩

/-! ### Known padding of a structure argument is filled too (#1294, Codex round 4) -/

open VerifiedCC.C.SemTestsStructAbi (pad_at_padding laidOut_flat)

/-- `struct pt` (`SemTestsStructs.ptComp`, entry 0 of `cs2`: `char c;
int x; long y;`), bytes 1 to 3 padding. -/
def ptAggQ : QualType := .mk (.composite 0) {} none

/-- `int f(struct pt)`. -/
def ptFty : FunType := .mk intTy [ptAggQ] false true

/-- A `struct pt` whose padding byte 1 holds 5. -/
def ptBytes : List AByte := [.int 0, .int 5, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0,
  .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0]
def ptArgs : List Val := [.agg ptBytes]
def ptTys : List CType := [.composite 0]

/-- `f` requires byte 1 of its argument, padding, to be 0. -/
def padSpec : EnvSpec :=
  { contract := fun g => if g = "f" then { pre := fun _ _ args _ => ∃ bs, args = [.agg bs] ∧ bs[1]? = some (.int 0) }
      else Contract.any }

/-- `struct pt` is laid out. -/
theorem laidOut_pt {es' : Array EnumInfo} : LaidOut T cs2 es' (.composite 0) := laidOut_flat rfl rfl

/-- Its bytes hold no pointer fragment. -/
theorem pt_expose (m : Mem) : m.ExposeFrags ptBytes m := by
  simp only [ptBytes]
  repeat (first | exact .nil | refine .other (fun _ _ h => nomatch h) ?_)

/-- Its conversion keeps the bytes (`PadStore` may also replace the
padding). -/
theorem pt_toAbi {es : Array EnumInfo} (m : Mem) :
    ToAbiList T cs2 es m (ptTys.zip ptArgs) m [.agg [0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  refine .cons (.agg rfl ⟨laidOut_pt, rfl, fun i b b' h1 h2 => .inl ⟨?_, fun _ => ?_⟩⟩ (pt_expose m) ?_) .nil
  · rw [h1] at h2; exact (Option.some.inj h2).symm
  · have := List.mem_of_getElem? h1; simp [ptBytes] at this; rcases this with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · simp only [ptBytes]
    repeat (first | exact .nil | refine .cons (.inl rfl) ?_)

/-- The argument reaches no block. -/
theorem pt_noReach (f : BlockId → Option Nat) : ∀ v ∈ ptArgs, ∀ b, ¬ (mFrF.withAddrs f).ValReach v b := by
  intro v hv b h; simp [ptArgs] at hv; subst hv; exact h

/-- **The completions fill a structure argument's padding** (#1294
round 4): the conversion may pass byte 1 of `struct pt`, padding, as
any byte (`PadStore`, C17 6.2.6.1p6), so the completion giving it 0
meets a precondition that asks it to be 0, though the argument holds 5
there (`Mem.argViewsFill`). -/
theorem pt_presome (t : FunType) (u₀ : Nat) (hu : u₀ = 0) : ExtPreSome (LBc t) padSpec log u₀ "f" mFrF ptTys ptArgs := by
  subst hu
  refine ⟨fun _ => none, _, _, _, fun _ => 0, fun _ _ => some 0, mFrF_shapeAddrs, pt_toAbi _, rfl,
    .done fun _ _ hr hb => mFrF_reach_shared_of _ (pt_noReach _) hr hb, ?_⟩
  simp only [padSpec, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  have hp : PadAt (LBc t).target ((LBc t).comps 0) ((LBc t).enums 0) (.composite 0) 1 := pad_at_padding.1
  have hl : LaidOut (LBc t).target ((LBc t).comps 0) ((LBc t).enums 0) (.composite 0) := laidOut_pt
  simp [ptBytes, hp, hl]

/-! ### A structure argument with no layout: every byte may be filled (#1294, Codex round 5) -/

open VerifiedCC.C.SemTestsStructAbi (eComp)

/-- `struct e` (`SemTestsStructAbi.eComp`, entry 11 of `cs2`: `enum E e;
char c;`, with `enum E` an incomplete entry, `enumE`), bytes 5 to 7
padding, though with its enumerated member of no size it has no layout
here (`LaidOut`): a structure whose layout the model does not compute
(#1294 round 6 P3-1). Since E1b no valid C17 structure lacks a layout:
`layoutSize` sizes every complete member type, an enumerated one as its
compatible integer type. So the example takes an incomplete entry, which
a valid program cannot have as a member (C17 6.7.2.1p3); it pins the
semantics' no-layout path, not a C17 program. -/
def eQ : QualType := .mk (.composite 11) {} none

/-- `int f(struct e)`. -/
def eFty : FunType := .mk intTy [eQ] false true

/-- `long double f(struct e)`. -/
def ldEFty : FunType := .mk ldQ [eQ] false true

/-- A `struct e` whose padding byte 5 holds 5. -/
def eBytes : List AByte := [.int 1, .int 0, .int 0, .int 0, .int 7, .int 5, .int 0, .int 0]
def eArgs : List Val := [.agg eBytes]
def eTys : List CType := [.composite 11]

/-- `f` requires byte 5 of its argument to be 0. -/
def ePadSpec : EnvSpec :=
  { contract := fun g => if g = "f" then { pre := fun _ _ args _ => ∃ bs, args = [.agg bs] ∧ bs[5]? = some (.int 0) }
      else Contract.any }

/-- `struct e` has no layout here. -/
theorem e_noLayout (t : FunType) : ¬ LaidOut (LBc t).target ((LBc t).comps 0) ((LBc t).enums 0) (.composite 11) := by
  intro hl
  cases hl with
  | comp hd hs _ =>
    rw [show ((LBc t).comps 0)[11]? = some eComp from rfl] at hd; cases hd
    have := hs { name := some "e", type := .mk (.enum 0) {} none, offset := 0, align := 4 } (by simp [eComp]) rfl
      (fun _ h => by cases h)
    exact absurd this (show ¬ (layoutSize T cs2 #[enumE] (.enum 0)).isSome = true by decide)
  | leaf h _ => exact h 11 rfl

/-- Its bytes hold no pointer fragment. -/
theorem e_expose (m : Mem) : m.ExposeFrags eBytes m := by
  simp only [eBytes]
  repeat (first | exact .nil | refine .other (fun _ _ h => nomatch h) ?_)

/-- Sharing what the argument reaches changes nothing. -/
theorem e_closure_eq (f : BlockId → Option Nat) {m₂ : Mem} (h : (mFrF.withAddrs f).ExposeClosure eArgs m₂) :
    m₂ = mFrF.withAddrs f := by
  have h0 : ∀ v ∈ eArgs, ∀ b, ¬ (mFrF.withAddrs f).ValReach v b := by
    intro v hv b h; simp [eArgs] at hv; subst hv; exact h
  cases h with
  | done => rfl
  | step hs _ =>
    cases hs with
    | mk hr hb hsh _ => rw [mFrF_reach_shared_of f h0 hr hb] at hsh; cases hsh

theorem e_closure_done (f : BlockId → Option Nat) : (mFrF.withAddrs f).ExposeClosure eArgs (mFrF.withAddrs f) :=
  .done fun _ _ hr hb => mFrF_reach_shared_of f (fun v hv b h => by simp [eArgs] at hv; subst hv; exact h) hr hb

/-- A check of `t`'s types holds with the relation of `struct e` to itself. -/
theorem compatBy_e (t : FunType) {P : (Nat → Nat → Bool) → Bool} (h : P (fun a b => a == 11 && b == 11) = true) :
    (LBc t).CompatBy 0 0 P := by
  refine ⟨fun a b => a == 11 && b == 11, ?_, fun _ a b h => ?_, h⟩
  · intro a b h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨eComp, eComp, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, by
      show _ ∧ _; rw [show (LBc t).enumRel 0 0 = (LBc eFty).enumRel 0 0 from rfl]; decide⟩⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; omega

/-- The call `f(s)` is to the environment's `f`, of either type. -/
theorem mFrF_callOK_e (t : FunType) (E : EnvSpec) (hE : (E.contract "f").type = none) (u : Nat) (hu : u = 0)
    (ht : t = eFty ∨ t = ldEFty) :
    ExtCallOK (LBc t) E mFrF u "f" t eTys eArgs 0 t false := by
  subst hu
  have hd' : (LBc t).funDecls ⟨none, "f"⟩ = [(0, { fd "f" .external .none none with type := t })] := rfl
  rcases ht with rfl | rfl <;>
  refine ⟨⟨by decide, rfl, by decide, ?_, ?_⟩, fun d hd => by simp [mFrF] at hd, compatBy_e _ (by decide),
    fun _ => .cons (.inl (compatBy_e _ (by decide))) .nil⟩ <;>
  first
  | (intro _ _ h; rw [hE] at h; cases h)
  | (intro d hd; rw [hd'] at hd; simp at hd; subst hd; exact compatBy_e _ (by decide))

/-- **`ExtPreOK` holds for a structure argument with no layout** (#1294
round 5): no resolution exists, and the completion giving each of its
bytes the value 0 (`Mem.argViewsFill`: with its padding not known,
every byte may take any value or keep its view) meets the precondition,
though the argument holds 5 at padding byte 5 (C17 6.2.6.1p6,
6.5.2.2p4). -/
theorem e_preOK (t : FunType) (u₀ : Nat) (hu : u₀ = 0) : ExtPreOK (LBc t) ePadSpec log u₀ "f" mFrF eTys eArgs := by
  subst hu
  have hfr : argFragsAt (LBc t).target ((LBc t).comps 0) ((LBc t).enums 0) eTys eArgs = eBytes := by
    simp [argFragsAt, eTys, eArgs, e_noLayout, List.zipIdx, eBytes]
  refine ⟨fun m₁ m₂ m₃ hx hcl hrs => ?_, fun _ _ => ⟨fun _ => none, _, _, fun _ => 0, fun _ _ => some 0,
    mFrF_shapeAddrs, by rw [hfr]; exact e_expose _, e_closure_done _, ?_⟩⟩
  · have hx' : mFrF.ExposeFrags eBytes m₁ := by simpa [argFrags, eArgs] using hx
    obtain rfl : m₁ = mFrF := by
      simp only [eBytes] at hx'
      repeat (first | (cases hx'; rfl) | (cases hx' with | other _ hx' => ?_))
    obtain rfl := e_closure_eq (fun _ => none) (by simpa using hcl)
    exact absurd ⟨m₃, by simpa using hrs⟩ mFrF_no_resolve
  · simp only [ePadSpec, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp [eBytes, e_noLayout]

/-- `f(s)`, `s` a `struct e`. -/
def callE (t : FunType) : ExprNode := .call (ex (.var (.global "f"))) #[.mk (.var (.local "s")) eQ .rvalue default] t false

/-- The callee and its argument. -/
def eKids : List RExpr := [.val (.ptr (.blk 3 0 .whole)) [], .val (.agg eBytes) []]

/-- So `f(s)` to `int f(struct e)` is `CallReady`: outside the domain. -/
theorem e_callReady (u₀ : Nat) (hu : u₀ = 0) :
    CallReady (LBc eFty) ePadSpec log u₀ mFrF #[.mk (.var (.local "s")) eQ .rvalue default] eFty eKids :=
  ⟨.blk 3 0 .whole, eArgs, [[], []], 3, .whole, fBlkE, rfl, noConflict_empty _ (by simp), rfl, rfl, rfl,
    fun v hv => by simp [eArgs] at hv; subst hv; exact ⟨by simp, by simp [Passable, Val.Indet]⟩,
    .inl ⟨"f", 0, eFty, false, rfl, mFrF_callOK_e _ _ rfl _ hu (.inl rfl), e_preOK log _ _ hu⟩⟩

/-- **... and `Step.callUB` does not make it undefined** (its guard,
`CallUBGuard`, fails). -/
theorem e_no_callUB (u₀ : Nat) (hu : u₀ = 0) :
    ¬ CallUBGuard (LBc eFty) ePadSpec log u₀ mFrF #[.mk (.var (.local "s")) eQ .rvalue default] eFty eKids := by
  rintro ⟨⟨hl, -⟩ | h, -⟩
  · subst hu; exact e_noLayout eFty (hl _ (List.mem_singleton_self _) 11 rfl)
  · exact h (e_callReady log _ hu)

/-- `f(s)` to `long double f(struct e)` is outside the domain too
(`FltCallOut`). -/
theorem e_fltCallOut (u₀ : Nat) (hu : u₀ = 0) :
    FltCallOut (LBc ldEFty) ePadSpec log u₀ mFrF #[.mk (.var (.local "s")) eQ .rvalue default] ldEFty eKids :=
  ⟨.blk 3 0 .whole, eArgs, [[], []], 3, .whole, fBlkE, rfl, noConflict_empty _ (by simp), rfl, rfl, rfl,
    fun v hv => by simp [eArgs] at hv; subst hv; exact ⟨by simp [Passable, Val.Indet], by simp⟩,
    "f", 0, ldEFty, false, rfl, mFrF_callOK_e _ _ rfl _ hu (.inr rfl), e_preOK log _ _ hu, .inr rfl⟩

/-- **... and not undefined** (`SemTestsFloat.fltCallOut_no_ub`). -/
theorem e_ld_not_wrong (c : ExprCont) (hasm : ∀ info outs ins res i, c ≠ .asmOp info outs ins res i) (hac : ∀ fp, ¬ c.asmConflict fp)
    (k : Cont) (a : Act) (ha : a.unit = 0) (stk : List Frame) :
    ¬ Step (LBc ldEFty) ePadSpec log (.expr (.op (callE ldEFty) ldQ eKids) c k a stk mFrF) none .wrong := by
  have kidv : ∀ {i : Nat} {q : RExpr}, eKids[i]? = some q →
      q = .val (.ptr (.blk 3 0 .whole)) [] ∨ q = .val (.agg eBytes) [] := fun h => by
    have := List.mem_of_getElem? h; simpa [eKids] using this
  refine SemTestsFloat.fltCallOut_no_ub _ ePadSpec log (fun _ _ h => by cases h) hasm hac
    (fun r r' e' hp => ?_) (fun n ty kids r' e' hp => ?_) (fun n ty kids r' e' hp hn => ?_)
    (fun fn args fty gen ty kids r' e' hp => ?_) (fun b args nm fe ty kids r' e' hp => ?_)
    (fun xs body v ty cat loc r' e' hp => ?_) (fun r r' e' hp => ?_)
  · cases hp with
    | here =>
      refine ⟨fun h => absurd h.2 (by simp [NodeInSlice, callE]), fun hu => ?_, fun h => by simp [VolRedex, callE] at h⟩
      cases hu <;> first | (rename_i hb _ _; cases hb; done) | (simp_all [RedInSlice, NodeInSlice, callE, accessed, vaAccessed])
    | kid hi hp' =>
      rcases kidv hi with rfl | rfl <;> cases hp' <;>
      refine ⟨fun h => by simp [RedInSlice] at h, fun hu => ?_, fun h => by simp [VolRedex] at h⟩ <;>
      cases hu <;> first | (rename_i hb _ _; cases hb; done) | (simp_all [accessed])
  · rintro ⟨_, _, ki, _, -, hi, -, x, hx', -⟩
    cases hp with
    | here => rcases kidv hi with rfl | rfl <;> cases hx'
    | kid hi' hp' => rcases kidv hi' with rfl | rfl <;> cases hp'
  · cases hp with
    | here => simp [AggNodeIn, callE] at hn
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp'
  · cases hp with
    | here => exact e_fltCallOut log _ ha
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp'
  · cases hp with
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp'
  · cases hp with
    | kid hi hp' => rcases kidv hi with rfl | rfl <;> cases hp'
  · cases hp with
    | here => exact ⟨fun h => by simp [AtomicRedex, AtomicNodeIn, callE] at h, fun h => by cases h⟩
    | kid hi hp' =>
      rcases kidv hi with rfl | rfl <;> cases hp' <;>
      exact ⟨fun h => by simp [AtomicRedex] at h, fun h => by cases h⟩

/-- **`main_ret_comp_ub`'s return is not refused** (#1294 round 3):
`CStep.step` forwards a shaped refusal only where `ExitPreSome` holds,
and `noExit`'s precondition holds at no completion. -/
theorem main_ret_comp_not_refused :
    ¬ CStep SemTests.L2 noExit (.run (.ret (.int 0) .stop SemTests.actA [] mSh) log) none (.run .refused log) := by
  intro h
  generalize ht : CState.run .refused log = t at h
  cases h with
  | step hs _ _ _ _ hex =>
    injection ht with h1
    subst h1
    obtain ⟨_, _, _, _, _, _, _, _, hpre⟩ := hex _ _ _ _ rfl rfl
      ⟨fAt Mem.addrBound, _, _, _, mSh_shapeAt _ (Nat.le_refl _), .val (.int rfl),
        by simpa [Cont.scopes, Mem.freeAll] using mSh_fillAt_closure _⟩
    simp [noExit] at hpre
  | mainRetUB => cases ht
  | mainRetCompUB => cases ht

end VerifiedCC.C.SemTestsCompletion
