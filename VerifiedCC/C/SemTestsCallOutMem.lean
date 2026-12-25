/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsRetMem
import VerifiedCC.Proof.Lower.DesigMem

/-!
# Tests: a call out whose result is returned in memory (Quake Q5 PRs C1a-ii and C2-ext)

A call to the environment whose result is a structure of more than 16
bytes, on x86-64 (`retInMem`), passes the address of a temporary of the
caller's as the first argument (`CallStep.externalMem`); the pending
frame's activation keeps it (`Act.outDest`); the response is INTEGER
bits (`RetShape`; that they are the address is the environment's
premise, psABI §3.2.3, which the semantics does not check), and `Step.extRet` reads the
result from the temporary (`ExtRetVal`) and resumes with `Act.outDest`
cleared; the temporary, still among the full expression's temporaries
and in the caller's base, lives until the end of the full expression
(`ExprCont.tmps`, `Step.tmpsEnd`, PR C2-ext). The fixture is
`SemTestsRetMem`'s: `struct t { long a, b, c; }`, 24 bytes, entry 0 of
unit 0's table; its temporary is shared and not exposed.

* **Such a call is covered** (`sig_outbound_mem`), and only out, on
  x86-64, for a result over 16 bytes (`not_sig_inbound_mem`,
  `not_sig_outbound_16`, `not_sig_outbound_aarch64`), with a prototype
  and scalar parameters (`not_sig_outbound_mem_knr`,
  `not_sig_outbound_mem_aggParam`).
* **Such a call is always the memory path** (`call_out_mem`): never
  `CallStep.external`.
* **The response is INTEGER bits** (`retShape_mem`, `not_retShape_agg`).
* **The result is read from the temporary, which the return does not
  free** (`extRetVal_reads`, `extRetVal_keeps`).
* **A well-formed memory return is no environment violation, and
  `EnvRespOK` admits it** (`mem_ret_no_violation`, `mem_ret_respOK`).
* **The resumed activation's `Act.outDest` is cleared** (`extRet_outDest`), so a
  second call out from it with a result in registers starts from none
  and reads its result as before (`second_call_out_none`,
  `second_extRetVal_reg`).
* **A return from a `_Noreturn` such function is undefined**
  (`noreturn_mem_ret_ub`, `Step.extRetNoreturnUB` reads as `ExtRetVal`),
  and the structure's bytes are no such return (`noreturn_mem_agg_not_ub`).
* **The temporary is storage with no declared type**: in the memory
  the call waits in, the pending activation's temporary is a block of
  type `.untyped` (`call_out_mem_untyped`), so every byte of it may be
  written and none is volatile (`temp_writable`), whatever the result's
  members' qualifiers, as for
  `struct c { const long a; volatile long b; long c; }` (`retInMem_c`).
  On the fixture's untyped temporary, a byte write by the environment
  (where `struct c`'s `const` member is) is a permitted operation
  (`env_writes_temp`), and the temporary meets `InArgs.mem`'s
  writability and volatility premises, for a callback that returns its
  own result there (`temp_inArgs`).
* **The environment cannot free the temporary** (`temp_owner_unit`,
  `env_free_refused`): `Mem.EnvOps.free` frees only blocks the
  environment allocated (`Owner.envHeap`).
* **A temporary that cannot be placed is refused, a fault**
  (`temp_unplaceable`, `call_mem_refused`, `call_mem_refused_fault`):
  beside a live block filling the address space, no address fits the
  temporary, and the call takes `CallStep.placeMemRefused` to
  `State.refused`, which the open semantics counts as a fault, not
  undefined behaviour. The precondition is judged first: where the
  contract's precondition fails, no call is refused (`refused_needs_pre`),
  and a call whose arguments are prepared is undefined (`mem_call_preUB`).
* **The temporary lives until the end of the full expression** (PR
  C2-ext, C17 6.2.4p8): the call records it among the full expression's
  temporaries and in the caller's base (`call_out_mem_tmps`); the return
  leaves it alive and `Step.tmpsEnd` frees it (`ret_then_end`); a
  `break` out of a statement expression that abandons the full
  expression leaves it alive, and the end of the activation's outermost
  block frees it, once (`break_keeps`).
* **The temporary is shared, not exposed** (PR C2-ext;
  `call_out_mem_unexposed`): an integer equal to its address converts
  to a pointer with no provenance (`no_cand`, `cast_addr_only`), and
  such a pointer is true, also in the memory after the temporary is
  freed (`not_p_zero`, which evaluates `truth` of `.addr 4096` there:
  the step that makes `!p` 0 in `p = (g(), (unsigned char *)a)`); a pointer a callback receives with
  that address has none either (`callback_ptr_addr_only`). The
  environment reads and writes it before the return
  (`env_rw_before_return`); after the return it still reads it
  (`env_read_after_return`) but may not write it (Quake Q5 PR C2, F2:
  `Block.envNoWrite`; `write_after_return_bad`, which pins the mark on
  `Step.extRet`), and a store of the units' to it is unaffected
  (`store_after_return`); after the end of the full expression it
  cannot even read it (`env_read_after_end_bad`).

The traces below (PR C2-low) pin these down further:

* **The hidden argument is the temporary's address** (`call_out_mem_arg`):
  the event's and the pending frame's first argument are `.mk 64 a₀`, with
  `a₀` the address of the block `Act.outDest` keeps.
* **The result is the bytes the environment wrote** (`ret_writes`): a
  response writing `0xAB` returns an aggregate whose first byte is `0xAB`,
  whatever INTEGER bits it returns (`extRetVal_bits`), and a later write
  to the temporary is the environment's violation, the result being the
  value copied out at the return (`later_write_bad`).
* **Two temporaries, and an abandoned one** (`first_call_tmps`,
  `second_call_tmps`, `two_tmps_end`, `abandon_then_complete`): the IDs
  recorded, in order, and the clock at which each dies, once.
* **Conversions of the address** (`cast_4096`, `not_redex`): the cast of
  4096 is the address with no provenance, and `!` of it is 0. Beside an
  adjacent exposed object it is that object's one-past pointer and nothing
  else (`adj_intToPtr`, `adj_intToPtr_only`), which designates no
  destination of positive size (`onePast_no_resolve`), so a call in with
  it as its hidden argument has no `InArgs` (`adj_no_inArgs`).
* **A later call's contract sees the temporary** (`pre_sees_tmp`,
  `h_write_bad`, `tmp_gone_after_end`): its precondition sees it after
  `g` returned, a response of it writing the temporary is the
  environment's violation (`Step.envBad`), and after the end of the full
  expression the temporary is gone from the view.
* **Exhaustion from a retained temporary** (`first_fills`,
  `full_unplaceable`, `second_mem_refused`, `after_free_places`): the
  first temporary fills the last hole, so a second in the same full
  expression is refused; once the first is freed, the same allocation
  is placed at its address.
-/

namespace VerifiedCC.C.SemTestsCallOutMem

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C.SemTestsRetMem

variable (log : List Event)

/-- The temporary, at 4096: 24 bytes, aligned to 8, the unit's, with no
declared type, placed and shared but not exposed (as
`CallStep.externalMem` allocates and shares it). -/
def tmpBlk : Block :=
  { size := 24, align := 8, contents := fun _ => .undef, alive := true, addr := some 4096, exposed := false, born := 0,
    died := none, shared := true, kind := .object true, owner := .unit, ty := .untyped }

/-- `s` and the temporary. -/
def mT : Mem := mem fun b => if b = 0 then some sBlk else if b = 1 then some tmpBlk else none

/-- An activation of unit 0 with the temporary pending. -/
def aT : Act := { Act.startIn 0 sF sBody none with outDest := some (.blk 1 0 .whole) }

/-! ### Coverage -/

def pTy : QualType := .mk (.composite 1) {} none

/-- **A call out to `struct t f(void)` is covered** (`SigCovered
.outbound`, through `retInMem`); a call in through the same type is not
(`DefCovered` is the gate for those), nor is a call out with a 16-byte
result, nor one on AArch64. -/
theorem sig_outbound_mem : SigCovered .outbound Target.x86_64_linux comps #[] sTy = true := by decide
theorem not_sig_inbound_mem : SigCovered .inbound Target.x86_64_linux comps #[] sTy = false := by decide
theorem not_sig_outbound_16 :
    SigCovered .outbound Target.x86_64_linux comps #[] (.mk pTy [] false true) = false := by decide
theorem not_sig_outbound_aarch64 : SigCovered .outbound Target.aarch64_linux comps #[] sTy = false := by decide
theorem not_sig_outbound_mem_knr :
    SigCovered .outbound Target.x86_64_linux comps #[] (.mk tTy [] false false) = false := by decide
theorem not_sig_outbound_mem_aggParam :
    SigCovered .outbound Target.x86_64_linux comps #[] (.mk tTy [tTy] false true) = false := by decide

/-! ### The call -/

/-- **A call out from unit 0 whose result is `struct t` is the memory
path**: the pending frame's activation has a temporary, and the
argument list has a first element (the temporary's address, as
`CallStep.externalMem` gives it; not checked here). -/
theorem call_out_mem {E : EnvSpec} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    {l : Option Event} {sym : String} {abis : List AbiVal} {hist : List Event} {rt : QualType} {e' : RExpr}
    {c' : ExprCont} {k' : Cont} {a' : Act} {stk' : List Frame} {m' : Mem} (ha : a.unit = 0) (hrt : rt.ty = .composite 0)
    (hs : CallStep LS E log e c k a stk m l (.wait (.pending sym abis hist rt e' c' k' a' :: stk') m')) :
    ∃ bt r₀ rest, a'.outDest = some (.blk bt 0 .whole) ∧ abis = r₀ :: rest := by
  cases hs with
  | external _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
    rw [ha, hrt] at hr; exact absurd hr (by decide)
  | externalMem => exact ⟨_, _, _, rfl, rfl⟩

/-! ### The response -/

/-- **The response for a pending `struct t` result is INTEGER 64 bits**,
whatever bits (the psABI has the callee return the temporary's address,
a premise of the environment's, docs/TRUST.md, that the semantics does
not check). -/
theorem retShape_mem (f : String) (args : List AbiVal) (e : RExpr) (c : ExprCont) (k : Cont) (stk : List Frame)
    (w : BitVec 64) : RetShape LS (.pending f args [] tTy e c k aT :: stk) (some (.mk 64 w)) := by
  simp only [RetShape]
  split
  · rfl
  · exact absurd rfl ‹_›

/-- **Not the structure's bytes.** -/
theorem not_retShape_agg (f : String) (args : List AbiVal) (e : RExpr) (c : ExprCont) (k : Cont) (stk : List Frame)
    (bs : List (BitVec 8)) : ¬ RetShape LS (.pending f args [] tTy e c k aT :: stk) (some (.agg bs)) := by
  simp only [RetShape]
  split
  · simp [AbiVal.shape]
  · exact absurd rfl ‹_›

/-! ### The result -/

theorem tmp_resolve : Mem.Resolve mT (mT.norm (.blk 1 0 .whole)) 24 8 1 0 :=
  .blk rfl rfl rfl (by decide) (SemTestsVarargs.aligned_of rfl (by decide) (by decide))

/-- **The result is read from the temporary.** -/
theorem extRetVal_reads :
    ExtRetVal LS mT aT tTy (some (.mk 64 4096)) mT (.agg (Mem.getBytes tmpBlk 0 24)) := by
  unfold ExtRetVal
  split
  case isFalse hc => exact absurd rfl hc
  exact ⟨⟨_, rfl⟩, _, 24, 8, 1, 0, _, rfl, rfl, rfl, .mk tmp_resolve rfl, rfl⟩

/-- **And the temporary is not freed** by the return (C17 6.2.4p8: it
lives until the end of the full expression, `Step.tmpsEnd`): whatever
the result read, the block the temporary resolves to is still alive
after. -/
theorem extRetVal_keeps {r : Option AbiVal} {m₂ : Mem} {v : Val} (h : ExtRetVal LS mT aT tTy r m₂ v) :
    ∃ blk, m₂.blocks 1 = some blk ∧ blk.alive = true := by
  unfold ExtRetVal at h
  split at h
  case isFalse hc => exact absurd rfl hc
  obtain ⟨-, p, n, al, b, off, bs, hp, hn, -, hl, -⟩ := h
  cases hp; cases hn
  cases hl with
  | mk hr _ =>
    cases hr
    exact ⟨_, rfl, rfl⟩

/-- With no temporary, no result is read for `struct t`. -/
theorem extRetVal_needs_temp {m : Mem} {r : Option AbiVal} {m₂ : Mem} {v : Val} :
    ¬ ExtRetVal LS m { aT with outDest := none } tTy r m₂ v := by
  unfold ExtRetVal
  split
  case isFalse hc => exact absurd rfl hc
  rintro ⟨-, _, _, _, _, _, _, hp, -⟩
  cases hp

/-- **A well-formed memory return is no violation of the environment's**:
INTEGER 64 bits, the temporary live, the contract allowing it. -/
theorem mem_ret_no_violation (e : RExpr) (c : ExprCont) (k : Cont) (hbr : ¬ RetBreach log mT) :
    ¬ EnvViolation LS EnvSpec.any log [.pending "g" [] [] tTy e c k aT] mT (.extRet (some (.mk 64 4096)) []) := by
  rintro ⟨-, hb | ⟨m₁, hops, hn | hc | ⟨f, args, hist, rt, e', c', k', a, stk', heq, hno⟩ | hbr'⟩⟩
  · cases hb
  · cases hops; exact hn _ _ _ _ _ _ _ _ _ rfl
  · cases hops; exact hc trivial
  · cases hops; cases heq; exact hno ⟨_, _, extRetVal_reads⟩
  · cases hops; exact hbr hbr'

/-- **And it is a response `EnvRespOK` admits** (the fallback when the
operations fail at placement), read in the memory before them. -/
theorem mem_ret_respOK (e : RExpr) (c : ExprCont) (k : Cont) :
    EnvRespOK LS [.pending "g" [] [] tTy e c k aT] mT (.extRet (some (.mk 64 4096)) []) :=
  ⟨retShape_mem "g" [] e c k [] 4096, _, _, _, _, _, _, _, _, _, rfl, _, _, extRetVal_reads⟩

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

def intTyL : QualType := .mk (.int .long) {} none

/-- **A second call out from the resumed activation starts from none**:
with its result in registers, its pending frame has no temporary
(`CallStep.externalMem` needs `retInMem`) ... -/
theorem second_call_out_none {E : EnvSpec} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} {l : Option Event} {sym : String} {abis : List AbiVal} {hist : List Event} {rt : QualType} {e' : RExpr}
    {c' : ExprCont} {k' : Cont} {a' : Act} {stk' : List Frame} {m' : Mem} (hrt : rt.ty = .int .long)
    (hs : CallStep LS E log e c k { a with outDest := none } stk m l
      (.wait (.pending sym abis hist rt e' c' k' a' :: stk') m')) :
    a'.outDest = none := by
  cases hs with
  | external => rfl
  | externalMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr => rw [hrt] at hr; simp [retInMem] at hr

/-- ... **and reads its result as `OfAbiRet` does.** -/
theorem second_extRetVal_reg {m : Mem} {r : Option AbiVal} {m₂ : Mem} {v : Val} :
    ExtRetVal LS m { aT with outDest := none } intTyL r m₂ v ↔
      OfAbiRet LS (LS.comps 0) (LS.enums 0) m (.int .long) r m₂ v := by
  unfold ExtRetVal
  split
  · exact absurd ‹_› (by decide)
  · rfl

/-! ### A `_Noreturn` function returning in memory -/

/-- `_Noreturn struct t g(void);`, external, declared in unit 0 beside
`s`. -/
def gF : FunctionDecl :=
  { sF with name := "g", symbol := "g", linkage := .external, noreturn := true, body := none }
def LN : Linked :=
  { target := Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base,
    units := [{ unitS with functions := #[sF, gF] }] }

theorem g_noreturn : ∃ d ∈ LN.funDecls ⟨none, "g"⟩, d.2.noreturn = true := by decide +kernel

/-- **A return from `g` that `extRet` would take is undefined**
(`Step.extRetNoreturnUB`, C17 6.7.4p8): its result read from the
temporary, as `ExtRetVal` reads it. -/
theorem noreturn_mem_ret_ub (hbr : ¬ RetBreach log mT) :
    Step LN EnvSpec.any log (.wait [.pending "g" [] [] tTy (.hole []) .discard .stop aT] mT)
      (some (.extRet (some (.mk 64 4096)) [])) .wrong := by
  refine .extRetNoreturnUB (m₂ := mT) (v := .agg (Mem.getBytes tmpBlk 0 24)) trivial .nil ?_ g_noreturn hbr
  unfold ExtRetVal
  split
  case isFalse hc => exact absurd rfl hc
  exact ⟨⟨_, rfl⟩, _, 24, 8, 1, 0, _, rfl, rfl, rfl, .mk tmp_resolve rfl, rfl⟩

/-- **A return of the structure's bytes is no return `extRet` would
take, so not undefined either**: `RetShape` rejects it. -/
theorem noreturn_mem_agg_not_ub (bs : List (BitVec 8)) :
    ¬ Step LN EnvSpec.any log (.wait [.pending "g" [] [] tTy (.hole []) .discard .stop aT] mT)
      (some (.extRet (some (.agg bs)) [])) .wrong := by
  intro h
  cases h with
  | extRetNoreturnUB _ _ hv =>
    unfold ExtRetVal at hv
    split at hv
    case isFalse hc => exact hc rfl
    obtain ⟨⟨w, hw⟩, -⟩ := hv
    cases hw
  | envPlaceUB he _ _ _ hn => simp only [envRespOps, Option.some.injEq] at he; subst he; exact hn ⟨_, .nil⟩

/-! ### The temporary is writable -/

/-- The block a fresh `.untyped` allocation gives has no declared type. -/
theorem alloc_untyped {M M' : Mem} {n al : Nat} {bt : BlockId}
    (h : M.alloc n al .untyped (.object true) .unit false = (M', bt)) :
    ∃ blk, M'.blocks bt = some blk ∧ blk.ty = .untyped ∧ blk.exposed = false := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  subst h1 h2
  simp [Mem.alloc, Mem.update]

/-- **The temporary is storage with no declared type**: in the memory the
call waits in, the block the pending frame's activation keeps has none
(`.untyped`); argument conversion and sharing keep declared types
(`Proof.Lower.TyKeep`). -/
theorem call_out_mem_untyped {L : Linked} {E : EnvSpec} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} {l : Option Event} {sym : String} {abis : List AbiVal} {hist : List Event}
    {rt : QualType} {e' : RExpr} {c' : ExprCont} {k' : Cont} {a' : Act} {stk' : List Frame} {m' : Mem}
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = true)
    (hs : CallStep L E log e c k a stk m l (.wait (.pending sym abis hist rt e' c' k' a' :: stk') m')) :
    ∃ bt blk, a'.outDest = some (.blk bt 0 .whole) ∧ m'.blocks bt = some blk ∧ blk.ty = .untyped := by
  cases hs with
  | external _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr => rw [hrm] at hr; cases hr
  | @externalMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ blkT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal hr hbt =>
    obtain ⟨blk, hb, hty, -⟩ := alloc_untyped hal
    have hT : blkT.ty = .untyped := by
      cases hr with
      | known => rw [hb] at hbt; cases hbt; exact hty
      | fresh hb' => rw [hb] at hb'; cases hb'; simp [Mem.update] at hbt; rw [← hbt]; exact hty
    exact ⟨_, { blkT with shared := true }, rfl, by simp [Mem.update, Mem.recordExt, Mem.pushView], hT⟩

/-- **The temporary is shared but not exposed** (PR C2-ext): in the
memory the call waits in, the block the pending frame's activation keeps
is shared with the environment and not exposed, so no conversion of an
integer to a pointer gets its provenance (`cast_addr_only`). -/
theorem call_out_mem_unexposed {L : Linked} {E : EnvSpec} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} {l : Option Event} {sym : String} {abis : List AbiVal} {hist : List Event}
    {rt : QualType} {e' : RExpr} {c' : ExprCont} {k' : Cont} {a' : Act} {stk' : List Frame} {m' : Mem}
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = true)
    (hs : CallStep L E log e c k a stk m l (.wait (.pending sym abis hist rt e' c' k' a' :: stk') m')) :
    ∃ bt blk, a'.outDest = some (.blk bt 0 .whole) ∧ m'.blocks bt = some blk ∧ blk.exposed = false ∧
      blk.shared = true := by
  cases hs with
  | external _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr => rw [hrm] at hr; cases hr
  | @externalMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ blkT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal hr hbt =>
    obtain ⟨blk, hb, -, hex⟩ := alloc_untyped hal
    have hE : blkT.exposed = false := by
      cases hr with
      | known => rw [hb] at hbt; cases hbt; exact hex
      | fresh hb' => rw [hb] at hb'; cases hb'; simp [Mem.update] at hbt; rw [← hbt]; exact hex
    exact ⟨_, { blkT with shared := true }, rfl, by simp [Mem.update, Mem.recordExt, Mem.pushView], hE, rfl⟩

/-- **Every byte of a fresh untyped temporary may be written, and none is
volatile**, whatever its size. -/
theorem temp_writable (m : Mem) (n al : Nat) :
    ∃ blk, (m.alloc n al .untyped (.object true) .unit false).1.blocks
        (m.alloc n al .untyped (.object true) .unit false).2 = some blk ∧
      blk.WritableBytes 0 n ∧ ¬ blk.VolBits 0 n (fun _ => 255) := by
  simp only [Mem.alloc, Mem.update, ↓reduceIte, Option.some.injEq, exists_eq_left']
  exact ⟨⟨rfl, fun _ _ _ _ _ h => h⟩, fun ⟨_, _, _, _, _, h⟩ => h⟩

/-- `struct c { const long a; volatile long b; long c; }`: 24 bytes, a
`const` and a `volatile` member. -/
def cComp : Composite :=
  let cL : QualType := .mk (.int .long) { const := true } none
  let vL : QualType := .mk (.int .long) { volatile := true } none
  { tComp with
    tag := some "c"
    members := #[{ name := some "a", type := cL, offset := 0, align := 8 },
      { name := some "b", type := vL, offset := 8, align := 8 }, mLong "c" 16] }

/-- `struct c` is returned in memory, so a call out with that result
takes `CallStep.externalMem`, whose temporary is untyped. -/
theorem retInMem_c : retInMem Target.x86_64_linux #[cComp] #[] (.composite 0) = true := by decide

/-- **A byte write to the untyped temporary is permitted**: the
environment's write of byte 0 of the fixture's temporary, where
`struct c`'s `const` member is, is an `EnvOps` operation (whether a
response carrying it is allowed is its contract's). -/
theorem env_writes_temp (A : Nat → Prop) :
    ∃ m', mT.EnvOps A [.write 4096 1] m' :=
  ⟨_, .write (b := 1) (blk := tmpBlk) (base := 4096) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
    ⟨⟨rfl, fun _ _ _ _ _ h => h⟩, rfl⟩ .nil⟩

/-- **The temporary forwarded to a callback meets `InArgs.mem`'s
writability and volatility premises**: its bytes are writable and none
is volatile. -/
theorem temp_inArgs : tmpBlk.WritableBytes 0 24 ∧ ¬ tmpBlk.VolBits 0 24 (fun _ => 255) :=
  ⟨⟨rfl, fun _ _ _ _ _ h => h⟩, fun ⟨_, _, _, _, _, h⟩ => h⟩

/-! ### The environment cannot free the temporary -/

/-- The temporary `CallStep.externalMem` allocates is the unit's. -/
theorem temp_owner_unit (m : Mem) (n al : Nat) (t : DeclTy) :
    ∃ blk, (m.alloc n al t (.object true) .unit false).1.blocks (m.alloc n al t (.object true) .unit false).2 = some blk ∧
      blk.owner = .unit := by
  simp [Mem.alloc, Mem.update]

/-- **The environment's `free` of the temporary's address is refused**:
`EnvOps.free` frees only blocks of `Owner.envHeap`, and every block of
`mT` is the unit's. -/
theorem env_free_refused (A : Nat → Prop) (ops : List EnvOp) (m' : Mem) : ¬ mT.EnvOps A (.free 4096 :: ops) m' := by
  intro h
  cases h with
  | free hb _ ho =>
    simp only [mT, mem] at hb
    split at hb
    · cases hb; cases ho
    · split at hb
      · cases hb; cases ho
      · cases hb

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

/-- **The refusal is a fault, not undefined behaviour**, in the open
semantics. -/
theorem call_mem_refused_fault {E : EnvSpec} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} (hc : ¬ ExprConflict e) (hrmw : e.rmwOpen = false)
    (hs : CallStep LS E log e c k a stk m none .refused) :
    (openLTS LS E).step (.expr e c k a stk m, log) none (.refused, log) ∧
      (openLTS LS E).fault (.refused, log) ∧ ¬ (openLTS LS E).ub (.refused, log) :=
  ⟨⟨.call hc hs hrmw, by simp⟩, trivial, id⟩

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

/-- **A call whose arguments are prepared and whose precondition fails is
undefined** (`Step.callPreUB`), its result returned in memory or not. -/
theorem mem_call_preUB {L : Linked} {E : EnvSpec} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} {fn args fty gen ty kids e' p vs fps b s blk sym h t knr m₁ abis m₂ m₃}
    (hE : ∀ f std h args sv, ¬ (E.contract f).pre std h args sv)
    (hp : Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e')
    (hv : valsOf kids = some (.ptr p :: vs, fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0 s) (hb : m.blocks b = some blk) (hal : blk.alive) (hk : blk.kind = .function none sym)
    (hx : ExtCallOK L E m a.unit sym fty (args.toList.map (·.ty.ty)) vs h t knr)
    (hna : noAbiTy L.target fty.ret.ty = false) (hnaa : ∀ x ∈ args.toList, noAbiTy L.target x.ty.ty = false)
    (hva : ¬ VarAggs t.params.length (args.toList.map (·.ty.ty)))
    (hta : ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((args.toList.map (·.ty.ty)).zip vs) m₁ abis)
    (hl : abis.length = vs.length) (hcl : m₁.ExposeClosure vs m₂) (hrs : m₂.RevealShared m₃)
    (hrmw : e.rmwOpen = false) :
    Step L E log (.expr e c k a stk m) none .wrong :=
  .callPreUB hp hv hnc hn hb hal hk hx hna hnaa hva (hE _ _ _ _ _) hta hl hcl hrs hrmw

/-! ### The temporary's lifetime (PR C2-ext, C17 6.2.4p8) -/

/-- **The call records the temporary in the full expression and in the
caller's base**: the pending frame resumes the full expression with the
temporary among its temporaries (`ExprCont.addTmp`), and the caller's
continuation with it in its base (`Cont.addBase`). -/
theorem call_out_mem_tmps {E : EnvSpec} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    {l : Option Event} {sym : String} {abis : List AbiVal} {hist : List Event} {rt : QualType} {e' : RExpr}
    {c' : ExprCont} {k' : Cont} {a' : Act} {stk' : List Frame} {m' : Mem} (ha : a.unit = 0) (hrt : rt.ty = .composite 0)
    (hs : CallStep LS E log e c k a stk m l (.wait (.pending sym abis hist rt e' c' k' a' :: stk') m')) :
    ∃ bt, a'.outDest = some (.blk bt 0 .whole) ∧ c' = c.addTmp bt ∧ k' = k.addBase bt := by
  cases hs with
  | external _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
    rw [ha, hrt] at hr; exact absurd hr (by decide)
  | externalMem => exact ⟨_, rfl, rfl, rfl⟩

/-- The caller's continuation in the fixture: a block whose base holds
the temporary, block 1 (`Cont.addBase 1 (.endBlock [] .stop)`). -/
def kT : Cont := (Cont.endBlock [] .stop).addBase 1

theorem kT_eq : kT = .endBlock [1] .stop := rfl

/-- The result `extRet` gives the full expression. -/
def resT : RExpr := .val (.agg (Mem.getBytes tmpBlk 0 24)) (Footprint.settleCall [])

/-- The temporary after its call's return: the environment may no longer
write it (`Block.envNoWrite`; Quake Q5 PR C2, F2). -/
def tmpBlkR : Block := { tmpBlk with envNoWrite := true }

/-- The memory `Step.extRet` resumes `g()`'s caller with, before its view
is popped: the temporary marked (`Mem.endEnvWrite` of `aT.outDest`). -/
def mR : Mem := mT.endEnvWrite aT.outDest

theorem mR_blocks (b : BlockId) :
    mR.blocks b = if b = 0 then some sBlk else if b = 1 then some tmpBlkR else none := by
  by_cases h1 : b = 1
  · subst h1; rfl
  · simp only [mR, aT, Mem.endEnvWrite, h1, ↓reduceIte]; simp [mT, mem, h1]

/-- **The return leaves the temporary alive, and the end of the full
expression frees it**: from the pending call `g()` as a discarded full
expression with block 1 its temporary, `Step.extRet` resumes it with
block 1 still alive (C17 6.2.4p8: its lifetime has not ended), and
`Step.tmpsEnd` then frees block 1 and drops it from the caller's
base. -/
theorem ret_then_end (hbr : ¬ RetBreach log mT) :
    Step LS EnvSpec.any log (.wait [.pending "g" [] [] tTy (.hole []) (.tmps [1] .discard) kT aT] mT)
        (some (.extRet (some (.mk 64 4096)) []))
        (.expr resT (.tmps [1] .discard) kT { aT with outDest := none } [] mR.popView) ∧
    (mR.popView.blocks 1).map (·.alive) = some true ∧
    Step LS EnvSpec.any log (.expr resT (.tmps [1] .discard) kT { aT with outDest := none } [] mR.popView) none
        (.expr resT .discard (.endBlock [] .stop) { aT with outDest := none } [] (mR.popView.freeAll [1])) ∧
    ((mR.popView.freeAll [1]).blocks 1).map (·.alive) = some false :=
  ⟨.extRet trivial .nil extRetVal_reads .here hbr, rfl, .tmpsEnd rfl, rfl⟩

/-- **A jump that abandons the full expression keeps the temporary until
the activation returns, which frees it once**: a `break` out of a
statement expression (`({ … break; … })` inside a loop) whose enclosing
full expression holds block 1 as a temporary leaves that full expression
without `Step.tmpsEnd` and frees none of the statement expression's or
loop's blocks; block 1 stays alive, in the activation's outermost block
(`Cont.addBase`). The end of that block (`Step.nullEnd`) frees it, and
the activation returns (`Step.nullStop`). Block 1 died at the clock of
that one free, and the clock advanced by one, so it was freed exactly
once (a second free would restamp it and advance the clock again). -/
theorem break_keeps (cnd : Ast.Expr) (body : Stmt) (v : Option Ast.Expr) (sbody : List Stmt) (e : RExpr) :
    let a' := { aT with outDest := none }
    let m₁ := mT.freeAll []
    Step LS EnvSpec.any log
        (.stmt .break (.stmtExpr [] v sbody e (.tmps [1] .discard) ((Cont.loopWhile cnd body (.endBlock [] .stop)).addBase 1))
          a' [] mT)
        none (.stmt .null kT a' [] m₁) ∧
    (m₁.blocks 1).map (·.alive) = some true ∧
    Step LS EnvSpec.any log (.stmt .null kT a' [] m₁) none (.stmt .null .stop a' [] (m₁.freeAll [1])) ∧
    Step LS EnvSpec.any log (.stmt .null .stop a' [] (m₁.freeAll [1])) none (.ret .void .stop a' [] (m₁.freeAll [1])) ∧
    ((m₁.freeAll [1]).blocks 1).map (·.died) = some (some mT.clock) ∧
    (m₁.freeAll [1]).clock = mT.clock + 1 :=
  ⟨.breakS rfl, rfl, .nullEnd, .nullStop, rfl, rfl⟩

/-! ### The temporary is shared, not exposed (PR C2-ext) -/

/-- **No block is a candidate at the temporary's addresses**: the
temporary is not exposed, and `s` is a function. -/
theorem no_cand (v : Nat) (b : BlockId) (blk : Block) (a : Nat) : ¬ Mem.Cand mT v b blk a := by
  rintro ⟨hb, -, hobj, hex, -⟩
  simp only [mT, mem] at hb
  split at hb
  · cases hb; simp [sBlk, Block.isObject] at hobj
  · split at hb
    · cases hb; simp [tmpBlk] at hex
    · cases hb

/-- **An integer equal to the temporary's address converts to a pointer
with no provenance** (`Mem.IntToPtr.none`), and to no other: in
`p = (g(), (unsigned char *)a)`, with `a` the address, `p` designates
no object. -/
theorem cast_addr_only (p : Ptr) (h : Mem.IntToPtr mT 4096 p) : p = .addr 4096 := by
  cases h with
  | none => rfl
  | one hc _ => exact absurd hc (no_cand _ _ _ _)
  | two _ hc _ _ _ => exact absurd hc (no_cand _ _ _ _)

/-- **Such a pointer is true, also after the full expression has
ended**: the truth value of `.addr 4096` in the memory after
`Step.tmpsEnd` freed the temporary (`ret_then_end`) is `true`, the
value `!p` negates to 0. The test evaluates `truth` on the pointer
directly, not the `!` redex. -/
theorem not_p_zero : truth (mR.popView.freeAll [1]) (.ptr (.addr 4096)) = some true := rfl

/-- **A pointer the environment passes with that address has no
provenance either**: a callback's pointer argument, or its result
destination, decoded from the INTEGER bits 4096 (`OfAbi.ptr`). -/
theorem callback_ptr_addr_only {T : Target} {cs : Array Composite} {es : Array EnumInfo} {q : QualType} {m' : Mem}
    {p : Ptr} (hq : ∀ f, q.ty ≠ .function f) (h : OfAbi T cs es mT (.pointer q) (.mk 64 4096) m' (.ptr p)) :
    p = .addr 4096 := by
  cases h with
  | ptr _ hi => exact cast_addr_only _ hi
  | funPtr hf _ => exact absurd hf (hq _)

/-- **Before the return the environment reads and writes the temporary**:
in the memory the call waits in, byte 0 is shared storage
(`Mem.SharedAt`) the environment may write (`Block.EnvWritable`), so a
read and then a write of it are operations of the environment
(`Mem.EnvOps`), as in a response that writes the result. -/
theorem env_rw_before_return (A : Nat → Prop) :
    ∃ m', mT.EnvOps A [.read 4096 0, .write 4096 1] m' :=
  ⟨_, .read ⟨1, tmpBlk, 4096, mT, ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩,
      .other (fun _ _ h => by cases h) .nil, .inr rfl,
      .done fun b blk _ hb => by
        simp only [mT, mem] at hb
        split at hb
        · cases hb; rfl
        · split at hb
          · cases hb; rfl
          · cases hb⟩
    (.write (b := 1) (blk := tmpBlk) (base := 4096) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
      ⟨⟨rfl, fun _ _ _ _ _ h => h⟩, rfl⟩ .nil)⟩

/-- **After the return the environment still reads the temporary**, as
during a later call out or callback in the same full expression: in the
memory `Step.extRet` resumes with (`ret_then_end`), byte 0 is still
shared storage, so a read of it is an operation of the environment. -/
theorem env_read_after_return (A : Nat → Prop) : ∃ m', mR.popView.EnvOps A [.read 4096 0] m' :=
  ⟨_, .read ⟨1, tmpBlkR, 4096, mR.popView, ⟨mR_blocks 1, rfl, rfl, rfl, rfl, by decide, by decide⟩,
      .other (fun _ _ h => by cases h) .nil, .inr rfl,
      .done fun b blk _ hb => by
        simp only [Mem.popView, mR_blocks] at hb
        split at hb
        · cases hb; rfl
        · split at hb
          · cases hb; rfl
          · cases hb⟩ .nil⟩

/-- In a memory with `mR`'s blocks, no shared byte at 4096 may be written
by the environment: the only one is the marked temporary's. -/
theorem write_4096_bad {A : Nat → Prop} {m : Mem} (hm : m.blocks = mR.blocks) (v : BitVec 8) :
    Mem.EnvBadOps A m [.write 4096 v] := by
  refine .writeBad ?_
  rintro b blk base ⟨hb, -, -, -, hadd, hle, hlt⟩ ⟨-, hw⟩
  rw [hm, mR_blocks] at hb
  split at hb
  · cases hb; simp [sBlk] at hadd; subst hadd; simp [sBlk] at hlt
  · split at hb
    · cases hb; simp [tmpBlkR] at hw
    · cases hb

/-- **After the return the environment may not write the temporary**
(Quake Q5 PR C2, F2): the return step (`Step.extRet`, taken here on its own so that a
mutant of its result memory is caught in this theorem) resumes with a memory in which a write of byte 0 is the
environment's violation (`Mem.EnvBadOps.writeBad`: `Block.envNoWrite`),
though the byte is still shared (`env_read_after_return`). -/
theorem write_after_return_bad (A : Nat → Prop) (hbr : ¬ RetBreach log mT) :
    ∃ M, Step LS EnvSpec.any log (.wait [.pending "g" [] [] tTy (.hole []) (.tmps [1] .discard) kT aT] mT)
        (some (.extRet (some (.mk 64 4096)) []))
        (.expr resT (.tmps [1] .discard) kT { aT with outDest := none } [] M) ∧
      Mem.EnvBadOps A M [.write 4096 1] :=
  ⟨_, .extRet trivial .nil extRetVal_reads .here hbr, write_4096_bad rfl 1⟩

/-- **A store of the units' to the temporary after the return is
unaffected** (`Block.envNoWrite` is read only by the environment's write
rules): in the resumed memory, a 24-byte store to the temporary's start
(`Mem.StoreAgg`, as a structure assignment's) has its premises. The
units have no pointer to the temporary (`call_out_mem_unexposed`); this
pins the store rule alone. -/
theorem store_after_return :
    ∃ m', mR.popView.StoreAgg 24 8 (.blk 1 0 .whole) (List.replicate 24 (.int 0)) 1 0 m' :=
  ⟨_, .mk (.blk (mR_blocks 1) rfl rfl (by decide) (SemTestsVarargs.aligned_of (mR_blocks 1) (by decide) (by decide)))
    (mR_blocks 1) ⟨rfl, fun _ _ _ _ _ h => h⟩ rfl⟩

/-- **And after the end of the full expression it is inaccessible**: in
the memory after `Step.tmpsEnd` (`ret_then_end`), no shared live block
holds address 4096, so a read of it is the environment's violation
(`Mem.EnvBadOps.readBad`). -/
theorem env_read_after_end_bad (A : Nat → Prop) :
    Mem.EnvBadOps A (mR.popView.freeAll [1]) [.read 4096 0] := by
  refine .readBad ?_
  rintro b blk base ⟨hb, hal, -, -, hadd, hle, hlt⟩
  by_cases h1 : b = 1
  · subst h1
    simp [Mem.freeAll, Mem.free, Mem.update, Mem.popView, mR_blocks] at hb
    subst hb; simp at hal
  · by_cases h0 : b = 0
    · subst h0
      simp [Mem.freeAll, Mem.free, Mem.update, Mem.popView, mR_blocks] at hb
      subst hb; simp [sBlk] at hadd; subst hadd; simp [sBlk] at hlt
    · simp [Mem.freeAll, Mem.free, Mem.update, Mem.popView, mR_blocks, h1, h0] at hb

/-! ### The hidden argument is the temporary's address (PR C2-low, C2-ext r2 P3 1) -/

/-- A revealed block's address is the one `Mem.Reveal` gives. -/
theorem reveal_addr {m m' : Mem} {b : BlockId} {a : Nat} {blk : Block} (hr : m.Reveal b m' a)
    (hb : m'.blocks b = some blk) : blk.addr = some a := by
  cases hr with
  | known hb' _ ha => rw [hb] at hb'; cases hb'; exact ha
  | fresh hb' _ _ _ => simp [Mem.update] at hb; rw [← hb]

/-- **The first argument of a call out with a result in memory is the
temporary's address, as INTEGER 64 bits, in the event and in the pending
frame alike** (psABI §3.2.3): the block the pending activation keeps
(`Act.outDest`) is placed at `a₀` in the memory the call waits in, and
both argument lists start with `.mk 64 a₀`. -/
theorem call_out_mem_arg {E : EnvSpec} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    {l : Option Event} {sym : String} {abis : List AbiVal} {hist : List Event} {rt : QualType} {e' : RExpr}
    {c' : ExprCont} {k' : Cont} {a' : Act} {stk' : List Frame} {m' : Mem} (ha : a.unit = 0) (hrt : rt.ty = .composite 0)
    (hs : CallStep LS E log e c k a stk m l (.wait (.pending sym abis hist rt e' c' k' a' :: stk') m')) :
    ∃ bt a₀ rest sp blk, a'.outDest = some (.blk bt 0 .whole) ∧ abis = .mk 64 (BitVec.ofNat 64 a₀) :: rest ∧
      l = some (.extCall sym abis sp) ∧ m'.blocks bt = some blk ∧ blk.addr = some a₀ := by
  cases hs with
  | external _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
    rw [ha, hrt] at hr; exact absurd hr (by decide)
  | @externalMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ blkT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal hr hbt =>
    exact ⟨_, _, _, _, { blkT with shared := true }, rfl, rfl, rfl,
      by simp [Mem.update, Mem.recordExt, Mem.pushView], reveal_addr (blk := blkT) hr hbt⟩

/-! ### The result is the bytes the environment wrote (C2-ext r2 P3 2) -/

/-- The temporary after the environment wrote `0xAB` into its first byte. -/
def wBlk : Block := Mem.setBytes tmpBlk 0 [.int 0xAB]

/-- `s` and the written temporary. -/
def mW : Mem := mT.update 1 wBlk

/-- The result `extRet` gives the full expression: the written bytes. -/
def resW : RExpr := .val (.agg (Mem.getBytes wBlk 0 24)) (Footprint.settleCall [])

theorem wBlk_head : (Mem.getBytes wBlk 0 24).head? = some (.int 0xAB) := rfl

/-- The response's write of `0xAB` to the temporary's first byte is an
operation of the environment's. -/
theorem env_write_AB (A : Nat → Prop) : mT.EnvOps A [.write 4096 0xAB] mW :=
  .write (b := 1) (blk := tmpBlk) (base := 4096) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
    ⟨⟨rfl, fun _ _ _ _ _ h => h⟩, rfl⟩ .nil

theorem tmpW_resolve : Mem.Resolve mW (mW.norm (.blk 1 0 .whole)) 24 8 1 0 :=
  .blk rfl rfl rfl (by decide) (SemTestsVarargs.aligned_of rfl (by decide) (by decide))

/-- **Any INTEGER bits are a memory return's shape, and the result is
read from the temporary, not from them**: with bits other than the
temporary's address, the result is the same written bytes. -/
theorem extRetVal_bits (w : BitVec 64) :
    ExtRetVal LS mW aT tTy (some (.mk 64 w)) mW (.agg (Mem.getBytes wBlk 0 24)) := by
  unfold ExtRetVal
  split
  case isFalse hc => exact absurd rfl hc
  exact ⟨⟨_, rfl⟩, _, 24, 8, 1, 0, _, rfl, rfl, rfl, .mk tmpW_resolve rfl, rfl⟩

/-- **A response that writes `0xAB` into the temporary returns an
aggregate whose first byte is `0xAB`** (psABI §3.2.3: the callee stores
the result in the caller's storage): `Step.extRet` applies the write,
then reads the result from the written temporary. -/
theorem ret_writes :
    Step LS EnvSpec.any [] (.wait [.pending "g" [] [] tTy (.hole []) (.tmps [1] .discard) kT aT] mT)
        (some (.extRet (some (.mk 64 4096)) [.write 4096 0xAB]))
        (.expr resW (.tmps [1] .discard) kT { aT with outDest := none } [] (mW.endEnvWrite aT.outDest).popView) :=
  .extRet trivial (env_write_AB _) (extRetVal_bits 4096) .here (RetBreach.nil _)

/-- **A later environment write to the temporary is the environment's
violation, and the result is the value copied out at the return**
(Quake Q5 PR C2, F2): in the memory `ret_writes` resumes with, a write of
`0xCD` to the temporary's first byte (as during a later call out in the
same full expression) breaks the environment's contract
(`Mem.EnvBadOps.writeBad`: `Block.envNoWrite`), and the result is the
value read at the return, whose first byte is `0xAB`. -/
theorem later_write_bad (A : Nat → Prop) :
    Mem.EnvBadOps A (mW.endEnvWrite aT.outDest).popView [.write 4096 0xCD] ∧
      resW = .val (.agg (Mem.getBytes wBlk 0 24)) (Footprint.settleCall []) ∧
      (Mem.getBytes wBlk 0 24).head? = some (.int 0xAB) := by
  refine ⟨.writeBad ?_, rfl, rfl⟩
  rintro b blk base ⟨hb, -, -, -, hadd, hle, hlt⟩ ⟨-, hw⟩
  by_cases h1 : b = 1
  · subst h1
    simp only [Mem.popView, Mem.endEnvWrite, aT, mW, Mem.update, ↓reduceIte, Option.map_some,
      Option.some.injEq] at hb
    subst hb; simp at hw
  · by_cases h0 : b = 0
    · subst h0
      simp [Mem.popView, Mem.endEnvWrite, aT, mW, Mem.update, mT, mem] at hb
      subst hb; simp [sBlk] at hadd; subst hadd; simp [sBlk] at hlt
    · simp [Mem.popView, Mem.endEnvWrite, aT, mW, Mem.update, mT, mem, h0, h1] at hb

/-! ### Two temporaries, and an abandoned one (C2-ext r2 P3 3) -/

/-- **A call appends its temporary to those of the full expression and
of the caller's base**: from a full expression with no temporary in a
block with an empty base, the first call records `[bt]` in both; from
one with block 1 already recorded (`kT`), a second records `[1, bt]`. -/
theorem first_call_tmps {E : EnvSpec} {e : RExpr} {a : Act} {stk : List Frame} {m : Mem} {l : Option Event}
    {sym : String} {abis : List AbiVal} {hist : List Event} {rt : QualType} {e' : RExpr} {c' : ExprCont} {k' : Cont}
    {a' : Act} {stk' : List Frame} {m' : Mem} (ha : a.unit = 0) (hrt : rt.ty = .composite 0)
    (hs : CallStep LS E log e .discard (.endBlock [] .stop) a stk m l
      (.wait (.pending sym abis hist rt e' c' k' a' :: stk') m')) :
    ∃ bt, a'.outDest = some (.blk bt 0 .whole) ∧ c' = .tmps [bt] .discard ∧ k' = .endBlock [bt] .stop := by
  obtain ⟨bt, h1, rfl, rfl⟩ := call_out_mem_tmps log ha hrt hs
  exact ⟨bt, h1, rfl, rfl⟩

theorem second_call_tmps {E : EnvSpec} {e : RExpr} {a : Act} {stk : List Frame} {m : Mem} {l : Option Event}
    {sym : String} {abis : List AbiVal} {hist : List Event} {rt : QualType} {e' : RExpr} {c' : ExprCont} {k' : Cont}
    {a' : Act} {stk' : List Frame} {m' : Mem} (ha : a.unit = 0) (hrt : rt.ty = .composite 0)
    (hs : CallStep LS E log e (.tmps [1] .discard) kT a stk m l
      (.wait (.pending sym abis hist rt e' c' k' a' :: stk') m')) :
    ∃ bt, a'.outDest = some (.blk bt 0 .whole) ∧ c' = .tmps [1, bt] .discard ∧ k' = .endBlock [1, bt] .stop := by
  obtain ⟨bt, h1, rfl, rfl⟩ := call_out_mem_tmps log ha hrt hs
  exact ⟨bt, h1, rfl, rfl⟩

/-- A second temporary, at 4120, just after the first. -/
def tmpBlk₂ : Block := { tmpBlk with addr := some 4120 }

/-- `s` and both temporaries; the clock at 1. -/
def mT2 : Mem :=
  { mem fun b => if b = 0 then some sBlk else if b = 1 then some tmpBlk else if b = 2 then some tmpBlk₂ else none with
    next := 3 }

/-- **The end of a full expression with two temporaries frees both, once
each, in the order recorded**: `Step.tmpsEnd` on `[1, 2]` kills block 1
at clock 1 and block 2 at clock 2 and drops both from the caller's base;
the value is discarded, and the end of the block and of the activation
free nothing more (the clock stays at 3). -/
theorem two_tmps_end :
    let a' := { aT with outDest := none }
    let m₁ := mT2.freeAll [1, 2]
    Step LS EnvSpec.any log (.expr resT (.tmps [1, 2] .discard) (.endBlock [1, 2] .stop) a' [] mT2) none
        (.expr resT .discard (.endBlock [] .stop) a' [] m₁) ∧
    (m₁.blocks 1).map (·.died) = some (some 1) ∧ (m₁.blocks 2).map (·.died) = some (some 2) ∧ m₁.clock = 3 ∧
    Step LS EnvSpec.any log (.expr resT .discard (.endBlock [] .stop) a' [] m₁) none
        (.stmt .null (.endBlock [] .stop) a' [] m₁) ∧
    Step LS EnvSpec.any log (.stmt .null (.endBlock [] .stop) a' [] m₁) none (.stmt .null .stop a' [] m₁) ∧
    Step LS EnvSpec.any log (.stmt .null .stop a' [] m₁) none (.ret .void .stop a' [] m₁) :=
  ⟨.tmpsEnd rfl, rfl, rfl, rfl, .discardV, .nullEnd, .nullStop⟩

/-- **A temporary a jump abandoned outlives a later full expression that
completes, and the activation's exit frees it once**: a `break` out of a
statement expression abandons the full expression holding block 1
(which stays alive, in the outermost block's base); the next statement's
full expression, whose call recorded block 2 in an empty list of its own
temporaries (`call_out_mem_tmps`, with block 1 still in the base), ends
normally, and `Step.tmpsEnd` frees block 2 only, at clock 1, keeping
block 1 in the base; the end of the outermost block then frees block 1,
at clock 2, and the activation returns with the clock at 3. -/
theorem abandon_then_complete (cnd : Ast.Expr) (body s₂ : Stmt) (v : Option Ast.Expr) (sbody : List Stmt)
    (e : RExpr) :
    let a' := { aT with outDest := none }
    let m₁ := mT2.freeAll [2]
    let m₂ := m₁.freeAll [1]
    Step LS EnvSpec.any log
        (.stmt .break (.stmtExpr [] v sbody e (.tmps [1] .discard)
          ((Cont.loopWhile cnd body (.seq [s₂] (.endBlock [] .stop))).addBase 1)) a' [] mT)
        none (.stmt .null (.seq [s₂] (.endBlock [1] .stop)) a' [] (mT.freeAll [])) ∧
    ((mT.freeAll []).blocks 1).map (·.alive) = some true ∧
    Step LS EnvSpec.any log (.expr resT (.tmps [2] .discard) (.seq [] (.endBlock [1, 2] .stop)) a' [] mT2) none
        (.expr resT .discard (.seq [] (.endBlock [1] .stop)) a' [] m₁) ∧
    (m₁.blocks 2).map (·.died) = some (some 1) ∧ (m₁.blocks 1).map (·.alive) = some true ∧
    Step LS EnvSpec.any log (.expr resT .discard (.seq [] (.endBlock [1] .stop)) a' [] m₁) none
        (.stmt .null (.seq [] (.endBlock [1] .stop)) a' [] m₁) ∧
    Step LS EnvSpec.any log (.stmt .null (.seq [] (.endBlock [1] .stop)) a' [] m₁) none
        (.stmt .null (.endBlock [1] .stop) a' [] m₁) ∧
    Step LS EnvSpec.any log (.stmt .null (.endBlock [1] .stop) a' [] m₁) none (.stmt .null .stop a' [] m₂) ∧
    (m₂.blocks 1).map (·.died) = some (some 2) ∧ (m₂.blocks 2).map (·.died) = some (some 1) ∧ m₂.clock = 3 ∧
    Step LS EnvSpec.any log (.stmt .null .stop a' [] m₂) none (.ret .void .stop a' [] m₂) :=
  ⟨.breakS rfl, rfl, .tmpsEnd rfl, rfl, rfl, .discardV, .nullSeqEnd, .nullEnd, rfl, rfl, rfl, .nullStop⟩

/-! ### Conversions of the temporary's address (C2-ext r2 P3 4) -/

/-- The resumed activation, as a context for a redex. -/
def ctxT : Ctx := ⟨LS, { aT with outDest := none }⟩

def ucPtr : CType := .pointer (.mk (.int .uchar) {} none)

/-- The operand of a conversion, of type `long` (only its type matters). -/
def rvL : Ast.Expr := .mk (.var (.local "a")) intTyL .rvalue default

/-- **The cast `(unsigned char *)a` of an integer equal to the
temporary's address, after the return, is that address with no
provenance** (C17 6.3.2.3p5, implementation-defined; `Conv.intToPtr`,
`Mem.IntToPtr.none`: no exposed object there). -/
theorem cast_4096 :
    Red ctxT (.op (.conv .intToPointer rvL true false []) (.mk ucPtr {} none) [.val (.int 4096) []]) mT.popView
      (.val (.ptr (.addr (BitVec.ofInt 64 4096))) []) mT.popView.bumpAmb :=
  .conv (.intToPtr rfl (fun _ h => by cases h) (.none fun b blk a h => no_cand _ b blk a h))

/-- **`!p` of that pointer is 0** (C17 6.5.3.3p5, `Red.logNot`), before
and after the end of the full expression frees the temporary: the
pointer `.addr 4096` is nonzero, so not null (`.addr 0` would be). -/
theorem not_redex (e : Ast.Expr) :
    Red ctxT (.op (.logNot e) (.mk (.int .int) {} none) [.val (.ptr (.addr (BitVec.ofInt 64 4096))) []]) mT.popView
        (.val (.int 0) []) mT.popView ∧
    Red ctxT (.op (.logNot e) (.mk (.int .int) {} none) [.val (.ptr (.addr (BitVec.ofInt 64 4096))) []])
        (mT.popView.freeAll [1]) (.val (.int 0) []) (mT.popView.freeAll [1]) :=
  ⟨.logNot (t := true) rfl, .logNot (t := true) rfl⟩

/-- An exposed live object just below the temporary, `[4088, 4096)`. -/
def adjBlk : Block :=
  { size := 8, align := 8, contents := fun _ => .undef, alive := true, addr := some 4088, exposed := true, born := 0,
    died := none, shared := false, kind := .object true, owner := .unit, ty := .unknown }

/-- `s`, the temporary and the adjacent object. -/
def mAdj : Mem :=
  { mem fun b => if b = 0 then some sBlk else if b = 1 then some tmpBlk else if b = 2 then some adjBlk else none with
    next := 3 }

/-- At the temporary's address, the only candidate is the adjacent
object, whose end it is. -/
theorem adj_cand {b : BlockId} {blk : Block} {a : Nat} (h : Mem.Cand mAdj 4096 b blk a) :
    b = 2 ∧ blk = adjBlk ∧ a = 4088 := by
  obtain ⟨hb, -, hobj, hex, ha, -⟩ := h
  simp only [mAdj, mem] at hb
  split at hb
  · cases hb; simp [sBlk, Block.isObject] at hobj
  · split at hb
    · cases hb; simp [tmpBlk] at hex
    · split at hb
      · cases hb; simp [adjBlk] at ha; exact ⟨‹_›, rfl, ha.symm⟩
      · cases hb

theorem adj_cand_4096 : Mem.Cand mAdj 4096 2 adjBlk 4088 := ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

/-- **Beside an adjacent exposed object, the integer converts to that
object's one-past pointer** (`Mem.IntToPtr.one`: the one exposed
candidate; the conversion is implementation-defined, C17 6.3.2.3p5), and
to no other pointer: never to one with the temporary's provenance (C17
6.5.9p6: a pointer one past an object may compare equal to a pointer to
another object that follows it). -/
theorem adj_intToPtr : Mem.IntToPtr mAdj 4096 (.blk 2 8 .whole) :=
  .one (b := 2) (blk := adjBlk) (a := 4088) adj_cand_4096 fun _ _ _ h => (adj_cand h).1

theorem adj_intToPtr_only {p : Ptr} (h : Mem.IntToPtr mAdj 4096 p) : p = .blk 2 8 .whole := by
  cases h with
  | none hn => exact absurd adj_cand_4096 (hn _ _ _)
  | one hc _ => obtain ⟨rfl, rfl, rfl⟩ := adj_cand hc; rfl
  | two hne h₁ h₂ _ _ => exact absurd ((adj_cand h₁).1.trans (adj_cand h₂).1.symm) hne

/-- **The one-past pointer designates no destination of positive size**
(C17 6.5.6p8: it may not be dereferenced). -/
theorem onePast_no_resolve {m₀ : Mem} {n al : Nat} {b : BlockId} {off : Nat} (hm : m₀.blocks 2 = some adjBlk)
    (hn : 0 < n) : ¬ Mem.Resolve m₀ (m₀.norm (.blk 2 8 .whole)) n al b off := by
  intro h
  cases h with
  | blk hb _ _ hle _ => rw [hm] at hb; cases hb; simp [adjBlk] at hle; omega

/-- **So a call in whose hidden result argument is 4096 beside the
adjacent object has no decoded arguments** (`InArgs.mem`): the
destination would be the adjacent object's one-past pointer, which
designates no 24 bytes, so `InArgs` fails in `mAdj`; a call in of the
right shapes with that memory after its operations is then the
environment's violation (`EnvViolation`). -/
theorem adj_no_inArgs {d : FunctionDecl} {body : FunctionBody} {args : List AbiVal} {m₂ : Mem} {vs : List Val}
    {p : Option Ptr} (hd : d.type.ret = tTy) :
    ¬ InArgs LS mAdj 0 d body (.mk 64 4096 :: args) m₂ vs p := by
  intro h
  cases h with
  | scalar hr => rw [hd] at hr; exact absurd hr (by decide)
  | mem _ ho hn _ hres hb =>
    rw [hd] at hn
    cases ho with
    | ptr _ hi =>
      cases adj_intToPtr_only hi
      have hn' : objSize LS.target (LS.comps 0) (LS.enums 0) tTy.ty = some 24 := by decide
      rw [hn'] at hn; cases hn
      exact onePast_no_resolve rfl (by decide) hres
    | funPtr hf _ => rw [hd] at hf; cases hf

/-! ### A later call's contract sees the temporary (C2-ext r2 P3 5) -/

/-- The temporary as the environment sees it (`Mem.shBlock?`). -/
def tmpSh : ShBlock := ⟨4096, 24, tmpBlk.shKind⟩

/-- `void h(void)`'s contract: its precondition needs the temporary of
the earlier call `g()` in the shared view; it allows every response. -/
def cH : Contract where
  pre _ _ _ V := V.blocks tmpSh
  allowed _ _ _ _ _ _ _ := True

def EH : EnvSpec := { contract := fun _ => cH }

def voidTy : QualType := .mk .void {} none

/-- The pending call `h()` in `(g(), h())`, `g`'s temporary block 1. -/
def pH (hist : List Event) : Frame := .pending "h" [] hist voidTy (.hole []) (.tmps [1] .discard) kT { aT with outDest := none }

/-- **The temporary of `g()` is in the view `h`'s precondition is judged
in** (`Mem.sharedView` of the memory after `g` returned), so `h`'s call
is not undefined for lack of it ... -/
theorem pre_sees_tmp (std : Std) (log : List Event) : (EH.contract "h").pre std log [] mR.popView.sharedView :=
  ⟨1, rfl⟩

/-- **A response of `h` writing `g()`'s temporary is the environment's
violation** (Quake Q5 PR C2, F2): in the memory `h`'s call waits in
after `g` returned (`mR`, with `h`'s view pushed), a write of `0xAB` to
the temporary's first byte breaks the environment's contract
(`Step.envBad`, `Mem.EnvBadOps.writeBad`: `Block.envNoWrite`), whatever
`h`'s contract allows, though `h`'s precondition sees the temporary
(`pre_sees_tmp`). -/
theorem h_write_bad : Step LS EH [] (.wait [pH []] mR.pushView) (some (.envStep [.write 4096 0xAB])) .envWrong :=
  .envBad (.inl (write_4096_bad (m := mR.pushView) rfl _))

/-- **After the end of the full expression the temporary is gone from
the live view** (`Mem.sharedView`), so a later call whose precondition
needs it is undefined (`Step.callPreUB`). -/
theorem tmp_gone_after_end (std : Std) (log : List Event) :
    ¬ (EH.contract "h").pre std log [] (mR.popView.freeAll [1]).sharedView := by
  rintro ⟨b, hb⟩
  by_cases h1 : b = 1
  · subst h1; simp [Mem.freeAll, Mem.free, Mem.update, Mem.popView, mR_blocks, Mem.shBlock?] at hb
  · by_cases h0 : b = 0
    · subst h0
      simp [Mem.freeAll, Mem.free, Mem.update, Mem.popView, mR_blocks, Mem.shBlock?, sBlk, tmpSh] at hb
    · simp [Mem.freeAll, Mem.free, Mem.update, Mem.popView, mR_blocks, Mem.shBlock?, h1, h0] at hb

/-! ### Exhaustion from a retained temporary (C2-ext r2 P3 6) -/

/-- A live, unexposed, unshared object of `n` bytes at `a`. -/
def wallAt (a n : Nat) : Block :=
  { size := n, align := 1, contents := fun _ => .undef, alive := true, addr := some a, exposed := false, born := 0,
    died := none, shared := false, kind := .object true, owner := .unit, ty := .unknown }

/-- The external function `g`'s block (`LN`'s `_Noreturn struct t g(void)`,
which the environment defines), at 64. -/
def gBlk : Block := { sBlk with kind := .function none "g" }

/-- The address space below the bound with one hole of 24 bytes left, at
`[4096, 4120)`: `g` at 64, and objects filling `[8, 64)`, `[65, 4096)`
and `[4120, addrBound)` (`[1, 8)` is too small for anything of 8 bytes). -/
def mPre : Mem :=
  { mem fun b => if b = 0 then some gBlk else if b = 1 then some (wallAt 8 56) else
      if b = 2 then some (wallAt 65 4031) else if b = 3 then some (wallAt 4120 (Mem.addrBound - 4120)) else none with
    next := 4 }

/-- The first call's temporary, block 4, as `CallStep.externalMem`
allocates it in `mPre` (born at clock 1). -/
def mA : Mem := (mPre.alloc 24 8 .untyped (.object true) .unit false).1

/-- The placement putting every block of `mPre` where it is, and the
temporaries, blocks 4 and 5, at 4096. -/
def plX (b : BlockId) : Nat :=
  if b = 0 then 64 else if b = 1 then 8 else if b = 2 then 65 else if b = 3 then 4120 else 4096

theorem mA_placement : Mem.Placement mA plX := by
  refine Mem.placement_of_bounded ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by
    simp [mA, mPre, mem, Mem.alloc, Mem.update] at hc⟩ fun b blk hb => ?_
  · rcases b with _ | _ | _ | _ | _ | b <;> simp [mA, mPre, mem, Mem.alloc, Mem.update] at hb <;> subst hb <;>
      simp [plX, gBlk, sBlk, wallAt, Block.Fits, Mem.addrBound]
  · rcases b with _ | _ | _ | _ | _ | b <;> simp [mA, mPre, mem, Mem.alloc, Mem.update] at hb <;> subst hb <;>
      rcases b' with _ | _ | _ | _ | _ | b' <;> simp [mA, mPre, mem, Mem.alloc, Mem.update] at hb' <;> subst hb' <;>
      simp_all [plX, gBlk, sBlk, wallAt, Mem.addrBound]
  · rcases b with _ | _ | _ | _ | _ | b <;> simp [mA, mPre, mem, Mem.alloc, Mem.update] at hb <;> subst hb <;>
      simp [plX, gBlk, sBlk, wallAt, Mem.addrBound]

/-- **The first call's temporary fills the last hole**: its block is
placed at 4096 (`Mem.Reveal.fresh`). -/
theorem first_fills : ∃ blk, mA.blocks 4 = some blk ∧ mA.Reveal 4 (mA.update 4 { blk with addr := some 4096 }) 4096 := by
  refine ⟨_, rfl, .fresh rfl rfl rfl ⟨by decide, by decide, by simp [Mem.addrBound], ?_, plX, mA_placement, rfl⟩⟩
  intro b' blk' a' hne hb' ha' _
  rcases b' with _ | _ | _ | _ | _ | b' <;> simp [mA, mPre, mem, Mem.alloc, Mem.update] at hb' hne <;> subst hb' <;>
    simp [gBlk, sBlk, wallAt] at ha' <;> subst ha' <;> simp [gBlk, sBlk, wallAt, Mem.addrBound]

/-- The first call's temporary as allocated: born at clock 1, not yet placed. -/
def tmpA : Block :=
  { size := 24, align := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 1,
    died := none, kind := .object true, owner := .unit, ty := .untyped, eff := fun _ => none, regLike := false }

theorem mA_tmp : mA.blocks 4 = some tmpA := rfl

/-- The memory after the first call returned: its temporary placed and
shared (as `CallStep.externalMem` leaves it), still alive. -/
def mFull : Mem := mA.update 4 { tmpA with addr := some 4096, shared := true }

theorem mFull_tmp : ∃ blk, mFull.blocks 4 = some blk ∧ blk.alive = true ∧ blk.addr = some 4096 ∧ blk.size = 24 :=
  ⟨_, rfl, rfl, rfl, rfl⟩

/-- **While the first temporary lives, no block of 8 bytes or more can be
placed** in a memory with `mFull`'s blocks. -/
theorem full_unplaceable {m : Mem} (hm : m.blocks = mFull.blocks) (hnx : 4 < m.next) {n : Nat} (hn : 8 ≤ n)
    (al : Nat) (t : DeclTy) :
    ¬ ∃ m₄ a₀, (m.alloc n al t (.object true) .unit false).1.Reveal (m.alloc n al t (.object true) .unit false).2 m₄ a₀ := by
  rintro ⟨m₄, a₀, hr⟩
  cases hr with
  | known hb' _ ha => simp [Mem.alloc, Mem.update] at hb'; subst hb'; simp at ha
  | fresh hb' _ _ hv =>
    simp only [Mem.alloc, Mem.update, ↓reduceIte, Option.some.injEq] at hb'
    subst hb'
    obtain ⟨-, hpos, hle, hdis, -⟩ := hv
    have hne : ∀ b, b ≤ 4 → b ≠ (m.alloc n al t (.object true) .unit false).2 := fun b hb => Nat.ne_of_lt (Nat.lt_of_le_of_lt hb hnx)
    have hb : ∀ b, b ≤ 4 → (m.alloc n al t (.object true) .unit false).1.blocks b = mFull.blocks b := by
      intro b hb; simp [Mem.alloc, Mem.update, hm, Nat.ne_of_lt (Nat.lt_of_le_of_lt hb hnx)]
    have e0 := hdis 0 gBlk 64 (hne 0 (by decide)) (by rw [hb 0 (by decide)]; rfl) rfl trivial
    have e1 := hdis 1 (wallAt 8 56) 8 (hne 1 (by decide)) (by rw [hb 1 (by decide)]; rfl) rfl trivial
    have e2 := hdis 2 (wallAt 65 4031) 65 (hne 2 (by decide)) (by rw [hb 2 (by decide)]; rfl) rfl trivial
    have e3 := hdis 3 (wallAt 4120 (Mem.addrBound - 4120)) 4120 (hne 3 (by decide)) (by rw [hb 3 (by decide)]; rfl) rfl
      trivial
    have e4 := hdis 4 { tmpA with addr := some 4096, shared := true } 4096 (hne 4 (by decide)) (by rw [hb 4 (by decide)]; rfl) rfl trivial
    simp [gBlk, sBlk, wallAt, tmpA, Mem.addrBound] at e0 e1 e2 e3 e4 hle
    omega

/-- The callee of the second call: `g`, the environment's function, live
in `mFull` (the preparation of a call keeps the callee's block). -/
theorem mFull_callee : mFull.blocks 0 = some gBlk ∧ gBlk.alive = true ∧ gBlk.kind = .function none "g" :=
  ⟨rfl, rfl, rfl⟩

/-- **So a second call out with a result in memory in the same full
expression is refused** (`CallStep.placeMemRefused`), its precondition
holding: the retained temporary filled the last hole. The call is one
to `g` in `LN` (`mFull_callee`); its premises are as `call_mem_refused`'s,
and the prepared memory has `mFull`'s blocks. -/
theorem second_mem_refused {E : EnvSpec} {e : RExpr} {a : Act} {stk : List Frame} {m : Mem}
    {fn args fty gen ty kids e' p vs fps b s blk sym h t knr m₁ abis m₂} {m₃ : Mem}
    (ha : a.unit = 0) (hrt : fty.ret.ty = .composite 0)
    (hp : Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e')
    (hv : valsOf kids = some (.ptr p :: vs, fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0 s) (hb : m.blocks b = some blk) (hal : blk.alive) (hk : blk.kind = .function none sym)
    (hx : ExtCallOK LN E m a.unit sym fty (args.toList.map (·.ty.ty)) vs h t knr)
    (hva : ¬ VarAggs t.params.length (args.toList.map (·.ty.ty)))
    (hpre : (E.contract sym).pre (LN.profile a.unit).std (Event.eraseLog (m₃.histView log))
      (m₃.argViewsAt LN.target (LN.comps a.unit) (LN.enums a.unit) (args.toList.map (·.ty.ty)) vs) m₃.sharedView)
    (hta : ToAbiList LN.target (LN.comps a.unit) (LN.enums a.unit) m ((args.toList.map (·.ty.ty)).zip vs) m₁ abis)
    (hl : abis.length = vs.length) (hcl : m₁.ExposeClosure vs m₂) (hrs : m₂.RevealShared m₃)
    (hm₃ : m₃.blocks = mFull.blocks) (hnx : 4 < m₃.next) :
    CallStep LN E log e (.tmps [4] .discard) (.endBlock [4] .stop) a stk m none .refused :=
  .placeMemRefused (n := 24) (al := 8) hp hv hnc hn hb hal hk hx (by rw [hrt]; rfl) hva hpre hta hl hcl hrs
    (by rw [ha, hrt]; rfl) (by rw [ha, hrt]; rfl) (by rw [ha, hrt]; rfl) rfl
    (full_unplaceable hm₃ hnx (by decide) _ _)

/-- The memory after the end of the full expression freed the first
temporary (at clock 2), with the second call's temporary, block 5,
allocated after (born at clock 3). -/
def mB : Mem := ((mFull.freeAll [4]).alloc 24 8 .untyped (.object true) .unit false).1

theorem mB_placement : Mem.Placement mB plX := by
  refine Mem.placement_of_bounded ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' ho ho' => ?_, fun c hc => by
    simp [mB, mFull, mA, mPre, mem, Mem.alloc, Mem.update, Mem.freeAll, Mem.free] at hc⟩ fun b blk hb => ?_
  · rcases b with _ | _ | _ | _ | _ | _ | b <;>
      simp [mB, mFull, mA, mPre, mem, Mem.alloc, Mem.update, Mem.freeAll, Mem.free] at hb <;> subst hb <;>
      simp [plX, gBlk, sBlk, wallAt, tmpA, Block.Fits, Mem.addrBound]
  · rcases b with _ | _ | _ | _ | _ | _ | b <;>
      simp [mB, mFull, mA, mPre, mem, Mem.alloc, Mem.update, Mem.freeAll, Mem.free] at hb <;> subst hb <;>
      rcases b' with _ | _ | _ | _ | _ | _ | b' <;>
      simp [mB, mFull, mA, mPre, mem, Mem.alloc, Mem.update, Mem.freeAll, Mem.free] at hb' <;> subst hb' <;>
      simp_all [plX, gBlk, sBlk, wallAt, tmpA, Mem.addrBound, Mem.lifetimesOverlap]
  · rcases b with _ | _ | _ | _ | _ | _ | b <;>
      simp [mB, mFull, mA, mPre, mem, Mem.alloc, Mem.update, Mem.freeAll, Mem.free] at hb <;> subst hb <;>
      simp [plX, gBlk, sBlk, wallAt, tmpA, Mem.addrBound]

/-- **Once the first temporary is freed, the same allocation can be
placed**, at the first's address (C17 6.2.4p2: its lifetime has ended,
`Mem.lifetimesOverlap`). -/
theorem after_free_places :
    ∃ blk, mB.blocks 5 = some blk ∧ mB.Reveal 5 (mB.update 5 { blk with addr := some 4096 }) 4096 := by
  refine ⟨_, rfl, .fresh rfl rfl rfl ⟨by decide, by decide, by simp [Mem.addrBound], ?_, plX, mB_placement, rfl⟩⟩
  intro b' blk' a' hne hb' ha' ho
  rcases b' with _ | _ | _ | _ | _ | _ | b' <;>
    simp [mB, mFull, mA, mPre, mem, Mem.alloc, Mem.update, Mem.freeAll, Mem.free] at hb' hne <;> subst hb' <;>
    simp [gBlk, sBlk, wallAt] at ha' <;> subst ha' <;> simp_all [gBlk, sBlk, wallAt, tmpA, Mem.addrBound, Mem.lifetimesOverlap, mFull, mA, mPre, mem,
      Mem.alloc, Mem.update, Mem.freeAll, Mem.free]

end VerifiedCC.C.SemTestsCallOutMem
