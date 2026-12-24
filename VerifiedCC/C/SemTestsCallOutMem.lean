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
  environment reads and writes it after the return
  (`env_rw_after_return`), and not after the end of the full expression
  (`env_read_after_end_bad`).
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
    ⟨rfl, fun _ _ _ _ _ h => h⟩ .nil⟩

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

/-- **The return leaves the temporary alive, and the end of the full
expression frees it**: from the pending call `g()` as a discarded full
expression with block 1 its temporary, `Step.extRet` resumes it with
block 1 still alive (C17 6.2.4p8: its lifetime has not ended), and
`Step.tmpsEnd` then frees block 1 and drops it from the caller's
base. -/
theorem ret_then_end (hbr : ¬ RetBreach log mT) :
    Step LS EnvSpec.any log (.wait [.pending "g" [] [] tTy (.hole []) (.tmps [1] .discard) kT aT] mT)
        (some (.extRet (some (.mk 64 4096)) []))
        (.expr resT (.tmps [1] .discard) kT { aT with outDest := none } [] mT.popView) ∧
    (mT.popView.blocks 1).map (·.alive) = some true ∧
    Step LS EnvSpec.any log (.expr resT (.tmps [1] .discard) kT { aT with outDest := none } [] mT.popView) none
        (.expr resT .discard (.endBlock [] .stop) { aT with outDest := none } [] (mT.popView.freeAll [1])) ∧
    ((mT.popView.freeAll [1]).blocks 1).map (·.alive) = some false :=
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
theorem not_p_zero : truth (mT.popView.freeAll [1]) (.ptr (.addr 4096)) = some true := rfl

/-- **A pointer the environment passes with that address has no
provenance either**: a callback's pointer argument, or its result
destination, decoded from the INTEGER bits 4096 (`OfAbi.ptr`). -/
theorem callback_ptr_addr_only {T : Target} {cs : Array Composite} {es : Array EnumInfo} {q : QualType} {m' : Mem}
    {p : Ptr} (hq : ∀ f, q.ty ≠ .function f) (h : OfAbi T cs es mT (.pointer q) (.mk 64 4096) m' (.ptr p)) :
    p = .addr 4096 := by
  cases h with
  | ptr _ hi => exact cast_addr_only _ hi
  | funPtr hf _ => exact absurd hf (hq _)

/-- **The environment reads and writes the temporary after the return**,
as during a later call out or callback in the same full expression: in
the memory `Step.extRet` resumes with (`ret_then_end`), byte 0 is shared
storage (`Mem.SharedAt`), so a read and then a write of it are
operations of the environment (`Mem.EnvOps`). -/
theorem env_rw_after_return (A : Nat → Prop) :
    ∃ m', mT.popView.EnvOps A [.read 4096 0, .write 4096 1] m' :=
  ⟨_, .read ⟨1, tmpBlk, 4096, mT.popView, ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩,
      .other (fun _ _ h => by cases h) .nil, .inr rfl,
      .done fun b blk _ hb => by
        simp only [Mem.popView, mT, mem] at hb
        split at hb
        · cases hb; rfl
        · split at hb
          · cases hb; rfl
          · cases hb⟩
    (.write (b := 1) (blk := tmpBlk) (base := 4096) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
      ⟨rfl, fun _ _ _ _ _ h => h⟩ .nil)⟩

/-- **And after the end of the full expression it is inaccessible**: in
the memory after `Step.tmpsEnd` (`ret_then_end`), no shared live block
holds address 4096, so a read of it is the environment's violation
(`Mem.EnvBadOps.readBad`). -/
theorem env_read_after_end_bad (A : Nat → Prop) :
    Mem.EnvBadOps A (mT.popView.freeAll [1]) [.read 4096 0] := by
  refine .readBad ?_
  rintro b blk base ⟨hb, hal, -, -, hadd, hle, hlt⟩
  by_cases h1 : b = 1
  · subst h1
    simp [Mem.freeAll, Mem.free, Mem.update, Mem.popView, mT, mem] at hb
    subst hb; simp at hal
  · by_cases h0 : b = 0
    · subst h0
      simp [Mem.freeAll, Mem.free, Mem.update, Mem.popView, mT, mem] at hb
      subst hb; simp [sBlk] at hadd; subst hadd; simp [sBlk] at hlt
    · simp [Mem.freeAll, Mem.free, Mem.update, Mem.popView, mT, mem, h1, h0] at hb

end VerifiedCC.C.SemTestsCallOutMem
