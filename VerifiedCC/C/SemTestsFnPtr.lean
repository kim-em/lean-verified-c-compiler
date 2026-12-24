/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# Regression tests of the C semantics: calls through function pointers (fn-ptr F3a)

These are tests of the individual rules (a call step, a decode, a
reduction), each from the state the rule starts in, not runs of whole
programs from the environment's write through the load and the call.

Since fn-ptr F3a the slice has function pointers, so a pointer the
environment supplies (stored in an object it shares with the units) to
a function the units neither refer to nor were given can be called. It
has no block: an address with empty provenance (`Ptr.addr`), which
`Mem.norm` leaves as it is. Every call step resolves its callee to the
start of a block (`CallStep`: `m.norm p = .blk b 0 .whole`), so such a call
has none, and it is undefined (`Step.callUB`; docs/C-SEMANTICS.md,
`c17-151`, *A call to an anonymous function of the environment*, not
yet kept out until milestone 14's callback registration, #236):

* `callStep_blk`: every call step's callee is the start of a block;
* `anon_call_ub`: a call through `.addr a`, its operands evaluated, has
  no call step;
* `anon_call_wrong`: so it goes `wrong` (`Step.callUB` fires), which
  removing that rule, strengthening its guard so that it cannot fire or
  sending it elsewhere would break.

A function pointer rebuilt from bytes that are not its eight intact
fragments in order, for instance after `__builtin_memcpy` writes one
byte of its representation with the value it already had, is, when
every byte is determinate (else `mixed`, `Mem.Decode.fnIndet`), the
integer-to-pointer conversion of the address they spell
(`Mem.Decode.fnInts`, `Mem.IntToFunPtr`). Its fragments are revealed,
not exposed, so where no function block is exposed it has empty
provenance, and a call through it goes `wrong` by `anon_call_wrong`
(docs/C-SEMANTICS.md, `c17-152`, *Less defined than C17*, not yet kept
out; the object-pointer case is TS 6010's, `Mem.Decode.ptrInts`):

* `rebuilt_unexposed`: so decoded, with no function block exposed, the
  pointer is an address with empty provenance;
* `overwrite_not_whole`: seven fragments of a pointer and one integer
  byte, as the memcpy witness leaves them, are not one pointer's
  fragments in order;
* `witness_load` and `witness_call`: concretely, in a memory whose `f`
  is live at `0x1000` and unexposed, those bytes load as `.addr 0x1000`,
  and `p(43)` (any argument) through it goes `wrong`.

These are rule-level tests of that memory state, `f` unexposed at the
decode: fn-ptr F5's exposure rule for function pointers (#754) may make
the C witness defined by exposing `f` earlier while `rebuilt_unexposed`
still holds of deliberately unexposed memory, so a test of that repair
needs the overwrite, or the state it reaches, in its premise.

c17-155 (docs/C-SEMANTICS.md, #839), a function pointer holding an
indeterminate byte. Since #839 the lvalue read of such bytes in a block
that is not `register`-like picks (`Mem.LoadV.wide`; `Chunk.fnPtr` is
wide) and reads a pointer value (VerifiedCC/C/SemTestsPtrIndet.lean,
`loadV_not_mixed`), so these tests are of the raw decode and of a
`mixed` value, which a `register`-like block's read still gives:

* `indet_load`: one `undef` byte and the null pointer's fragments 1 to 7 decode as `mixed`
  (`Mem.Decode.fnIndet`);
* `indet_eq_no_step`: `p == 0` on that value has no step;
  `indet_addr_deref_no_step` and `indet_fnptr_conv_no_step`: nor the
  `*p` of `&*p`, nor `(G)p` (both admitted since fn-ptr F3b-i).

`indet_not_passable`, `indet_ret_wrong`, `indet_no_toAbi`,
`indet_no_toAbiList` and `indet_no_toAbiRet`: nor passing or returning
it, internally or across the ABI (fn-ptr F3b-i's parameters, results and
variadic arguments).

A call through a pointer converted from a pointer to a variadic
definition to a non-variadic function type (fn-ptr F3d: both are types
of the slice, and the conversion is C17's, 6.3.2.3p8), for example
`((void (*)(char *))print)("x")` with `void print(char *, ...)`, is
undefined (6.5.2.2p9: the types are not compatible, 6.7.6.3p15):
it has no call step (`va_def_nonva_call_no_step`, and
`nonva_def_va_call_no_step` the other direction, a call through a
variadic type to a non-variadic definition); that `Step.callUB` then
fires is #1386.

c17-162 (#908), `&*` of a call reaching its closing brace:
`void_deref_no_step`. An imported function's body address (c17-151,
#859): `no_block_addr`.

fn-ptr F3e, calls through a pointer to a function type without a
prototype (Quake's net_main.c poll procedures): `unproto_compat`,
`extra_arg_not_ok` (the undefined `pp->procedure(pp->arg)` of a
procedure defined `(void)`), `voidPtr_arg_ok`, `voidPtr_charPtr_knr_ok`,
`voidPtr_charPtr_proto_not_ok`, and the mismatched pointer argument
(`int f(int *)` called through `int (*)()` with a `char *` or a
`void *`): `ptr_mismatch_proto_not_ok`, `ptr_mismatch_knr_not_ok`.
-/

namespace VerifiedCC.C.SemTestsFnPtr

open LeanCFrontend LeanCFrontend.Ast

/-- Every call step calls through a pointer to the start of a block. -/
theorem callStep_blk {L : Linked} {E : EnvSpec} {log : List Event} {e : RExpr} {c : ExprCont} {k : Cont}
    {a : Act} {stk : List Frame} {m : Mem} {l : Option Event} {s : State}
    (h : CallStep L E log e c k a stk m l s) :
    ∃ fn args fty gen ty kids r' e' p vs fps b s, Plug e (.op (.call fn args fty gen) ty kids) r' e' ∧
      valsOf kids = some (.ptr p :: vs, fps) ∧ m.norm p = .blk b 0 s := by
  cases h <;> exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›⟩

/-- The operands of a call whose callee and arguments are evaluated: the
callee's value `.ptr q`, then the arguments' values `rest`. -/
def callKids (q : Ptr) (fp : Footprint) (rest : List (Val × Footprint)) : List RExpr :=
  .val (.ptr q) fp :: rest.map fun (v, f) => .val v f

theorem callKids_val {q : Ptr} {fp : Footprint} {rest : List (Val × Footprint)} {x : RExpr}
    (h : x ∈ callKids q fp rest) : ∃ v f, x = .val v f := by
  simp only [callKids, List.mem_cons, List.mem_map] at h
  rcases h with rfl | ⟨⟨v, f⟩, -, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem callKids_ptr {q : Ptr} {fp : Footprint} {rest : List (Val × Footprint)} {p : Ptr} {vs fps}
    (h : valsOf (callKids q fp rest) = some (.ptr p :: vs, fps)) : p = q := by
  simp only [callKids, valsOf, Option.map_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  simp only [Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at h
  exact h.1.1.symm

/-- The callee and type of a call step's call when the redex is the call
itself, its operands `callKids q fp rest` evaluated. -/
theorem callKids_plug {fn fn' : Ast.Expr} {args args' : Array Ast.Expr} {fty fty' : FunType} {gen gen' : Bool}
    {ty ty' : QualType} {q : Ptr} {fp : Footprint} {rest : List (Val × Footprint)} {kids : List RExpr}
    {r' e' : RExpr} {p : Ptr} {vs fps}
    (hp : Plug (.op (.call fn args fty gen) ty (callKids q fp rest)) (.op (.call fn' args' fty' gen') ty' kids) r' e')
    (hv : valsOf kids = some (.ptr p :: vs, fps)) : p = q ∧ fty' = fty := by
  cases hp with
  | here => exact ⟨callKids_ptr hv, rfl⟩
  | kid hi hk =>
    obtain ⟨v, f, rfl⟩ := callKids_val (List.mem_of_getElem? hi)
    cases hk

/-- A function type compatible with a prototyped variadic one is
variadic (C17 6.7.6.3p15; `funCompatIn`). -/
theorem compat_fun_variadic {L : Linked} {u₁ u₂ : Nat} {f g : FunType}
    (h : L.CompatTy u₁ u₂ (.function f) (.function g)) (hf : f.variadic = true) (hp : f.prototyped = true) :
    g.variadic = true := by
  obtain ⟨R, -, -, h⟩ := h
  simp only [tyCompatIn] at h
  obtain ⟨r, ps, v, p⟩ := f
  obtain ⟨r', ps', v', p'⟩ := g
  simp only [FunType.prototyped, FunType.variadic] at hf hp ⊢
  subst hf hp
  cases p' <;> simp only [funCompatIn, Bool.and_eq_true, Bool.true_and, Bool.and_true, ite_true,
    Bool.false_eq_true, ite_false, Bool.not_true, beq_iff_eq] at h
  · exact absurd h.2 (by simp)
  · exact h.2.1.symm

/-- **A call through a non-variadic function type to a variadic
definition has no call step** (fn-ptr F3d): the callee `q` is the start
of the block of a prototyped, variadic definition `d` of unit `u`, and
the call's type `fty` is not variadic, as after `(void (*)(char *))print`
for `void print(char *, ...)`. `internal` asks a non-variadic definition,
`internalVa` a call type compatible with `d`'s, which a non-variadic one
is not (C17 6.7.6.3p15), and `external` a block of no unit. The call
is undefined by 6.5.2.2p9; this shows only that it has no `CallStep`
(that `Step.callUB` then fires is #1386). -/
theorem va_def_nonva_call_no_step {L : Linked} {E : EnvSpec} {log : List Event} {c : ExprCont} {k : Cont}
    {act : Act} {stk : List Frame} {m : Mem} {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen}
    {ty : QualType} {q : Ptr} {fp} {rest : List (Val × Footprint)} {b blk u sym d body sz}
    (hq : m.norm q = .blk b 0 sz) (hb : m.blocks b = some blk) (hk : blk.kind = .function (some u) sym)
    (hd : L.funDefIn u sym = some (d, body)) (hdv : d.type.variadic = true) (hdp : d.type.prototyped = true)
    (hfv : fty.variadic = false) :
    ¬ ∃ l s, CallStep L E log (.op (.call fn args fty gen) ty (callKids q fp rest)) c k act stk m l s := by
  rintro ⟨l, s, h⟩
  cases h with
  | internal hP hV _ hN hB _ hK hD hvar
    | internalMem hP hV _ hN hB _ hK hD hvar =>
    obtain ⟨rfl, -⟩ := callKids_plug hP hV
    rw [hq] at hN; cases hN; rw [hb] at hB; cases hB; rw [hk] at hK; cases hK; rw [hd] at hD; cases hD
    rw [hdv] at hvar; cases hvar
  | internalVol hP hV _ hN hB _ hK hD hvar
    | internalMemVol hP hV _ hN hB _ hK hD hvar =>
    obtain ⟨rfl, -⟩ := callKids_plug hP hV
    rw [hq] at hN; cases hN; rw [hb] at hB; cases hB; rw [hk] at hK; cases hK; rw [hd] at hD; cases hD
    rw [hdv] at hvar; cases hvar
  | internalVa hP hV _ hN hB _ hK hD _ _ hC =>
    obtain ⟨rfl, rfl⟩ := callKids_plug hP hV
    rw [hq] at hN; cases hN; rw [hb] at hB; cases hB; rw [hk] at hK; cases hK; rw [hd] at hD; cases hD
    rw [compat_fun_variadic hC hdv hdp] at hfv; cases hfv
  | external hP hV _ hN hB _ hK | placeRefused hP hV _ hN hB _ hK | externalMem hP hV _ hN hB _ hK
    | placeMemRefused hP hV _ hN hB _ hK =>
    obtain ⟨rfl, -⟩ := callKids_plug hP hV
    rw [hq] at hN; cases hN; rw [hb] at hB; cases hB; rw [hk] at hK; cases hK

/-- A prototyped function type compatible with one that is not variadic
is not variadic (C17 6.7.6.3p15; `funCompatIn`). -/
theorem compat_fun_not_variadic {L : Linked} {u₁ u₂ : Nat} {f g : FunType}
    (h : L.CompatTy u₁ u₂ (.function f) (.function g)) (hf : f.variadic = false) (hg : g.prototyped = true) :
    g.variadic = false := by
  obtain ⟨R, -, -, h⟩ := h
  simp only [tyCompatIn] at h
  obtain ⟨r, ps, v, p⟩ := f
  obtain ⟨r', ps', v', p'⟩ := g
  simp only [FunType.prototyped, FunType.variadic] at hf hg ⊢
  subst hf hg
  cases p <;> simp_all [funCompatIn]

/-- **A call through a variadic function type to a non-variadic
definition has no call step** (fn-ptr F3d, the other direction of
`va_def_nonva_call_no_step`): as after `(void (*)(char *, ...))f` for
`void f(char *)`. `internal` asks a call type compatible with `d`'s,
which a variadic prototyped one is not (C17 6.7.6.3p15), `internalVa` a
variadic definition, and `external` a block of no unit: the call is
undefined (6.5.2.2p9). -/
theorem nonva_def_va_call_no_step {L : Linked} {E : EnvSpec} {log : List Event} {c : ExprCont} {k : Cont}
    {act : Act} {stk : List Frame} {m : Mem} {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen}
    {ty : QualType} {q : Ptr} {fp} {rest : List (Val × Footprint)} {b blk u sym d body sz}
    (hq : m.norm q = .blk b 0 sz) (hb : m.blocks b = some blk) (hk : blk.kind = .function (some u) sym)
    (hd : L.funDefIn u sym = some (d, body)) (hdv : d.type.variadic = false)
    (hfv : fty.variadic = true) (hfp : fty.prototyped = true) :
    ¬ ∃ l s, CallStep L E log (.op (.call fn args fty gen) ty (callKids q fp rest)) c k act stk m l s := by
  rintro ⟨l, s, h⟩
  cases h with
  | internal hP hV _ hN hB _ hK hD _ hC
    | internalMem hP hV _ hN hB _ hK hD _ hC =>
    obtain ⟨rfl, rfl⟩ := callKids_plug hP hV
    rw [hq] at hN; cases hN; rw [hb] at hB; cases hB; rw [hk] at hK; cases hK; rw [hd] at hD; cases hD
    rw [compat_fun_not_variadic hC hdv hfp] at hfv; cases hfv
  | internalVol hP hV _ hN hB _ hK hD _ hC
    | internalMemVol hP hV _ hN hB _ hK hD _ hC =>
    obtain ⟨rfl, rfl⟩ := callKids_plug hP hV
    rw [hq] at hN; cases hN; rw [hb] at hB; cases hB; rw [hk] at hK; cases hK; rw [hd] at hD; cases hD
    rw [compat_fun_not_variadic hC hdv hfp] at hfv; cases hfv
  | internalVa hP hV _ hN hB _ hK hD hvar =>
    obtain ⟨rfl, -⟩ := callKids_plug hP hV
    rw [hq] at hN; cases hN; rw [hb] at hB; cases hB; rw [hk] at hK; cases hK; rw [hd] at hD; cases hD
    rw [hdv] at hvar; cases hvar
  | external hP hV _ hN hB _ hK | placeRefused hP hV _ hN hB _ hK | externalMem hP hV _ hN hB _ hK
    | placeMemRefused hP hV _ hN hB _ hK =>
    obtain ⟨rfl, -⟩ := callKids_plug hP hV
    rw [hq] at hN; cases hN; rw [hb] at hB; cases hB; rw [hk] at hK; cases hK

theorem rmwOpen_vals (rest : List (Val × Footprint)) :
    rmwOpenList (rest.map fun (v, f) => RExpr.val v f) = false := by
  induction rest with
  | nil => rfl
  | cons x xs ih => simp only [List.map, rmwOpenList, ih, Bool.or_false]; rfl

/-- **A call through a function pointer with empty provenance** (`.addr
a`: no block, as for an address the environment supplied of a function
the units neither refer to nor were given), its callee and arguments
evaluated (any number of them, `rest`), has no call step: `Step.callUB`
makes it undefined. -/
theorem anon_call_ub {L : Linked} {E : EnvSpec} {log : List Event} {c : ExprCont} {k : Cont}
    {act : Act} {stk : List Frame} {m : Mem} {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen}
    {ty : QualType} {a fp} {rest : List (Val × Footprint)} :
    ¬ ∃ l s, CallStep L E log (.op (.call fn args fty gen) ty (callKids (.addr a) fp rest)) c k act stk m l s := by
  rintro ⟨l, s, h⟩
  obtain ⟨_, _, _, _, _, kids, _, _, p, vs, fps, b, _, hp, hv, hn⟩ := callStep_blk h
  cases hp with
  | here => rw [callKids_ptr hv] at hn; simp [Mem.norm] at hn
  | kid hi hk =>
    obtain ⟨v, f, rfl⟩ := callKids_val (List.mem_of_getElem? hi)
    cases hk

/-- **A call through a function pointer with empty provenance goes
`wrong`**, its callee and arguments evaluated (`Step.callUB`). -/
theorem anon_call_wrong {L : Linked} {E : EnvSpec} {log : List Event} {c : ExprCont} {k : Cont}
    {act : Act} {stk : List Frame} {m : Mem} {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen}
    {ty : QualType} {a fp} {rest : List (Val × Footprint)} :
    Step L E log (.expr (.op (.call fn args fty gen) ty (callKids (.addr a) fp rest)) c k act stk m) none .wrong := by
  have hn : ∀ b s, m.norm (.addr a) ≠ .blk b 0 s := by intro b s; simp [Mem.norm]
  have hv : ∀ p vs fps, valsOf (callKids (.addr a) fp rest) = some (.ptr p :: vs, fps) → p = .addr a :=
    fun _ _ _ h => callKids_ptr h
  refine Step.callUB (@Plug.here _ (.op (.call fn args fty gen) ty (callKids (.addr a) fp rest))) ?_ ?_ ?_ ?_
    anon_call_ub (by simp [RExpr.rmwOpen, heldRead, rmwOpenList, callKids, rmwOpen_vals])
  · rintro ⟨p, vs, fps, b, _, _, h1, -, h2, -⟩; exact hn b _ (hv p vs fps h1 ▸ h2)
  · rintro ⟨p, vs, fps, b, _, _, _, _, _, _, h1, -, h2, -⟩; exact hn b _ (hv p vs fps h1 ▸ h2)
  · refine ⟨Or.inr ?_, ?_⟩
    · rintro ⟨p, vs, fps, b, _, _, h1, -, h2, -⟩; exact hn b _ (hv p vs fps h1 ▸ h2)
    · rintro ⟨p, vs, fps, b, _, _, _, _, _, _, h1, -, h2, -⟩; exact hn b _ (hv p vs fps h1 ▸ h2)
  · intro x hx
    obtain ⟨v, f, rfl⟩ := callKids_val hx
    rfl

/-- No function block of `m` is exposed. -/
def NoFunExposed (m : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → blk.isObject = false → blk.exposed = false

theorem noFunExposed_reveal {m m' : Mem} {b a} (h : NoFunExposed m) (hr : Mem.Reveal m b m' a) :
    NoFunExposed m' := by
  cases hr with
  | known => exact h
  | @fresh blk _ hb _ _ _ =>
    intro b' blk' hb' ho
    simp only [Mem.update] at hb'
    split at hb'
    · cases hb'
      exact h b blk hb ho
    · exact h _ _ hb' ho

theorem noFunExposed_revealPtr {m m' : Mem} {p} (h : NoFunExposed m) (hr : Mem.RevealPtr m p m') :
    NoFunExposed m' := by
  cases hr with
  | blk hr => exact noFunExposed_reveal h hr
  | addr => exact h
  | amb hr => exact noFunExposed_reveal h hr

theorem noFunExposed_revealDead {m m' : Mem} {q : Ptr} (h : NoFunExposed m) (hr : Mem.RevealDead m q m') :
    NoFunExposed m' := by
  cases hr with
  | @fresh b _ _ blk _ hb _ _ _ =>
    intro b' blk' hb' ho
    simp only [Mem.update] at hb'
    split at hb'
    · cases hb'
      exact h b blk hb ho
    · exact h _ _ hb' ho
  | _ => exact h

theorem noFunExposed_revealFrags {m m' : Mem} {bs} (h : NoFunExposed m) (hr : Mem.RevealFrags m bs m') :
    NoFunExposed m' := by
  induction hr with
  | nil => exact h
  | fragLive _ hp _ ih => exact ih (noFunExposed_revealPtr h hp)
  | fragDead _ hd _ ih => exact ih (noFunExposed_revealDead h hd)
  | other _ _ ih => exact ih h

/-- **A function pointer rebuilt from bytes that are not one pointer's
intact fragments**, with no function block exposed, has empty
provenance (`Mem.Decode.fnInts`, `Mem.IntToFunPtr.none`): a call through
it goes `wrong` (`anon_call_wrong`; docs/C-SEMANTICS.md, `c17-152`). -/
theorem rebuilt_unexposed {m m' : Mem} {bs p} (hw : Mem.wholePtr bs = none) (hx : NoFunExposed m)
    (h : Mem.Decode m .fnPtr bs m' (.ptr p)) : ∃ a, p = .addr a := by
  cases h with
  | fnWhole hw' => simp [hw] at hw'
  | fnInts _ hr _ hi =>
    cases hi with
    | none => exact ⟨_, rfl⟩
    | one hc _ =>
      obtain ⟨blk, hb, -, ho, he, -⟩ := hc
      simp [noFunExposed_revealFrags hx hr _ _ hb ho] at he

/-- The bytes of a function pointer `q` after a one-byte write of an
integer into its last byte (the `c17-152` witness:
`__builtin_memcpy((unsigned char *)&p + sizeof p - 1, &zero, 1)`) are
not its eight fragments in order. -/
theorem overwrite_not_whole (q : Ptr) (z : BitVec 8) :
    Mem.wholePtr ((List.range 7).map (fun i => (.frag q i : AByte)) ++ [.int z]) = none := by
  simp [Mem.wholePtr, List.range_succ]

/-! ### The `c17-152` witness, concretely

A memory with one live function block `f`, placed at `0x1000` and not
exposed. `p`'s eight bytes after the one-byte write of the witness
(`__builtin_memcpy((unsigned char *)&p + sizeof p - 1, &zero, 1)`): its
first seven fragments, then the integer byte 0, which is the address's
own last byte. They load at `Chunk.fnPtr` as the address `0x1000` with
empty provenance (`Mem.Decode.fnInts`, `Mem.IntToFunPtr.none`), and a
call through it, its argument evaluated, goes `wrong` (`witness_call`). -/

/-- `f`'s block: live, at `0x1000`, not exposed. -/
def wBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 0x1000,
    exposed := false, born := 0, died := none, kind := .function (some 0) "f", owner := .unit,
    ty := .untyped }

/-- The memory of the witness: `f`'s block alone. -/
def wMem : Mem :=
  { blocks := fun b => if b = 0 then some wBlk else none, next := 1, clock := 1, retMasks := [], handoffViews := [], ambRep := id,
    vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- `p`'s bytes after the write: seven fragments of `f`'s pointer and the
byte 0. -/
def wBytes : List AByte :=
  (List.range 7).map (fun i => (.frag (.blk 0 0 .whole) i : AByte)) ++ [.int 0]

theorem wMem_noFunExposed : NoFunExposed wMem := by
  intro b blk hb _
  simp only [wMem] at hb
  split at hb
  · cases hb; rfl
  · cases hb

theorem wReveal : Mem.RevealFrags wMem wBytes wMem := by
  have hl : Mem.LivePtr wMem (wMem.norm (.blk 0 0 .whole)) := ⟨wBlk, by simp [wMem], rfl⟩
  have hr : Mem.RevealPtr wMem (wMem.norm (.blk 0 0 .whole)) wMem :=
    .blk (.known (blk := wBlk) (by simp [wMem]) rfl rfl)
  simp only [wBytes, List.range, List.range.loop, List.map, List.cons_append, List.nil_append]
  exact .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr <|
    .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr <| .other (by intro p i h; cases h) .nil

theorem wInts : Mem.intBytes wMem wBytes = some (bytesOfInt 8 0x1000) := by
  decide

/-- **The witness's bytes load as `f`'s address with empty provenance.** -/
theorem witness_load : Mem.Decode wMem .fnPtr wBytes wMem (.ptr (.addr 0x1000)) := by
  have hv : (BitVec.ofNat 64 (natOfBytes (bytesOfInt 8 0x1000)) : BitVec 64) = 0x1000 := by decide
  have h := Mem.Decode.fnInts (m := wMem) (bs := wBytes) (by decide) wReveal wInts
    (p := .addr (BitVec.ofNat 64 (natOfBytes (bytesOfInt 8 0x1000))))
    (.none fun b ⟨blk, hb, _, ho, he, _⟩ => by
      simp [wMem_noFunExposed b blk hb ho] at he)
  rw [hv] at h
  exact h

/-- **And a call through it goes `wrong`**, its argument evaluated, as
`p(43)` or `q(41)`, whatever the argument's value `a` (`Step.callUB`):
`anon_call_wrong` with one argument. -/
theorem witness_call {L : Linked} {E : EnvSpec} {log : List Event} {c : ExprCont} {k : Cont}
    {act : Act} {stk : List Frame} {m : Mem} {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen}
    {ty : QualType} {fp fa : Footprint} {a : Val} :
    Step L E log (.expr (.op (.call fn args fty gen) ty [.val (.ptr (.addr 0x1000)) fp, .val a fa])
      c k act stk m) none .wrong :=
  anon_call_wrong (rest := [(a, fa)])


/-! ### c17-155: a function pointer holding an indeterminate byte

`F p = 0; unsigned char byte; __builtin_memcpy(&p, &byte, 1); return p
== 0;`: `byte`'s address is taken, so C17 6.3.2.1p2 does not apply, and
the copy may leave `p`'s null representation (3.19.2-3, 6.2.6.1p4-5),
where 6.5.9p6 defines the comparison. Here `p`'s bytes, one `undef` and
the null pointer's fragments 1 to 7 (its initialiser's encoding, `.frag
(.addr 0) i`, `iBytes_encode`), decode as `mixed` (`Mem.Decode.fnIndet`,
`indet_load`); since #839 the lvalue read picks the `undef` byte instead
(`Mem.LoadV.wide`, SemTestsPtrIndet's `loadV_not_mixed`). A comparison
of a `mixed` value has no step (`indet_eq_no_step`), nor a truth test or
a `_Bool` conversion (`indet_truth`, `indet_toBool`). -/

/-- `p`'s bytes after the copy: the indeterminate byte, then fragments 1
to 7 of the null pointer its initialiser stored. -/
def iBytes : List AByte := .undef :: (List.range 7).map (fun i => (.frag (.addr 0) (i + 1) : AByte))

/-- **They are the initialiser's encoding with its first byte replaced**
(`Mem.encode .fnPtr` of the null pointer). -/
theorem iBytes_encode : (Mem.encode .fnPtr (.ptr (.addr 0))).map (fun bs => .undef :: bs.tail) = some iBytes := by
  decide

/-- **They decode as `mixed`** (`Mem.Decode.fnIndet`; the raw decode,
which a `register`-like block's read still gives): the null pointer's
fragments revealed (an address, nothing to reveal), and no integer for
the indeterminate byte. -/
theorem indet_load : Mem.Decode wMem .fnPtr iBytes wMem (.mixed (iBytes.map wMem.intAByte)) := by
  refine Mem.Decode.fnIndet (by decide) ?_ (by decide)
  have hl : Mem.LivePtr wMem (wMem.norm (.addr 0)) := trivial
  have hr : Mem.RevealPtr wMem (wMem.norm (.addr 0)) wMem := .addr
  simp only [iBytes, List.range, List.range.loop, List.map]
  exact .other (by intro p i h; cases h) <| .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr <|
    .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr .nil

/-- **And only as `mixed`**: no decode of these bytes gives a pointer
(the null pointer among them), since the indeterminate byte has no
integer value and the bytes are no whole pointer (fn-ptr F3a's
twenty-fourth review). -/
theorem indet_load_only {m' : Mem} {v : Val} (h : Mem.Decode wMem .fnPtr iBytes m' v) :
    ∃ bs, v = .mixed bs := by
  have hw : Mem.wholePtr iBytes = none := by decide
  cases h with
  | fnWhole h => rw [hw] at h; cases h
  | fnInts _ _ hi _ => simp [iBytes, Mem.intBytes, Mem.intByte] at hi
  | fnIndet => exact ⟨_, rfl⟩
  | indet _ h => exact absurd rfl h

/-- **And `p == 0` on it has no step**, where C17 compares the null
pointer the copy may have left. -/
theorem indet_eq_no_step {X : Ctx} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {f₁ f₂ : Footprint} {m : Mem} :
    ¬ ∃ r m', Red X (.op (.cmp .eq .pointer a b fe) ty
      [.val (.mixed (iBytes.map wMem.intAByte)) f₁, .val (.ptr (.addr 0)) f₂]) m r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | contradiction | simp_all

/-- **Nor `*p` in `(void)&*p`** (fn-ptr F3b-i admits `&*p`): the
dereference needs a pointer (`Red.deref`), where C17 6.5.3.2p3 cancels
`&` and `*`, so that `(void)&*p` is `(void)p`, which discards the value
(c17-155: a control for a `mixed` value; since #839 the lvalue read of
these bytes picks, so `&*p` meets a pointer). -/
theorem indet_addr_deref_no_step {X : Ctx} {e : Ast.Expr} {sb : Bool} {ty : QualType} {f : Footprint} {m : Mem} :
    ¬ ∃ r m', Red X (.op (.deref e sb) ty [.val (.mixed (iBytes.map wMem.intAByte)) f]) m r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | contradiction | simp_all

/-- **Nor its conversion to another function pointer type, `(G)p`**
(fn-ptr F3b-i admits it): both pointer conversions need a pointer, where
C17 converts the null pointer the copy may have left (6.3.2.3p4, p8),
and `(void)(G)p` discards the result (c17-155, #839). -/
theorem indet_fnptr_conv_no_step {X : Ctx} {e : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {ty : QualType} {f : Footprint} {m : Mem} :
    ¬ ∃ r m', Red X (.op (.conv .pointerToPointer e cst fe rp) ty [.val (.mixed (iBytes.map wMem.intAByte)) f]) m r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | conv hc => cases hc <;> simp_all
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | contradiction | simp_all
/-- **Nor has a truth test** (`if (p)`, `!p`, `&&`, `||`, `?:`): the
mixed value has no truth value. -/
theorem indet_truth : truth wMem (.mixed (iBytes.map wMem.intAByte)) = none := rfl

/-- **Nor a conversion to `_Bool`** (`_Bool b = p`). -/
theorem indet_toBool {T : Target} {P : Ast.Program} {src dst : CType} {m' : Mem} {v' : Val} :
    ¬ Conv T P wMem .toBool src dst (.mixed (iBytes.map wMem.intAByte)) m' v' := by
  intro h
  cases h <;> simp_all [indet_truth]


/-! ### More defined than C17: the decay of `*p` for a null `p`

`F p = 0; F q = *p;` is admitted (`*p` is a function designator,
`checkFnDesignator`): the dereference of the null pointer designates the
null address (`Red.deref`), and its decay gives that pointer back
(`Red.funDecay`), so `q` is null, where C17 makes the evaluated
indirection undefined (6.5.3.2p4; p3's cancellation is `&*p`'s only).
The same holds for any non-null address where no function is (as from
the bytes of `1UL`): `Red.deref` designates the address `p` holds. GCC
folds it so; docs/C-SEMANTICS.md records it with the weak function's
decay of `*f`, c17-158, which forbids eliminating such a path for the
invalid indirection alone. -/

/-- **`*p` of the null pointer designates the null address**. -/
theorem null_deref {X : Ctx} {e : Ast.Expr} {sb : Bool} {ty : QualType} {fp : Footprint} {m : Mem} :
    Red X (.op (.deref e sb) ty [.val (.ptr (.addr 0)) fp]) m (.loc (.addr 0) fp) m := .deref

/-- **And its decay is the null pointer.** -/
theorem null_deref_decay {X : Ctx} {e : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {fp : Footprint} {m : Mem} :
    Red X (.op (.conv .functionDecay e cst fe rp) ty [.loc (.addr 0) fp]) m (.val (.ptr (.addr 0)) fp) m :=
  .funDecay

/-- **The same for any bare address** (`(F)1UL`'s, where no function is):
`*p` designates the address `p` holds, and its decay gives it back. -/
theorem addr_deref {X : Ctx} {e : Ast.Expr} {sb : Bool} {ty : QualType} {fp : Footprint} {m : Mem} (n : Nat) :
    Red X (.op (.deref e sb) ty [.val (.ptr (.addr n)) fp]) m (.loc (.addr n) fp) m := .deref

theorem addr_deref_decay {X : Ctx} {e : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {fp : Footprint} {m : Mem}
    (n : Nat) :
    Red X (.op (.conv .functionDecay e cst fe rp) ty [.loc (.addr n) fp]) m (.val (.ptr (.addr n)) fp) m :=
  .funDecay

/-- A nonzero witness: the address 1. -/
example {X : Ctx} {e : Ast.Expr} {sb : Bool} {ty : QualType} {fp : Footprint} {m : Mem} :
    Red X (.op (.deref e sb) ty [.val (.ptr (.addr 1)) fp]) m (.loc (.addr 1) fp) m := addr_deref 1


/-! ### c17-157: an exposed function lost through a whole copy of `.addr`

`F p = f, q = 0; unsigned long bits; __builtin_memcpy(&bits, &p, 8);
void *v = (void *)bits; __builtin_memcpy(&q, &v, 8); return q(41);`
(the model treats a store through a held `void **` and then a whole copy
alike, but that variant breaks C17 6.5p7, an `F` stored through a `void *`
lvalue, so it is no C17 witness):
reading `bits` exposes `f`, but the conversion to `void *` finds no
object candidate at its address (`IntToPtr`'s candidates are objects; in
this memory no object ends there either, which would give an object's
one-past provenance, failing the call alike), so `v` is `.addr`
(`exposed_cast`); the copy into `q` moves `v`'s eight
fragments intact, which reload whole (`Mem.Decode.fnWhole`,
`exposed_whole`), still `.addr`; and a call through `.addr` goes `wrong`
(`witness_call`, for every memory), though `f` is exposed there
(`exposed_fun`). C17 defines the call (6.2.6.1p4, 7.24.2.1p2, 6.5.2.2p9;
the integer-to-`void *` mapping is implementation-defined, 6.3.2.3p5).
fn-ptr F5 (#754, widened to the whole decode) flips `exposed_whole`. -/

/-- `f`'s block, exposed (as reading `bits` leaves it). -/
def eBlk : Block := { wBlk with exposed := true }

/-- The memory once `f` is exposed. -/
def eMem : Mem :=
  { blocks := fun b => if b = 0 then some eBlk else none, next := 1, clock := 1, retMasks := [], handoffViews := [], ambRep := id,
    vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- **`f` is exposed at `0x1000`**: an integer converted to a function
pointer type would find it (`IntToFunPtr`). -/
theorem exposed_fun : Mem.FunCand eMem 0x1000 0 :=
  ⟨eBlk, by simp [eMem], rfl, rfl, rfl, rfl⟩

/-- **`(void *)bits` is `.addr`**: no object block is a candidate. -/
theorem exposed_cast : Mem.IntToPtr eMem 0x1000 (.addr 0x1000) :=
  .none fun b blk a ⟨hb, _, ho, _⟩ => by
    simp only [eMem] at hb
    split at hb
    · cases hb; exact absurd ho (by decide)
    · cases hb

/-- `v`'s bytes: eight fragments of `.addr 0x1000`. -/
def aBytes : List AByte := (List.range 8).map (fun i => (.frag (.addr 0x1000) i : AByte))

/-- **Copied whole into `q`, they reload as `.addr`** (`Mem.Decode.fnWhole`),
not as `f`, which is exposed; `witness_call` then goes `wrong`. -/
theorem exposed_whole : Mem.Decode eMem .fnPtr aBytes eMem (.ptr (.addr 0x1000)) :=
  .fnWhole (by decide)

/-- **And only as `.addr`**: no decode of the whole copy recovers `f`'s
block (nor any other value). -/
theorem exposed_whole_only {m' : Mem} {v : Val} (h : Mem.Decode eMem .fnPtr aBytes m' v) :
    v = .ptr (.addr 0x1000) := by
  have hw : Mem.wholePtr aBytes = some (.addr 0x1000) := by decide
  cases h with
  | fnWhole h => rw [hw] at h; cases h; rfl
  | fnInts h => rw [hw] at h; cases h
  | fnIndet h => rw [hw] at h; cases h
  | indet _ h => exact absurd rfl h

/-! c17-155's argument, result and variadic uses (fn-ptr F3b-i admits
function-pointer parameters, results and variadic arguments): the
`mixed` value of a function pointer holding an indeterminate byte is not
`Passable`, so an internal call (`ignore(p)`) or return (`return p;`,
`(void)give()`) of it goes `wrong`, and it has no ABI form at a pointer
type, so neither has a call of a foreign function (`ToAbiList`, a
fixed or an unread variadic argument, `sink(1, p)`) nor a return to the
environment (`ToAbiRet`). C17 passes the unspecified value, possibly the
null pointer the bytes held (6.5.2.2p4, 6.8.6.4p3). These are controls
for a `mixed` value: since #839 the lvalue read of the bytes picks and
gives a pointer (SemTestsPtrIndet's `fn_loadV_null`). -/

/-- **Not passable** (`Passable`: an indeterminate value): an internal
call's argument or a return into the units. -/
theorem indet_not_passable {m : Mem} : ¬ Passable m (.mixed (iBytes.map wMem.intAByte)) := by
  simp [Passable, Val.Indet]

/-- **So a return of it into the units goes `wrong`** (`Step.retIndetUB`). -/
theorem indet_ret_wrong {L : Linked} {E : EnvSpec} {log : List Event} {k : Cont} {a : Act} {e : RExpr}
    {c : ExprCont} {k' : Cont} {a' : Act} {stk : List Frame} {m : Mem} :
    Step L E log (.ret (.mixed (iBytes.map wMem.intAByte)) k a (.internal e c k' a' :: stk) m) none .wrong :=
  Step.retIndetUB indet_not_passable

/-- **No ABI form at a pointer type** (`ToAbi.ptr` needs a pointer). -/
theorem indet_no_toAbi {T : Target} {cs : Array Composite} {es : Array EnumInfo} {m m' : Mem} {q : QualType}
    {a : AbiVal} : ¬ ToAbi T cs es m (.pointer q) (.mixed (iBytes.map wMem.intAByte)) m' a := by
  intro h
  cases h

/-- **So no ABI argument list holding it** (a fixed or a variadic
argument of a foreign call). -/
theorem indet_no_toAbiList {T : Target} {cs : Array Composite} {es : Array EnumInfo} {m m' : Mem} {q : QualType}
    {vs : List (CType × Val)} {as : List AbiVal} :
    ¬ ToAbiList T cs es m ((.pointer q, .mixed (iBytes.map wMem.intAByte)) :: vs) m' as := by
  intro h
  cases h with
  | cons ha _ => exact indet_no_toAbi ha

/-- **Nor a return of it to the environment** (`ToAbiRet`). -/
theorem indet_no_toAbiRet {L : Linked} {cs : Array Composite} {es : Array EnumInfo} {m m' : Mem} {q : QualType}
    {r : Option AbiVal} : ¬ ToAbiRet L cs es m (.pointer q) (.mixed (iBytes.map wMem.intAByte)) m' r := by
  intro h
  cases h with
  | val ha => exact indet_no_toAbi ha

/-! c17-162 (docs/C-SEMANTICS.md, #908): `(void)&*make()` for a `make`
reaching its closing brace. C17 6.5.3.2p3 cancels `&*`, so the
statement is `(void)make();`, defined by 6.9.1p12 (the value is
discarded); the model evaluates the `*`, and the call's value is `.void`
(`Step.nullStop`, `Step.retInternal`). The intake refuses it for every
pointer type since fn-ptr F3b-i (`Slice.derefCallCheck`,
`Expr.callValued`); `Red.deref` is the same for all. -/

/-- **`*` of a call's missing value has no step** (c17-162): the
dereference needs a pointer (`Red.deref`). A redex fact: #908's
cancellation of `&*` bypasses this redex rather than falsifying it, so
its regression is the whole discarded `(void)&*make()`. -/
theorem void_deref_no_step {X : Ctx} {e : Ast.Expr} {sb : Bool} {ty : QualType} {f : Footprint} {m : Mem} :
    ¬ ∃ r m', Red X (.op (.deref e sb) ty [.val .void f]) m r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | contradiction | simp_all

/-! c17-151 (docs/C-SEMANTICS.md, *A call to an anonymous function of the
environment*), an imported function's body address: a PIE unit that
calls a library's `inc` directly has `inc`'s block at its PLT stub, and
receiving `inc`'s address from the library (a result, an argument of a
callback, or shared storage) gives the body address, where no function
block is (#859's GOT model resolves it). -/

/-- **An address with no exposed function block decodes with empty
provenance** (a conditional lemma: the referenced import's body address
is such an address today; #859's regression builds the import itself) (`Mem.IntToFunPtr`, which `OfAbi.funPtr` uses for a value
from the environment): so a call through it goes `wrong`
(`anon_call_wrong`). -/
theorem no_block_addr {m : Mem} {v : BitVec 64} {p : Ptr} (h : ∀ b, ¬ Mem.FunCand m v.toNat b)
    (hp : m.IntToFunPtr v p) : p = .addr v := by
  cases hp with
  | none _ => rfl
  | one hb _ => exact absurd hb (h _)

/-! fn-ptr F3e: calls through a pointer to a function type without a
prototype, `void (*)()`. Quake's net_main.c keeps its poll procedures as
`void (*procedure)()` and calls each as `pp->procedure(pp->arg)`, also
the ones defined `void f(void)`. The two types are compatible (C17
6.7.6.3p15: the prototyped one has no ellipsis and no parameter whose
promotion changes it), so the initialisation is defined, but the call
passes one argument to a function defined with none, which 6.5.2.2p6
makes undefined. C's check of a call's arguments (`ArgsOK`) refuses it,
so no call step makes it (`CallStep.internal`, `CallStep.external`) and
it goes `wrong` (`Step.callUB`). A pointer argument that a parameter of
the same type takes, or (to an old-style definition) a `void *` argument
for a `char *` parameter, meets the argument check: `ArgsOK` takes it,
so such a call is defined when the rest of it is (the callee's type
compatible with the call's, 6.5.2.2p9). -/

/-- `void ()`, a function type without a prototype. -/
def voidUnproto : FunType := .mk (.mk .void {} none) [] false false

/-- `void (void)`. -/
def voidProto : FunType := .mk (.mk .void {} none) [] false true

/-- **`void ()` and `void (void)` are compatible** (C17 6.7.6.3p15). -/
theorem unproto_compat {L : Linked} {u₁ u₂ : Nat} :
    L.CompatTy u₁ u₂ (.function voidProto) (.function voidUnproto) :=
  Linked.compatBy_none (by simp [voidProto, voidUnproto, tyCompatIn, funCompatIn, qtCompatIn])

/-- **One argument for a function defined with no parameter** is
refused by C's check (6.5.2.2p6), with the exceptions of an old-style
definition or without. -/
theorem extra_arg_not_ok {T : Target} {compat : CType → CType → Prop} {exc : Bool} {a : CType} {v : Val} :
    ¬ ArgsOK T compat exc false [a] [] [v] := by
  intro h
  cases h with
  | extra h => cases h

/-- **A `void *` argument for a `void *` parameter** is taken. -/
theorem voidPtr_arg_ok {T : Target} {L : Linked} {u₁ u₂ : Nat} {exc : Bool} {v : Val} :
    ArgsOK T (L.CompatTy u₁ u₂) exc false [.pointer (.mk .void {} none)] [.pointer (.mk .void {} none)] [v] :=
  .cons (.inl (Linked.compatBy_none (by simp [tyCompatIn, qtCompatIn]))) .nil

/-- **And a `void *` argument for an old-style definition's `char *`
parameter** (an exception of 6.5.2.2p6). -/
theorem voidPtr_charPtr_knr_ok {T : Target} {L : Linked} {u₁ u₂ : Nat} {v : Val} :
    ArgsOK T (L.CompatTy u₁ u₂) true false [.pointer (.mk .void {} none)] [.pointer (.mk (.int .char) {} none)] [v] :=
  .cons (.inr ⟨rfl, .inr ⟨rfl, rfl⟩⟩) .nil

/-- **But not without the exception**: the two types are not
compatible. -/
theorem voidPtr_charPtr_proto_not_ok {T : Target} {L : Linked} {u₁ u₂ : Nat} {v : Val} :
    ¬ ArgsOK T (L.CompatTy u₁ u₂) false false [.pointer (.mk .void {} none)] [.pointer (.mk (.int .char) {} none)] [v] := by
  intro h
  cases h with
  | cons hc _ =>
    rcases hc with ⟨R, -, -, hc⟩ | ⟨h, -⟩
    · simp [tyCompatIn, qtCompatIn] at hc
    · cases h

/-! The mismatched pointer argument (6.5.2.2p6, p9): `int (*fp)() = f;`
for `int f(int *)`, called as `fp(cp)` with a `char *` or a `void *`. The
call has no prototype and `f`'s definition has one, so `CallStep.internal`
checks the arguments with no exceptions (`exc = !fty.prototyped &&
body.knr = false`), and `ExtTypeOK` does the same for an environment
definition whose contract gives the exact type with `knr = false`
(without a contract type `ExtCallOK` applies the exceptions,
docs/C-SEMANTICS.md c17-46). `char *` and `void *` are not compatible with
`int *` (6.7.6.1p2: their pointees are not compatible), so `ArgsOK`
fails, no call step makes the call, and it goes `wrong` (`Step.callUB`).
An old-style `int f(p) int *p;` takes the exceptions, but `C.ArgExc`
excepts only character and `void` pointers on both sides, so the call
fails there too: the `int *` cases fail with the exceptions enabled as
well as without (`ptr_mismatch_knr_not_ok`). -/

/-- `int *`, `char *`, `void *`. -/
def intPtr : CType := .pointer (.mk (.int .int) {} none)
def charPtr : CType := .pointer (.mk (.int .char) {} none)
def voidPtr : CType := .pointer (.mk .void {} none)

/-- **A `char *` or `void *` argument for a prototyped definition's
`int *` parameter is refused** (6.5.2.2p6: not compatible after the
promotions). -/
theorem ptr_mismatch_proto_not_ok {T : Target} {L : Linked} {u₁ u₂ : Nat} {v : Val} :
    ¬ ArgsOK T (L.CompatTy u₁ u₂) false false [charPtr] [intPtr] [v] ∧
      ¬ ArgsOK T (L.CompatTy u₁ u₂) false false [voidPtr] [intPtr] [v] := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
  · cases h with
    | cons hc _ =>
      rcases hc with ⟨R, -, -, hc⟩ | ⟨h, -⟩
      · simp [charPtr, voidPtr, intPtr, tyCompatIn, qtCompatIn] at hc <;> exact absurd hc (by decide)
      · cases h

/-- **And for an old-style definition's `int *` parameter**, with the
exceptions: neither is one of `ArgExc`'s. -/
theorem ptr_mismatch_knr_not_ok {T : Target} {L : Linked} {u₁ u₂ : Nat} {v : Val} :
    ¬ ArgsOK T (L.CompatTy u₁ u₂) true false [charPtr] [intPtr] [v] ∧
      ¬ ArgsOK T (L.CompatTy u₁ u₂) true false [voidPtr] [intPtr] [v] := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
  · cases h with
    | cons hc _ =>
      rcases hc with ⟨R, -, -, hc⟩ | ⟨-, ⟨k, k', x, (⟨h1, -⟩ | ⟨h1, -⟩), -⟩ | ⟨-, hp⟩⟩
      · simp [charPtr, voidPtr, intPtr, tyCompatIn, qtCompatIn] at hc <;> exact absurd hc (by decide)
      · cases h1
      · cases h1
      · simp [intPtr, charOrVoidPtr] at hp

end VerifiedCC.C.SemTestsFnPtr
