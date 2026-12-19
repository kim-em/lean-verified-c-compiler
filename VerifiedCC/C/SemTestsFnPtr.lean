/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# Regression tests of the C semantics: calls through function pointers (fn-ptr F3a)

Since fn-ptr F3a the slice has function pointers, so a pointer the
environment supplies (stored in an object it shares with the units) to
a function the units neither refer to nor were given can be called. It
has no block: an address with empty provenance (`Ptr.addr`), which
`Mem.norm` leaves as it is. Every call step resolves its callee to the
start of a block (`CallStep`: `m.norm p = .blk b 0`), so such a call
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
byte of its representation with the value it already had, is the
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
  fragments in order.

fn-ptr F5's exposure rule for function pointers (#754) flips
`rebuilt_unexposed` for that witness.
-/

namespace VerifiedCC.C.SemTestsFnPtr

open LeanCFrontend LeanCFrontend.Ast

/-- Every call step calls through a pointer to the start of a block. -/
theorem callStep_blk {L : Linked} {E : EnvSpec} {log : List Event} {e : RExpr} {c : ExprCont} {k : Cont}
    {a : Act} {stk : List Frame} {m : Mem} {l : Option Event} {s : State}
    (h : CallStep L E log e c k a stk m l s) :
    ∃ fn args fty gen ty kids r' e' p vs fps b, Plug e (.op (.call fn args fty gen) ty kids) r' e' ∧
      valsOf kids = some (.ptr p :: vs, fps) ∧ m.norm p = .blk b 0 := by
  cases h <;> exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›⟩

/-- **A call through a function pointer with empty provenance** (`.addr
a`: no block, as for an address the environment supplied of a function
the units neither refer to nor were given), its operand evaluated, has
no call step: `Step.callUB` makes it undefined. -/
theorem anon_call_ub {L : Linked} {E : EnvSpec} {log : List Event} {c : ExprCont} {k : Cont}
    {act : Act} {stk : List Frame} {m : Mem} {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen}
    {ty : QualType} {a fp} :
    ¬ ∃ l s, CallStep L E log (.op (.call fn args fty gen) ty [.val (.ptr (.addr a)) fp]) c k act stk m l s := by
  rintro ⟨l, s, h⟩
  obtain ⟨_, _, _, _, _, kids, _, _, p, vs, fps, b, hp, hv, hn⟩ := callStep_blk h
  cases hp with
  | here =>
    simp only [valsOf, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
    obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn
  | kid hi hk =>
    have hm := List.mem_of_getElem? hi
    simp only [List.mem_singleton] at hm
    subst hm
    cases hk

/-- **A call through a function pointer with empty provenance goes
`wrong`**, its operand evaluated (`Step.callUB`). -/
theorem anon_call_wrong {L : Linked} {E : EnvSpec} {log : List Event} {c : ExprCont} {k : Cont}
    {act : Act} {stk : List Frame} {m : Mem} {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen}
    {ty : QualType} {a fp} :
    Step L E log (.expr (.op (.call fn args fty gen) ty [.val (.ptr (.addr a)) fp]) c k act stk m) none .wrong := by
  have hn : ∀ b, m.norm (.addr a) ≠ .blk b 0 := by intro b; simp [Mem.norm]
  refine Step.callUB (@Plug.here _ (.op (.call fn args fty gen) ty [.val (.ptr (.addr a)) fp])) ?_ ?_ ?_ ?_ anon_call_ub (by simp [RExpr.rmwOpen, heldRead, rmwOpenList])
  · rintro ⟨_, _, _, b, _, hv, -, h, -⟩
    simp only [valsOf, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
    obtain ⟨⟨rfl, -⟩, -⟩ := hv
    exact hn b h
  · rintro ⟨_, _, _, b, _, _, _, _, _, hv, -, h, -⟩
    simp only [valsOf, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
    obtain ⟨⟨rfl, -⟩, -⟩ := hv
    exact hn b h
  · refine ⟨Or.inr ?_, ?_⟩
    · rintro ⟨_, _, _, b, _, hv, -, h, -⟩
      simp only [valsOf, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
      obtain ⟨⟨rfl, -⟩, -⟩ := hv
      exact hn b h
    · rintro ⟨_, _, _, b, _, _, _, _, _, hv, -, h, -⟩
      simp only [valsOf, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
      obtain ⟨⟨rfl, -⟩, -⟩ := hv
      exact hn b h
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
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

theorem noFunExposed_revealFrags {m m' : Mem} {bs} (h : NoFunExposed m) (hr : Mem.RevealFrags m bs m') :
    NoFunExposed m' := by
  induction hr with
  | nil => exact h
  | fragLive _ hp _ ih => exact ih (noFunExposed_revealPtr h hp)
  | fragDead _ _ ih => exact ih h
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

end VerifiedCC.C.SemTestsFnPtr
