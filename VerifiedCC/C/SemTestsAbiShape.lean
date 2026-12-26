/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Closed

/-!
# Semantics tests of the ABI relation's C side (decision 50, PR C1)

The rules docs/design/ABI-MATCH.md, section 4, gives the C semantics, one
test or a positive and a negative one each, as `scripts/mutation_check.py`
checks (docs/design/MUTATIONS.md, *The ABI relation's C side*). Like
`SemTests.lean`, they import only the definitions.

* the shape rule for a call in (`CallInShape`): `callIn_no_target` (where
  no function may be called, at a static function's address say, a call
  in with any arguments is a violation),
  `callIn_arity_impossible` (at a covered definition, as many arguments
  as parameters, after a result returned in memory's address), `callIn_ptr_unread` and `callIn_float_unread` (an
  argument the environment did not pass has the shape of its slot, a
  pointer's 64 INTEGER bits, a `float`'s 32 SSE bits, and is a
  violation);
* `callInUncovered`: `callInUncovered_covered` (no violation at a covered
  definition), `callInUncovered_no_target` (nor where no function may be
  called), `callInUncovered_impossible_ops` (nor when a read disagrees
  with memory), `callInUncovered_bad_ops` (operations the environment may
  not make are a violation there too);
* the call-in steps need a covered definition: `callIn_uncovered_no_step`;
* the shape rule for a return (`RetShape`): `extRet_void_violation` (a
  `void` call returns no value), `extRet_missing_impossible` (a value
  call returns one), `extRet_no_pending_violation` (with the empty stack,
  an `extRet` whose result, if any, is not `unread` and whose operations
  `Mem.EnvOps` permits is a violation; by `RetShape` and `EnvViolation`
  so is one with an `asm` block at the head), `extRet_atomic_result` (an atomic result
  has its non-atomic type's shape), `extRet_agg_violation` (a structure
  result has its size's shape), `extRet_incomplete_enum` (an incomplete
  enumerated type has none), `extRet_packed_enum` (a complete one has
  its compatible type's), `extRet_bool_invalid` (a well-shaped result
  that is no value of the type is a violation, a wrong width impossible);
* only a call in's arguments may be unread: `extRet_unread_impossible`,
  `asmRet_unread_impossible`.
-/

namespace VerifiedCC.C.SemTestsAbiShape

open LeanCFrontend LeanCFrontend.Ast

abbrev T : Target := Target.x86_64_linux

variable (log : List Event)

/-- `fa`'s one target in `m` is `u`'s definition `d`, `body`. For the
memory a call in's target is judged in, see `EnvViolation`'s arms (issue
#487). -/
def OneTarget (L : Linked) (m : Mem) (fa u : Nat) (d : FunctionDecl) (body : FunctionBody) : Prop :=
  CallInTarget L m fa u d body ∧ ∀ u' d' body', CallInTarget L m fa u' d' body' → u' = u ∧ d' = d ∧ body' = body

/-! ### The shape rule for a call in -/

/-- **Where no function may be called, any arguments are a violation**: a
call in there (the middle of a function, or a static function's address
the environment never saw) with operations the environment keeps is its
violation, whatever arguments it carries. -/
theorem callIn_no_target (L : Linked) (E : EnvSpec) {stk m m₁ fa ops lo top}
    (hops : m.EnvOps (E.area log) ops m₁) (hn : ¬ ∃ u d body, CallInTarget L m₁ fa u d body) (args : List AbiVal) :
    EnvViolation L E log stk m (.callIn fa args ops lo top) :=
  .inr ⟨m₁, hops, .inl hn, .inr (.inl hn)⟩

/-- **At a covered definition, one argument per parameter** (after a
result returned in memory's address, `inShapes`): a call in with none to
a definition of one parameter is impossible, not a violation. -/
theorem callIn_arity_impossible (L : Linked) (E : EnvSpec) {stk m fa ops u d body}
    (ht : OneTarget L m fa u d body) (hops : ∀ m₁, m.EnvOps (E.area log) ops m₁ → OneTarget L m₁ fa u d body)
    (hp : body.params.size = 1) :
    ¬ EnvViolation L E log stk m (.callIn fa [] ops 0 0) := by
  have key : ∀ m', OneTarget L m' fa u d body → ¬ CallInShape L m' fa [] := by
    rintro m' ⟨ht, huniq⟩ (hn | ⟨u', d', body', h, -, hsh⟩)
    · exact hn ⟨_, _, _, ht⟩
    · obtain ⟨rfl, rfl, rfl⟩ := huniq _ _ _ h
      have := congrArg List.length hsh
      simp only [inShapes] at this
      split at this <;> simp [hp] at this
  rintro (⟨hsh, -⟩ | ⟨m₁, h₁, hsh, -⟩)
  · exact key m ht hsh
  · exact key m₁ (hops m₁ h₁) hsh

/-- **A pointer argument the environment did not pass** has the shape of
the slot, 64 INTEGER bits, and is its violation: no value is read from
it. -/
theorem callIn_ptr_unread (L : Linked) (E : EnvSpec) {stk m m₁ fa ops u d body} (q : QualType)
    (hops : m.EnvOps (E.area log) ops m₁) (ht : CallInTarget L m₁ fa u d body)
    (hcov : DefCovered L.target (L.comps u) (L.enums u) d.type body = true)
    (hr : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false)
    (hp : body.params.toList.map (·.incoming.ty.nonAtomic) = [.pointer q]) :
    EnvViolation L E log stk m (.callIn fa [.unread false 64] ops 0 0) := by
  refine .inr ⟨m₁, hops, .inr ⟨u, d, body, ht, hcov, ?_⟩, .inr (.inr (.inl ⟨u, d, body, ht, ?_⟩))⟩
  · rw [inShapes, hr, if_neg Bool.false_ne_true, List.nil_append, show (fun p : Param => tyShape L.target (L.comps u) (L.enums u) p.incoming.ty.nonAtomic) =
        tyShape L.target (L.comps u) (L.enums u) ∘ (·.incoming.ty.nonAtomic) from rfl, ← List.map_map, hp]
    rfl
  · rintro ⟨m₂, vs, dest, ⟨-, hl⟩ | ⟨hm⟩⟩
    rotate_left; · exact absurd hm (by simp [hr])
    rw [hp] at hl
    cases hl with
    | cons h _ => cases h

/-- **A `float` argument the environment did not pass** has the shape of
the slot, 32 SSE bits, and is its violation. -/
theorem callIn_float_unread (L : Linked) (hT : L.target = T) (E : EnvSpec) {stk m m₁ fa ops u d body}
    (hops : m.EnvOps (E.area log) ops m₁) (ht : CallInTarget L m₁ fa u d body)
    (hcov : DefCovered L.target (L.comps u) (L.enums u) d.type body = true)
    (hr : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false)
    (hp : body.params.toList.map (·.incoming.ty.nonAtomic) = [.float .float]) :
    EnvViolation L E log stk m (.callIn fa [.unread true 32] ops 0 0) := by
  refine .inr ⟨m₁, hops, .inr ⟨u, d, body, ht, hcov, ?_⟩, .inr (.inr (.inl ⟨u, d, body, ht, ?_⟩))⟩
  · rw [inShapes, hr, if_neg Bool.false_ne_true, List.nil_append, show (fun p : Param => tyShape L.target (L.comps u) (L.enums u) p.incoming.ty.nonAtomic) =
        tyShape L.target (L.comps u) (L.enums u) ∘ (·.incoming.ty.nonAtomic) from rfl, ← List.map_map, hp, hT]
    rfl
  · rintro ⟨m₂, vs, dest, ⟨-, hl⟩ | ⟨hm⟩⟩
    rotate_left; · exact absurd hm (by simp [hr])
    rw [hp] at hl
    cases hl with
    | cons h _ => cases h

/-- **Negative for `EnvRespOK`'s call-in payload** (see `EnvRespOK`
and `OfAbiList`; issue #309; with permitted operations, see
`callIn_ptr_unread`). -/
theorem callIn_unread_not_respOK (L : Linked) {stk m fa ops u d body} (q : QualType)
    (huniq : ∀ u' d' body', CallInTarget L m fa u' d' body' → u' = u ∧ d' = d ∧ body' = body)
    (_ht : CallInTarget L m fa u d body) (_hcov : DefCovered L.target (L.comps u) (L.enums u) d.type body = true)
    (hr : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false)
    (hp : body.params.toList.map (·.incoming.ty.nonAtomic) = [.pointer q]) :
    ¬ EnvRespOK L stk m (.callIn fa [.unread false 64] ops 0 0) := by
  rintro ⟨u', d', body', h, -, -, hdec⟩
  obtain ⟨rfl, rfl, rfl⟩ := huniq _ _ _ h
  simp only [InArgsDecode, hr, Bool.false_eq_true, ↓reduceIte] at hdec
  obtain ⟨m₂, vs, hdec⟩ := hdec
  rw [hp] at hdec
  cases hdec with
  | cons h _ => cases h

/-! ### Calls in outside the domain -/

/-- **A covered definition's call in is never `callInUncovered`**: that
event is no violation there, so it is impossible. The target is the
covered definition after every prefix of the operations the environment
may make (the empty one included), where `EnvViolation` judges it. -/
theorem callInUncovered_covered (L : Linked) (E : EnvSpec) {stk m fa ops u d body}
    (hops : ∀ ops₁ ops₂ m₁, ops = ops₁ ++ ops₂ → m.EnvOps (E.area log) ops₁ m₁ → OneTarget L m₁ fa u d body)
    (hcov : DefCovered L.target (L.comps u) (L.enums u) d.type body = true) :
    ¬ EnvViolation L E log stk m (.callInUncovered fa ops) := by
  have key : ∀ m', OneTarget L m' fa u d body →
      ¬ ∃ u' d' body', CallInTarget L m' fa u' d' body' ∧
        DefCovered L.target (L.comps u') (L.enums u') d'.type body' = false := by
    rintro m' ⟨-, huniq⟩ ⟨u', d', body', h, hc⟩
    obtain ⟨rfl, rfl, rfl⟩ := huniq _ _ _ h
    rw [hcov] at hc
    cases hc
  rintro (⟨ops₁, ops₂, m₁, he, h₁, h, -⟩ | ⟨m₁, h₁, h⟩)
  · exact key m₁ (hops ops₁ ops₂ m₁ he h₁) h
  · exact key m₁ (hops ops [] m₁ (List.append_nil _).symm h₁) h

/-- **Nor is it at an address where no function may be called**, after
any prefix of the operations the environment may make (the empty one
included): there a call in whose operations are admissible (permitted,
or not permitted after a permitted prefix) is a `callIn` violation
(`callIn_no_target`); one whose read disagrees with memory is impossible
under either label. -/
theorem callInUncovered_no_target (L : Linked) (E : EnvSpec) {stk m fa ops}
    (hops : ∀ ops₁ ops₂ m₁, ops = ops₁ ++ ops₂ → m.EnvOps (E.area log) ops₁ m₁ →
      ¬ ∃ u d body, CallInTarget L m₁ fa u d body) :
    ¬ EnvViolation L E log stk m (.callInUncovered fa ops) := by
  rintro (⟨ops₁, ops₂, m₁, he, h₁, ⟨u, d, body, h, -⟩, -⟩ | ⟨m₁, h₁, u, d, body, h, -⟩)
  · exact hops ops₁ ops₂ m₁ he h₁ ⟨u, d, body, h⟩
  · exact hops ops [] m₁ (List.append_nil _).symm h₁ ⟨u, d, body, h⟩

/-- Operations the environment may make (`Mem.EnvOps`), then ones it may
not (`Mem.EnvBadOps`), are ones it may not. -/
theorem envBadOps_append {A : Nat → Prop} {m m₁ : Mem} {ops₁ ops₂ : List EnvOp}
    (h₁ : m.EnvOps A ops₁ m₁) (h₂ : m₁.EnvBadOps A ops₂) : m.EnvBadOps A (ops₁ ++ ops₂) := by
  induction h₁ with
  | nil => exact h₂
  | read hr _ ih => exact .read hr (ih h₂)
  | write hs hw _ ih => exact .write hs hw (ih h₂)
  | alloc hn ha hb hv hk _ ih => exact .alloc hn ha hb hv hk (ih h₂)
  | free hb hal ho hr _ ih => exact .free hb hal ho hr (ih h₂)
  | output _ ih => exact .output (ih h₂)
  | input _ ih => exact .input (ih h₂)
  | loaderWrite h0 hb hd hal ho hw _ ih => exact .loaderWrite h0 hb hd hal ho hw (ih h₂)
  | handoff hl hh _ ih => exact .handoff hl hh (ih h₂)

/-- **Nor when the operations are neither permitted nor a violation** (a
read that disagrees with memory), even at an uncovered definition: no
`EnvViolation` arm applies, and `envRespOps` keeps `.callInUncovered` out
of `Step.envPlaceUB`, so such a call in is impossible. -/
theorem callInUncovered_impossible_ops (L : Linked) (E : EnvSpec) {stk m fa ops u d body}
    (_ht : CallInTarget L m fa u d body) (_hnc : DefCovered L.target (L.comps u) (L.enums u) d.type body = false)
    (hnb : ¬ m.EnvBadOps (E.area log) ops) (hno : ∀ m₁, ¬ m.EnvOps (E.area log) ops m₁) :
    ¬ EnvViolation L E log stk m (.callInUncovered fa ops) := by
  rintro (⟨ops₁, ops₂, m₁, rfl, h₁, -, hb⟩ | ⟨m₁, h, -⟩)
  · exact hnb (envBadOps_append h₁ hb)
  · exact hno m₁ h

/-- **Operations the environment may not make are a violation** at a
definition that is not covered, too: the call in goes to `.envWrong`. -/
theorem callInUncovered_bad_ops (L : Linked) (E : EnvSpec) {stk m fa ops u d body}
    (ht : CallInTarget L m fa u d body) (hnc : DefCovered L.target (L.comps u) (L.enums u) d.type body = false)
    (hb : m.EnvBadOps (E.area log) ops) :
    Step L E log (.wait stk m) (some (.callInUncovered fa ops)) .envWrong :=
  .envBad (.inl ⟨[], ops, m, rfl, .nil, ⟨u, d, body, ht, hnc⟩, hb⟩)

/-- **No step enters a definition that is not covered, or is undefined
there**: every step on a `callIn` event at such an address is the
environment's violation (`Step.callIn`, `Step.callInVol` and
`Step.callInUB` need `DefCovered`, of the target after the operations;
`Step.envPlaceUB`, of the target before them). -/
theorem callIn_uncovered_no_step (L : Linked) (E : EnvSpec) {stk m fa args ops lo top s}
    (hnc : ∀ u d body, CallInTarget L m fa u d body →
      DefCovered L.target (L.comps u) (L.enums u) d.type body = false)
    (hnc₁ : ∀ m₁, m.EnvOps (E.area log) ops m₁ → ∀ u d body, CallInTarget L m₁ fa u d body →
      DefCovered L.target (L.comps u) (L.enums u) d.type body = false)
    (h : Step L E log (.wait stk m) (some (.callIn fa args ops lo top)) s) : s = .envWrong := by
  cases h with
  | callIn _ ht hc hops => rw [hnc₁ _ hops _ _ _ ht] at hc; cases hc
  | callInVol _ ht hc hops => rw [hnc₁ _ hops _ _ _ ht] at hc; cases hc
  | callInUB _ ht hc hops => rw [hnc₁ _ hops _ _ _ ht] at hc; cases hc
  | envBad => rfl
  | asmBad => rfl
  | envPlaceUB _ _ hcov =>
    obtain ⟨u, d, body, ht, hc, -⟩ := hcov; rw [hnc _ _ _ ht] at hc; cases hc

/-! ### The shape rule for a return -/

/-- **A `void` call returns no value**: such a return the contract forbids
is the environment's violation. -/
theorem extRet_void_violation (L : Linked) (E : EnvSpec) {f args hist rt e c k a stk m m₁ ops}
    (hrt : rt.ty = .void) (hops : m.EnvOps (E.area log) ops m₁)
    (hc : ¬ (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args (Event.eraseLog hist) m.lastView m.sharedView (.extRet none ops)) :
    EnvViolation L E log (.pending f args hist rt e c k a :: stk) m (.extRet none ops) := by
  obtain ⟨t, qs, w⟩ := rt
  cases hrt
  exact ⟨trivial, .inr ⟨m₁, hops, .inr (.inl hc)⟩⟩

/-- **A call of a value returns one**: a return without a value from an
`int` call is impossible, not a violation, whatever the contract says. -/
theorem extRet_missing_impossible (L : Linked) (E : EnvSpec) {f args hist rt e c k a stk m ops}
    (hrt : rt.ty = .int .int) :
    ¬ EnvViolation L E log (.pending f args hist rt e c k a :: stk) m (.extRet none ops) := by
  obtain ⟨t, qs, w⟩ := rt
  cases hrt
  exact fun h => h.1

/-- **With nothing pending, an `extRet` whose operations `Mem.EnvOps`
permits is a violation**, whatever it carries, but an `unread` result
(`extRet_unread_impossible`). The same holds with an `asm` block at the
head of the stack, even above a suspended external call (`RetShape`,
`EnvViolation`); this test takes the empty stack. -/
theorem extRet_no_pending_violation (L : Linked) (E : EnvSpec) {m m₁ ops} (r : Option AbiVal)
    (hr : ∀ v ∈ r.toList, v.isUnread = false) (hops : m.EnvOps (E.area log) ops m₁) :
    EnvViolation L E log [] m (.extRet r ops) := by
  refine ⟨?_, .inr ⟨m₁, hops, .inl (fun _ _ _ _ _ _ _ _ _ h => by cases h)⟩⟩
  rcases r with _ | ((_ | _) | (_ | _) | _ | _) <;> first | trivial | simp [AbiVal.isUnread] at hr

/-- **An atomic result has its non-atomic type's shape**: a 32-bit return
from an `_Atomic int` call that the contract forbids is the environment's
violation. -/
theorem extRet_atomic_result (L : Linked) (hT : L.target = T) (E : EnvSpec) {f args hist e c k a stk m m₁ ops}
    (hops : m.EnvOps (E.area log) ops m₁)
    (hc : ¬ (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args (Event.eraseLog hist) m.lastView m.sharedView (.extRet (some (.mk 32 0)) ops)) :
    EnvViolation L E log (.pending f args hist (.mk (.atomic (.int .int) 4 4) {} none) e c k a :: stk) m
      (.extRet (some (.mk 32 0)) ops) := by
  refine ⟨?_, .inr ⟨m₁, hops, .inr (.inl hc)⟩⟩
  show tyShape L.target (L.comps a.unit) (L.enums a.unit) (.int .int) = some (.int 32)
  rw [hT]
  rfl

/-- **A structure result has the shape of its size**: a return of its 4
bytes that the contract forbids is the environment's violation. -/
theorem extRet_agg_violation (L : Linked) (E : EnvSpec) {f args hist e c k a stk m m₁ ops} (cid : Nat)
    (hsz : objSize L.target (L.comps a.unit) (L.enums a.unit) (.composite cid) = some 4)
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) (.composite cid) = false) (hops : m.EnvOps (E.area log) ops m₁)
    (hc : ¬ (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args (Event.eraseLog hist) m.lastView m.sharedView (.extRet (some (.agg [0, 0, 0, 0])) ops)) :
    EnvViolation L E log (.pending f args hist (.mk (.composite cid) {} none) e c k a :: stk) m
      (.extRet (some (.agg [0, 0, 0, 0])) ops) := by
  refine ⟨?_, .inr ⟨m₁, hops, .inr (.inl hc)⟩⟩
  show (if retInMem L.target (L.comps a.unit) (L.enums a.unit) (.composite cid) then some (.int 64)
    else tyShape L.target (L.comps a.unit) (L.enums a.unit) (.composite cid)) = some (.agg 4)
  simp [hrm, tyShape, hsz]

/-- **An incomplete enumerated type has no shape**: no return from a call
of one is possible, not even a violation. -/
theorem extRet_incomplete_enum (L : Linked) (E : EnvSpec) {f args hist e c k a stk m ops} (en : Nat)
    (info : EnumInfo) (hes : (L.enums a.unit)[en]? = some info) (hic : info.complete = false) (v : AbiVal) :
    ¬ EnvViolation L E log (.pending f args hist (.mk (.enum en) {} none) e c k a :: stk) m
      (.extRet (some v) ops) := by
  rintro ⟨h₁, -⟩
  cases v <;> first
    | exact h₁
    | (have h₂ : tyShape L.target (L.comps a.unit) (L.enums a.unit) (.enum en) = some _ := h₁
       simp [tyShape, hes, hic] at h₂)

/-- **A complete enumerated type has its compatible type's shape**: a
one-byte return from a call of a packed enumeration (compatible type
`unsigned char`) that the contract forbids is the environment's
violation. -/
theorem extRet_packed_enum (L : Linked) (hT : L.target = T) (E : EnvSpec) {f args hist e c k a stk m m₁ ops}
    (en : Nat) (info : EnumInfo) (hes : (L.enums a.unit)[en]? = some info) (hco : info.complete = true)
    (hk : info.compatible = .uchar) (hops : m.EnvOps (E.area log) ops m₁)
    (hc : ¬ (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args (Event.eraseLog hist) m.lastView m.sharedView (.extRet (some (.mk 8 7)) ops)) :
    EnvViolation L E log (.pending f args hist (.mk (.enum en) {} none) e c k a :: stk) m
      (.extRet (some (.mk 8 7)) ops) := by
  refine ⟨?_, .inr ⟨m₁, hops, .inr (.inl hc)⟩⟩
  show tyShape L.target (L.comps a.unit) (L.enums a.unit) (.enum en) = some (.int 8)
  simp only [tyShape, hes, hco, hk, ↓reduceIte, hT]
  rfl

/-- **A well-shaped result that is no value of the type is a violation**:
a `_Bool` call that the environment answers with 8 bits holding 2, with
no operations and a contract that allows it, goes to `.envWrong`; with 32
bits the answer does not have the result's shape, and is impossible. -/
theorem extRet_bool_invalid (L : Linked) (hT : L.target = T) (E : EnvSpec) {f args hist e c k a stk m}
    (hc : (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args (Event.eraseLog hist) m.lastView m.sharedView (.extRet (some (.mk 8 2)) [])) :
    Step L E log (.wait (.pending f args hist (.mk (.int .bool) {} none) e c k a :: stk) m)
      (some (.extRet (some (.mk 8 2)) [])) .envWrong ∧
    ¬ EnvViolation L E log (.pending f args hist (.mk (.int .bool) {} none) e c k a :: stk) m
      (.extRet (some (.mk 32 2)) []) := by
  have hno : ∀ cs es m₂ v, ¬ OfAbiRet L cs es m (.int .bool) (some (.mk 8 2)) m₂ v := by
    intro cs es m₂ v h
    cases h with
    | val h =>
      generalize hav : AbiVal.mk 8 2 = av at h
      cases h with
      | int hk => exact hk rfl
      | bool hv => cases hav; exact absurd hv (by decide)
  refine ⟨.envBad ⟨?_, .inr ⟨m, .nil, .inr (.inr (.inl ⟨f, args, hist, _, e, c, k, a, stk, rfl, ?_⟩))⟩⟩, ?_⟩
  · show tyShape L.target (L.comps a.unit) (L.enums a.unit) (.int .bool) = some (.int 8)
    rfl
  · rintro ⟨m₂, v, h⟩
    exact hno _ _ _ _ h
  · rintro ⟨h, -⟩
    have h₁ : tyShape L.target (L.comps a.unit) (L.enums a.unit) (.int .bool) = some (.int 32) := h
    cases h₁

/-! ### Only a call in's arguments may be unread -/

/-- **A result is never unread**: it comes in registers, so a return with
an `unread` result is impossible, whatever the stack: with or without a
pending call, and with an `asm` block at the head, also above a
suspended external call (`RetShape` rejects it first). -/
theorem extRet_unread_impossible (L : Linked) (E : EnvSpec) {stk m ops} (isSse : Bool) (w : Nat) :
    ¬ EnvViolation L E log stk m (.extRet (some (.unread isSse w)) ops) := by
  rintro ⟨h, -⟩
  unfold RetShape at h
  exact h

/-- **Nor is an `asm` block's output**: an end with an `unread` output is
impossible, with or without a pending block. -/
theorem asmRet_unread_impossible (L : Linked) (E : EnvSpec) {stk m ops l} (isSse : Bool) (w : Nat)
    (outs : List AbiVal) :
    ¬ AsmViolation L E log stk m (.asmRet (.unread isSse w :: outs) ops l) := by
  rintro ⟨h, -⟩
  simp [AbiVal.isUnread] at h

/-! ### The layout witness is not the contracts' (#645, PR B) -/

/-- Erasing the witnesses commutes with the projection of the history
(`histViewOf` changes only `retOut`s, `Event.erase` keeps them). -/
theorem eraseLog_histViewOf (ms : List (Nat → Prop)) (log : List Event) :
    Event.eraseLog (histViewOf ms log) = histViewOf ms (Event.eraseLog log) := by
  induction log generalizing ms with
  | nil => cases ms <;> rfl
  | cons e t ih => cases e <;> cases ms <;> simp only [histViewOf, Event.eraseLog_cons, Event.erase, ih]

/-- **A contract judges a call in the same whatever its layout witness**,
and whatever the witnesses of the trace before it: `ContractOK` gives
the contracts the erased events (`Event.erase`, `Event.eraseLog`). -/
theorem contractOK_callIn_witness (L : Linked) (E : EnvSpec) (log' : List Event) (V : Mem)
    (stk : List Frame) (fa : Nat) (args : List AbiVal) (ops : List EnvOp) (lo lo' w w' : Nat)
    (hl' : Event.eraseLog log = Event.eraseLog log') :
    ContractOK L E log V stk (.callIn fa args ops lo w) ↔ ContractOK L E log' V stk (.callIn fa args ops lo' w') := by
  have hl : Event.eraseLog (V.histView log) = Event.eraseLog (V.histView log') := by
    simp only [Mem.histView, eraseLog_histViewOf, hl']
  match stk with
  | [] => simp [ContractOK, hl]
  | .pending .. :: _ => simp [ContractOK, hl]
  | .asm .. :: _ => simp [ContractOK, hl, asmRespOK]
  | .internal .. :: _ => simp [ContractOK]

/-- Two traces that differ only in a call out's witness are one trace to
the contracts. -/
theorem eraseLog_extCall_witness :
    Event.eraseLog [.extCall "f" [.mk 32 1] 0x1090, .extRet none []] =
      Event.eraseLog [.extCall "f" [.mk 32 1] 0x2000, .extRet none []] := rfl

/-- **A pending call's or an `asm` block's history is judged erased**:
two histories that differ only in witnesses, a callback's stack bottom
and top, each pair arbitrary, give the same verdict (`ContractOK`'s
`Event.eraseLog hist`). -/
theorem contractOK_hist_witness (L : Linked) (E : EnvSpec) (V : Mem) (f : String) (args : List AbiVal)
    (rt : QualType) (e : RExpr) (c : ExprCont) (k : Cont) (a : Act) (rest : List Frame) (ev : Event)
    (lo top lo' top' : Nat) :
    ContractOK L E log V (.pending f args [.callIn 0x40 [] [] lo top, .retOut none fun _ => none] rt e c k a :: rest) ev ↔
      ContractOK L E log V (.pending f args [.callIn 0x40 [] [] lo' top', .retOut none fun _ => none] rt e c k a :: rest) ev := by
  simp [ContractOK, Event.eraseLog]

/-- The same for an `asm` block. -/
theorem contractOK_asm_hist_witness (L : Linked) (E : EnvSpec) (V : Mem) (info : AsmInfo)
    (ins : List (Option AbiVal)) (rs : List AsmRegion) (ds : List (Ptr × QualType)) (k : Cont) (a : Act)
    (rest : List Frame) (ev : Event) (lo top lo' top' : Nat) :
    ContractOK L E log V (.asm info ins [.callIn 0x40 [] [] lo top] rs ds k a :: rest) ev ↔
      ContractOK L E log V (.asm info ins [.callIn 0x40 [] [] lo' top'] rs ds k a :: rest) ev := by
  simp [ContractOK, Event.eraseLog]

/-- ... and the history the contract sees is the erased one, with the
callback's witnesses zeroed: for a pending call ... -/
theorem contractOK_hist_erased (L : Linked) (E : EnvSpec) (V : Mem) (f : String) (args : List AbiVal)
    (rt : QualType) (e : RExpr) (c : ExprCont) (k : Cont) (a : Act) (rest : List Frame) (ev : Event)
    (lo top : Nat) :
    ContractOK L E log V (.pending f args [.callIn 0x40 [] [] lo top] rt e c k a :: rest) ev ↔
      (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (V.histView log)) args [.callIn 0x40 [] [] 0 0] V.lastView V.sharedView ev.erase := by
  simp [ContractOK, Event.eraseLog, Event.erase]

/-- ... and for an `asm` block. -/
theorem contractOK_asm_hist_erased (L : Linked) (E : EnvSpec) (V : Mem) (info : AsmInfo)
    (ins : List (Option AbiVal)) (rs : List AsmRegion) (ds : List (Ptr × QualType)) (k : Cont) (a : Act)
    (rest : List Frame) (ev : Event) (lo top : Nat) :
    ContractOK L E log V (.asm info ins [.callIn 0x40 [] [] lo top] rs ds k a :: rest) ev ↔
      (E.asm info).allowed (Event.eraseLog (V.histView log)) ins [.callIn 0x40 [] [] 0 0] ev.erase ∧
        asmRespOK (asmMemory info) ev := by
  simp [ContractOK, Event.eraseLog, Event.erase]

end VerifiedCC.C.SemTestsAbiShape
