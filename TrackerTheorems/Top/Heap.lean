/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Top.Realize

/-!
# Responses to `putchar`, `getchar`, `malloc` and `free` at a call in any position

`GBase.exec_of_respond` (`TrackerTheorems/Top/Realize.lean`) asks for a
response at each waiting state of `main`'s derivation that it meets on
its path, which starts at the call in at `main`'s grid address with no
operations and the empty image area, with `Good` and the path property
`Z` there. `putW_good` and `getW_good` answer calls whose operand is the
whole suspended expression. A row's calls are often inside a larger one
(`p = (int *)malloc(n)`, `return putchar(c) != EOF;`), where the return
fills the call's hole (`PlugRet`, `Step.extRet`). The wait predicate here
(`LibWait`) admits a hole at any position the return can fill.

The responses:
* `putchar`: the successful one (the byte written; `putWx_good`). Its
  contract also admits `EOF`, which this path does not take.
* `getchar`: the one the contract fixes, the next byte of the world's
  input or `EOF` at its end (`getWx_good`).
* `malloc`: the contract leaves the placement to the environment, and a
  placement exists only where there is room, which depends on the
  startup and on the placements the path chose earlier. So the room is
  not a fact of every waiting state: `MallocRoom Z L E c` is a nonzero
  request, a nonzero 16-aligned address `p` with the allocation of the
  request there (`Mem.EnvOps` of `[.alloc p n]` outside `E`'s area, which
  holds the placement conditions, `ValidAddr` and `KeepsBound`), a
  pointer `Mem.IntToPtr` gives for `p` in the memory after it (possibly
  an ambiguous one), and the path property `Z` at every state that
  response leads to other than an environment breach (`mallocWx_good`).
  A row proves it (`HeapRow.room`, `TrackerTheorems/Top/CanonIO.lean`)
  at every wait of `F.Wt` at the grid symbols with the empty image area
  that has `Good`, `Z` and `MallocW`, choosing the response at each such
  wait; `Z` is an invariant from a fixed startup, closed under the other
  transitions.
* `free`: for a null argument no operation, else the release of the
  environment's heap block at the argument's address. `FreeW` carries
  the facts of the waiting memory `EnvOps.free` needs (a live block of
  the environment's heap at that address); the provenance and allocation
  history (a live `malloc` block) are `Libc.free`'s `pre`, checked at the
  call (`freeWx_good`).
Each response keeps `Good`: it appends an `extRet`, which fails no output
call (`putchar`'s is successful) and is no call out, so every call out's
witness stays `0`, and the state after it is an expression with no
pending emission (`EmitOK`); separately, the call's witness `0` leaves
no announcement in the range below it (`not_retBreach_zero`), which the
return needs.
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common VerifiedCC.Proof.CallSpec

/-- **A state waiting in a call of `sym`**: the innermost frame a pending
call of `sym` whose ABI arguments, result type and memory have `P`, the
call's hole at a position its return fills (`PlugRet`, for every
value), and the last event of the trace a call out of the same symbol
`sym` (whose arguments the call step makes the pending call's). -/
def LibWait (sym : String) (P : List AbiVal → QualType → Mem → Prop) (c : State × List Event) : Prop :=
  (∃ args hist rt e fp c' k a stk m, c.1 = .wait (.pending sym args hist rt e c' k a :: stk) m ∧
    (∀ v, ∃ e', PlugRet e (.hole fp) (.val v fp.settleCall) e') ∧ P args rt m) ∧
  ∃ p args sp, c.2 = p ++ [.extCall sym args sp]

/-- A call of `putchar`: one 32-bit ABI argument, the result type `int` as
`rt.ty.nonAtomic`. -/
abbrev PutWx := LibWait "putchar" fun args rt _ => (∃ cv, args = [.mk 32 cv]) ∧ rt.ty.nonAtomic = .int .int

/-- A call of `getchar`: no argument, the result type `int` as
`rt.ty.nonAtomic`. -/
abbrev GetWx := LibWait "getchar" fun args rt _ => args = [] ∧ rt.ty.nonAtomic = .int .int

/-- A call of `malloc`: one 64-bit ABI argument, the result type, as
`rt.ty.nonAtomic`, a pointer to an object type (the call step checks it
against `malloc`'s prototype, `void *malloc(size_t)`). -/
abbrev MallocW := LibWait "malloc" fun args rt _ =>
  (∃ n, args = [.mk 64 n]) ∧ ∃ q, rt.ty.nonAtomic = .pointer q ∧ ∀ f, q.ty ≠ .function f

/-- A call of `free`: one 64-bit ABI argument, the result type `void` as
`rt.ty.nonAtomic`, and the
argument null or the address of a live block of the environment's heap
in the waiting memory. -/
abbrev FreeW := LibWait "free" fun args rt m => ∃ x : BitVec 64, args = [.mk 64 x] ∧ rt.ty.nonAtomic = .void ∧
  (x = 0 ∨ ∃ b blk, m.blocks b = some blk ∧ blk.alive ∧ blk.owner = .envHeap ∧ blk.addr = some x.toNat)

/-- A state waiting in a call of a function of `W.libc` waits in a
pending call of the world's library. -/
theorem libWait_callW {W : World} {fn : LibFn} (hW : fn ∈ W.libc) {P} {c : State × List Event}
    (h : LibWait fn.name P c) : CallW W c := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, hs, -⟩, p, args, sp, hp⟩ := h
  exact ⟨⟨_, _, _, _, _, _, _, _, _, _, hs⟩, p, fn.name, _, _, [], by simpa using hp, ⟨fn, hW, rfl⟩, by simp⟩

/-- **Room for the `malloc` call the state waits in**, in the link `L`
and the environment `E`, with the path property `Z` after the response:
the request `n` is nonzero, and some nonzero 16-aligned address `p` has
the allocation of `n` bytes there (`Mem.EnvOps` of `[.alloc p n]` outside
`E`'s area, to some `m₁`, in which `p` converts to some pointer,
`Mem.IntToPtr`, possibly an ambiguous one), and every state the response
with that allocation leads to, other than an environment breach, has
`Z`. -/
def MallocRoom (Z : State × List Event → Prop) (L : Linked) (E : EnvSpec) (c : State × List Event) : Prop :=
  ∃ n : BitVec 64, ∃ hist rt e c' k a stk m,
    c.1 = .wait (.pending "malloc" [.mk 64 n] hist rt e c' k a :: stk) m ∧ n ≠ 0 ∧
    ∃ p : BitVec 64, p ≠ 0 ∧ p.toNat % 16 = 0 ∧
      (∃ m₁, m.EnvOps (E.area c.2) [.alloc p.toNat n.toNat] m₁ ∧ ∃ r, m₁.IntToPtr p r) ∧
      ∀ c'', (openLTS L E).step c (some (.extRet (some (.mk 64 p)) [.alloc p.toNat n.toNat])) c'' →
        ¬ (openLTS L E).envBad c'' → Z c''

/-- No announcement meets the range below a call out of witness `0`. -/
theorem not_retBreach_zero {p : List Event} {f : String} {args : List AbiVal} (m : Mem) :
    ¬ RetBreach (p ++ [.extCall f args 0]) m := by
  unfold RetBreach activeCalls
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, ActiveCall.next]
  split
  · rename_i h; split at h
    · cases h; exact Mem.not_envMeets_zero _ _
    · cases h
  · exact id

/-! ### The responses -/

section
variable {L : Linked} {E : EnvSpec}

/-- The return's value, for a result not returned in memory. -/
theorem extRetVal_of {m : Mem} {a : Act} {rt : QualType} {r : Option AbiVal} {m₂ : Mem} {v : Val}
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false)
    (h : OfAbiRet L (L.comps a.unit) (L.enums a.unit) m rt.ty.nonAtomic r m₂ v) : ExtRetVal L m a rt r m₂ v := by
  unfold ExtRetVal; simp only [hrm, Bool.false_eq_true, ↓reduceIte]; exact h

/-- **At a wait in `putchar`, its successful response goes on**, and
keeps `Good`, for `putchar`'s contract or the one that admits reads of
`stdout` (`Libc.putcharS`). -/
theorem putWx_good {c : State × List Event}
    (hE : E.contract "putchar" = Libc.putchar ∨ ∃ so, E.contract "putchar" = Libc.putcharS so)
    (hsz : ∀ es, scalarSize L.target es (.int .int) = some 4) (hw : PutWx c) (hg : Good c) :
    ∃ r ops c', (openLTS L E).step c (some (.extRet r ops)) c' ∧ ¬ (openLTS L E).envBad c' ∧ Good c' := by
  obtain ⟨⟨args, hist, rt, e, fp, c', k, a, fs, m, hs, hpl, ⟨cv, rfl⟩, hrt⟩, p, args', sp, hp⟩ := hw
  rcases c with ⟨s, lg⟩
  simp only at hs hp; subst hs; subst hp
  have hsp : sp = 0 := hg.1.2 _ _ _ (List.mem_append_right _ (List.mem_singleton_self _))
  subst hsp
  have hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false := by
    revert hrt; cases rt.ty <;> simp [retInMem, CType.nonAtomic]
  obtain ⟨v, hof⟩ : ∃ v, ExtRetVal L m a rt (some (.mk 32 ((cv.truncate 8).zeroExtend 32))) m v :=
    ⟨_, extRetVal_of hrm (by rw [hrt]; exact .val (OfAbi.int (n := 4) (by decide) rfl (hsz _)))⟩
  obtain ⟨e', he'⟩ := hpl v
  refine ⟨_, _, (_, _), ⟨.extRet (r := some (.mk 32 ((cv.truncate 8).zeroExtend 32))) (ops := [.output 1 (cv.truncate 8)])
    ?_ (.output .nil) hof he' (not_retBreach_zero _), rfl⟩, by simp [openLTS], ?_⟩
  · rcases hE with h | ⟨so, h⟩ <;> rw [h]
    · exact ⟨cv, rfl, _, _, rfl, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨cv, rfl, _, _, rfl, fun op hop => .inl ⟨_, List.mem_singleton.1 hop⟩, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨trOK_snoc hg.1 (scan_single_ok (by simp [reportsError, BitVec.msb_setWidth]) _)
      (fun _ _ _ he => by cases he), trivial⟩

/-- **At a wait in `getchar`, the response its contract fixes goes on**
(the next byte of the input, or `EOF` at its end), and keeps `Good`. -/
theorem getWx_good {c : State × List Event} {inp : List (BitVec 8)}
    (hE : E.contract "getchar" = Libc.getcharFrom inp)
    (hsz : ∀ es, scalarSize L.target es (.int .int) = some 4) (hw : GetWx c) (hg : Good c) :
    ∃ r ops c', (openLTS L E).step c (some (.extRet r ops)) c' ∧ ¬ (openLTS L E).envBad c' ∧ Good c' := by
  obtain ⟨⟨args, hist, rt, e, fp, c', k, a, fs, m, hs, hpl, rfl, hrt⟩, p, args', sp, hp⟩ := hw
  rcases c with ⟨s, lg⟩
  simp only at hs hp; subst hs; subst hp
  have hsp : sp = 0 := hg.1.2 _ _ _ (List.mem_append_right _ (List.mem_singleton_self _))
  subst hsp
  have hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false := by
    revert hrt; cases rt.ty <;> simp [retInMem, CType.nonAtomic]
  have hof : ∀ v : BitVec 32, ∃ v', ExtRetVal L m a rt (some (.mk 32 v)) m v' := fun v =>
    ⟨_, extRetVal_of hrm (by rw [hrt]; exact .val (OfAbi.int (n := 4) (by decide) rfl (hsz _)))⟩
  have hscan : ∀ v ops, (scan (stk [] (p ++ [.extCall "getchar" args' 0])) [.extRet v ops]).2 = false := by
    intro v ops; rw [stk_append]; rfl
  generalize hx : inp[Libc.doneCalls "getchar" (Event.eraseLog (m.histView (p ++ [.extCall "getchar" args' 0])))]? = x
  rcases x with _ | ch
  · obtain ⟨v, hv⟩ := hof Libc.eof
    obtain ⟨e', he'⟩ := hpl v
    refine ⟨_, _, (_, _), ⟨.extRet (r := some (.mk 32 Libc.eof)) (ops := []) ?_ .nil hv he' (not_retBreach_zero _), rfl⟩,
      by simp [openLTS], trOK_snoc hg.1 (hscan _ _) (fun _ _ _ he => by cases he), trivial⟩
    rw [hE]; exact ⟨rfl, by rw [hx]⟩
  · obtain ⟨v, hv⟩ := hof (ch.zeroExtend 32)
    obtain ⟨e', he'⟩ := hpl v
    refine ⟨_, _, (_, _),
      ⟨.extRet (r := some (.mk 32 (ch.zeroExtend 32))) (ops := [.input 0 ch]) ?_ (.input .nil) hv he'
        (not_retBreach_zero _), rfl⟩,
      by simp [openLTS], trOK_snoc hg.1 (hscan _ _) (fun _ _ _ he => by cases he), trivial⟩
    rw [hE]; exact ⟨rfl, by rw [hx]⟩

/-- **At a wait in `malloc` with room, the allocation there goes on**,
and keeps `Good`, for `malloc`'s contract; the response is the room's,
so the state after it has `Z`. -/
theorem mallocWx_good {Z : State × List Event → Prop} {c : State × List Event}
    (hE : E.contract "malloc" = Libc.malloc) (hw : MallocW c) (hroom : MallocRoom Z L E c) (hg : Good c) :
    ∃ r ops c', (openLTS L E).step c (some (.extRet r ops)) c' ∧ ¬ (openLTS L E).envBad c' ∧ Good c' ∧
      Z c' := by
  obtain ⟨⟨args, hist, rt, e, fp, c', k, a, fs, m, hs, hpl, -, q, hrt, hq⟩, p, args', sp, hp⟩ := hw
  obtain ⟨n, hist₁, rt₁, e₁, c'₁, k₁, a₁, fs₁, m₁', hs₁, hn, x, hx0, hx16, ⟨m₁, hops, r, hr⟩, hz⟩ := hroom
  rcases c with ⟨s, lg⟩
  simp only at hs hs₁ hp hops; subst hs; subst hp
  simp only [State.wait.injEq, List.cons.injEq, Frame.pending.injEq] at hs₁
  obtain ⟨⟨⟨-, hargs, h3, h4, h5, h6, h7, h8⟩, h9⟩, h10⟩ := hs₁
  subst h3 h4 h5 h6 h7 h8 h9 h10
  have hsp : sp = 0 := hg.1.2 _ _ _ (List.mem_append_right _ (List.mem_singleton_self _))
  subst hsp
  have hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false := by
    revert hrt; cases rt.ty <;> simp [retInMem, CType.nonAtomic]
  have hof : ExtRetVal L m₁ a rt (some (.mk 64 x)) m₁.bumpAmb (.ptr r) :=
    extRetVal_of hrm (by rw [hrt]; exact .val (OfAbi.ptr hq hr))
  obtain ⟨e', he'⟩ := hpl (.ptr r)
  have hscan : ∀ v ops, (scan (stk [] (p ++ [.extCall "malloc" args' 0])) [.extRet v ops]).2 = false := by
    intro v ops; rw [stk_append]; rfl
  have hst : (openLTS L E).step (State.wait (.pending "malloc" args hist rt e c' k a :: fs) m, p ++ [.extCall "malloc" args' 0])
      (some (.extRet (some (.mk 64 x)) [.alloc x.toNat n.toNat])) (_, _) :=
    ⟨.extRet (r := some (.mk 64 x)) (ops := [.alloc x.toNat n.toNat])
      (by rw [hE]; exact ⟨n, hargs, x, _, rfl, .inr ⟨hn, hx0, hx16, rfl⟩⟩) hops hof he' (not_retBreach_zero _), rfl⟩
  exact ⟨_, _, _, hst, by simp [openLTS], ⟨trOK_snoc hg.1 (hscan _ _) (fun _ _ _ he => by cases he), trivial⟩,
    hz _ hst (by simp [openLTS])⟩

/-- **At a wait in `free`, the release goes on**, and keeps `Good`, for
`free`'s contract: no operation for a null argument, else the release of
the environment's heap block at its address. -/
theorem freeWx_good {c : State × List Event}
    (hE : E.contract "free" = Libc.free) (hw : FreeW c) (hg : Good c) :
    ∃ r ops c', (openLTS L E).step c (some (.extRet r ops)) c' ∧ ¬ (openLTS L E).envBad c' ∧ Good c' := by
  obtain ⟨⟨args, hist, rt, e, fp, c', k, a, fs, m, hs, hpl, x, rfl, hrt, hx⟩, p, args', sp, hp⟩ := hw
  rcases c with ⟨s, lg⟩
  simp only at hs hp; subst hs; subst hp
  have hsp : sp = 0 := hg.1.2 _ _ _ (List.mem_append_right _ (List.mem_singleton_self _))
  subst hsp
  have hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false := by
    revert hrt; cases rt.ty <;> simp [retInMem, CType.nonAtomic]
  have hof : ∀ m', ExtRetVal L m' a rt none m' .void := fun m' =>
    extRetVal_of hrm (by rw [hrt]; exact .void)
  obtain ⟨e', he'⟩ := hpl .void
  have hscan : ∀ v ops, (scan (stk [] (p ++ [.extCall "free" args' 0])) [.extRet v ops]).2 = false := by
    intro v ops; rw [stk_append]; rfl
  by_cases h0 : x = 0
  · refine ⟨_, _, (_, _), ⟨.extRet (r := none) (ops := []) ?_ .nil (hof m) he' (not_retBreach_zero _), rfl⟩,
      by simp [openLTS], trOK_snoc hg.1 (hscan _ _) (fun _ _ _ he => by cases he), trivial⟩
    rw [hE]; exact ⟨x, rfl, _, rfl, .inl ⟨h0, rfl⟩⟩
  · obtain ⟨b, blk, hb, hal, how, had⟩ := hx.resolve_left h0
    refine ⟨_, _, (_, _),
      ⟨.extRet (r := none) (ops := [.free x.toNat]) ?_ (.free hb hal how had .nil) (hof _) he'
        (not_retBreach_zero _), rfl⟩,
      by simp [openLTS], trOK_snoc hg.1 (hscan _ _) (fun _ _ _ he => by cases he), trivial⟩
    rw [hE]; exact ⟨x, rfl, _, rfl, .inr ⟨h0, rfl⟩⟩

end

/-- In a world that lists `malloc`, its contract is `malloc`'s
(`mallocWx_good`'s premise). -/
theorem envOf_malloc {W : World} {S : Linked} {syms : String → Nat} {A : Nat → Prop} (h : LibFn.malloc ∈ W.libc) :
    (envOf W S syms A).contract "malloc" = Libc.malloc := by
  show ((LibFn.ofName? LibFn.malloc.name).bind _).getD _ = _
  rw [LibFn.ofName?_name]
  simp only [Option.bind_some, LibFn.contract?, h, ↓reduceIte, Option.getD_some]

/-- In a world that lists `free`, its contract is `free`'s
(`freeWx_good`'s premise). -/
theorem envOf_free {W : World} {S : Linked} {syms : String → Nat} {A : Nat → Prop} (h : LibFn.free ∈ W.libc) :
    (envOf W S syms A).contract "free" = Libc.free := by
  show ((LibFn.ofName? LibFn.free.name).bind _).getD _ = _
  rw [LibFn.ofName?_name]
  simp only [Option.bind_some, LibFn.contract?, h, ↓reduceIte, Option.getD_some]

end TrackerTheorems.Top
