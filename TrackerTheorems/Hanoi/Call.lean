/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hanoi.Frame
import TrackerTheorems.Hanoi.Spec
import TrackerTheorems.Hanoi.Model

/-!
# A call of `hanoi`

What a call of `hanoi(n, s, d, v)` from a memory `m` leaves (`Ends`):
stores into `moves` and `check` only, then a frame of the memory after
those stores (`Stores`, `Keeps`); `moves` advanced by the number of
moves modulo `2 ^ 64`, `check` folded over them; a placement agreeing
with the caller's. `BodySpec n` says every execution of the body, for a
call in any memory meeting `Pre`, with pegs below 3 and readable cells
of `moves` and `check` holding values below `2 ^ 64`, returns leaving
that (`body_spec` proves it for `n < 2 ^ 31`, an `int` argument). A
call statement of `hanoi` with pure arguments
(`exec_hanoiCall`), whose values are `int`s, runs, given `BodySpec` for
its first argument and those cells, to the caller's continuation after
the call (`.stmt .null K`) in such a memory.
-/

namespace TrackerTheorems.Hanoi

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **What a call of `hanoi(n, s, d, v)` from `m` leaves** in the memory
`M` after its return, for `moves` holding `A` and `check` holding `C`
before it (module documentation). -/
def Ends (bm bk : BlockId) (m : Mem) (pl : BlockId → Nat) (n s d v A C : Nat) (M : Mem) : Prop :=
  (∃ m', Stores [bm, bk] m m' ∧ Keeps m' M) ∧
    cellVal M bm 8 false 8 = some (((A + (moves n s d v).length) % 2 ^ 64 : Nat) : Int) ∧
    cellVal M bk 8 false 8 = some (((moves n s d v).foldl step C : Nat) : Int) ∧
    ∃ pl₂, Consistent M pl₂ ∧ ∀ b, b < m.next → pl₂ b = pl b

/-- **What the body of a call of `hanoi(n, s, d, v)` from `m` ends in**:
its return, its blocks to die leaving `Ends`. -/
def Post (u : Nat) (bm bk : BlockId) (m : Mem) (pl : BlockId → Nat) (n s d v A C : Nat) (stk : List Frame)
    (st : State) : Prop :=
  ∃ k m₂, st = .ret .void k (hAct u m.next) stk m₂ ∧ Ends bm bk m pl n s d v A C (m₂.freeAll k.scopes)

/-- **The body of `hanoi(n, …)` returns**: from its entry for a call in
any memory meeting `Pre`, with pegs below 3, and the cells of `moves`
and `check` readable with values `A, C < 2 ^ 64`, every execution ends
in `Post`. -/
def BodySpec (L : Linked) (E : EnvSpec) (log : List Event) (u bh bm bk N n : Nat) : Prop :=
  ∀ (m : Mem) (pl : BlockId → Nat) (X : Nat) (stk : List Frame) (s d v A C : Nat), Pre u bh N m pl X →
    s < 3 → d < 3 → v < 3 → A < 2 ^ 64 → C < 2 ^ 64 →
    cellVal m bm 8 false 8 = some (A : Int) → cellVal m bk 8 false 8 = some (C : Int) →
    Exec L E log (Post u bm bk m pl n s d v A C stk)
      (.stmt hanoiBody.body (.endBlock (hBlocks m) .stop) (hAct u m.next) stk (hEntry (L.declTy u tInt) m n s d v))

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {u bh bm bk N : Nat}

/-- The arguments of a call, in range. -/
theorem args_range {n s d v : Nat} (hn : n < 2 ^ 31) (hs : s < 3) (hd : d < 3) (hv : v < 3) :
    ∀ x ∈ [(n : Int), (s : Int), (d : Int), (v : Int)], -2 ^ 31 ≤ x ∧ x < 2 ^ 31 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  omega

/-- **A call statement of `hanoi`** with pure arguments `es` of the
values `n, s, d, v` (`int`s), in a memory meeting `Pre` whose cells of
`moves` and `check` are readable: given `BodySpec n`, every execution
goes on to the caller's continuation after the call (`.stmt .null K`),
in a memory the call `Ends` in. -/
theorem exec_hanoiCall (hL : Link L u bh bm bk N) [E.PreTrue] {Q : State → Prop} {n s d v A C : Nat}
    (ih : BodySpec L E log u bh bm bk N n) (hn : n < 2 ^ 31) (hs : s < 3) (hd : d < 3) (hv : v < 3)
    (hA : A < 2 ^ 64) (hC : C < 2 ^ 64) {a : Act} (ha : a.unit = u) {m : Mem} {pl : BlockId → Nat} {Y : Nat}
    (hp : Pre u bh N m pl Y) (hcm : cellVal m bm 8 false 8 = some (A : Int))
    (hck : cellVal m bk 8 false 8 = some (C : Int)) {es : Array Ast.Expr}
    (hes : argVals ⟨L, a⟩ m es.toList = some [.int (n : Int), .int (s : Int), .int (d : Int), .int (v : Int)])
    (hty : es.toList.map (·.ty.ty) = [.int .int, .int .int, .int .int, .int .int])
    {fnT pT : QualType} {lv lf l : SrcPos} {K : Cont} {stk : List Frame}
    (hk : ∀ M, Ends bm bk m pl n s d v A C M → Exec L E log Q (.stmt .null K a stk M)) :
    Exec L E log Q
      (.stmt (.expr (callNE (.global "hanoi" none) fnT lv pT lf es hanoiFty false tVoid .rvalue l)) K a stk m) := by
  have hT := hL.target
  have hr := args_range hn hs hd hv
  refine only_exprS.exec ((exec_callN notAsm_discard (by simp only [refBlock, ha]; exact hL.resolve) hes _
    .src).bind ?_)
  rintro _ ⟨kas, hav, rfl⟩
  obtain ⟨blk, hblk, hal, hkd⟩ := hp.fblk
  obtain ⟨fps, hvk, hfps⟩ := hav.valsOf
  have hint : CallsInternal L m (readyN (.global "hanoi" none) fnT lv pT lf es hanoiFty false tVoid bh kas) := by
    intro fn args fty gen ty kids x e' p vs fps' b' blk' hplug hv' hnorm hb'
    rcases readyN_plug hav hplug with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
    simp only [VerifiedCC.C.valsOf, hvk, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
      Val.ptr.injEq] at hv'
    obtain ⟨⟨rfl, -⟩, -⟩ := hv'
    simp [Mem.norm] at hnorm; subst hnorm
    rw [hblk] at hb'; cases hb'
    exact ⟨u, "hanoi", hanoiDecl, hanoiBody, hkd, hL.defn, hanoiDecl_variadic, hanoiBody_hasVolParam, rfl⟩
  have hvk' : VerifiedCC.C.valsOf (.val (.ptr (.blk bh 0 .whole)) [] :: kas) =
      some (.ptr (.blk bh 0 .whole) :: [(n : Int), (s : Int), (d : Int), (v : Int)].map Val.int, [] :: fps) := by
    simp [VerifiedCC.C.valsOf, hvk]
  have hpi : hanoiBody.params.toList.map (·.incoming.ty.nonAtomic) = [.int .int, .int .int, .int .int, .int .int] := by
    rfl
  have hc : L.CompatTy a.unit u (.int .int) (.int .int) := by rw [ha]; exact hL.argCompat
  refine exec_readyN_internal notAsm_discard hav hint ⟨_, .internal .here hvk'
    (noConflict_reads (by simpa using ⟨reads_nil, hfps⟩)) (by simp [Mem.norm]; rfl) hblk hal hkd hL.defn hanoiDecl_variadic
    (by rw [ha]; exact hL.compat) (by rw [hty, hpi]; exact .cons (.inl hc) (.cons (.inl hc) (.cons (.inl hc)
      (.cons (.inl hc) .nil)))) (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl | rfl <;>
        simp [Passable, Val.Indet]) hanoiBody_hasVolParam rfl (bindParams_hanoi (u := u) hT hp.slot hr)⟩ ?_
  intro st hst
  obtain ⟨-, fn, args, fty, gen, ty, kids, e', p, vs, fps', b', blk', u', sym, dd, body, a', m'', bs, hplug, hv',
    hnorm, hb', hkd', hdef, hbind, rfl⟩ := callStep_internal hint hst
  rcases readyN_plug hav hplug with ⟨he, rfl⟩ | ⟨w, fp, he⟩ <;> cases he
  rw [hvk'] at hv'
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv'
  simp [Mem.norm] at hnorm; subst hnorm
  rw [hblk] at hb'; cases hb'
  rw [hkd] at hkd'; cases hkd'
  rw [hL.defn] at hdef; cases hdef
  obtain ⟨rfl, rfl, rfl⟩ := bindParams_hanoi_inv hT hr hbind
  refine (ih m pl Y _ s d v A C hp hs hd hv hA hC hcm hck).bind ?_
  rintro _ ⟨k, m₂, rfl, hend⟩
  exact exec_retVoid rfl (hanoiDecl_noreturn L) (hk _ hend)
end

end TrackerTheorems.Hanoi
