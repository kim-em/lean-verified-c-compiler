/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CallVal
import TrackerTheorems.Logic.CallEff
import TrackerTheorems.Logic.ListSeg

/-!
# Calls that return a pointer into the heap they change

`CalleeSpecR` fixes the value a call returns. A function such as
listsort.c's `merge(a, b)` or `sort(list)` returns a pointer that depends
on the memory it is called in, into the nodes it relinks
(TRACKER-THEOREMS.md, sections 1.1 and 7). `CalleeSpecH` is
`CalleeSpecR` with the relation a parameter `R m w M` of the memory of
the call `m`, the value returned `w` and the memory of the return `M`
(`CalleeSpecR.toH`: a fixed value is one).

* `CalleeSpecH.exec`: the callee's half of a call, as
  `CalleeSpecR.exec`.
* `exec_callH`: the call `g(e₁, …, eₙ)` alone, its arguments pure
  (`CallN`): every execution makes the call and reaches some value `w`
  in a sound memory `M` with `R m₀ w M`.
* `exec_initPtrCallH`: `T *x = g(e₁, …, eₙ);` (C17 6.7.9p11), `x`'s cell
  left readable by the call: every execution goes on from the memory of
  the return with the pointer returned stored in `x`.

For lists (`ListSeg`), `ListRet N ns₀ K m w M` is the relation of a
callee passed the nodes `ns₀`: the memory of the return is the call's
with writes into those nodes only (`WrAt`), then a frame (`KeepsP`: any
blocks the callee allocated are dead at its return, its constraints
aside), and the value returned heads a list of the same nodes, each with
its key, in an order with the property `K` (`SortedKeys` for `merge`
and `sort`, whose preconditions are `MergePre` and `SortPre`). It names
no allocator; the nodes are `NodeBlk` blocks (`ListSeg`, for what that
asks of `malloc`'s).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- **`CalleeSpecR` with the value returned a parameter of the relation**
(module documentation): the call returns some value `w` in a memory `M`
with `R m w M`, `m` the memory of the call. -/
structure CalleeSpecH (L : Linked) (E : EnvSpec) (log : List Event) (a : Act) (I : Mem → Prop)
    (R : Mem → Val → Mem → Prop) (bg : BlockId) (es : Array Ast.Expr) (fty : FunType) (vs : List Val) : Prop where
  internal : ∀ {m : Mem} {blk : Block}, MemOK m → I m → m.blocks bg = some blk →
    ∃ u sym d body, blk.kind = .function (some u) sym ∧ L.funDefIn u sym = some (d, body) ∧
      d.type.variadic = false ∧ hasVolParam body = false ∧
      retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false
  step : ∀ {m : Mem} {r : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame} {fn : Ast.Expr} {gen : Bool}
    {ty : QualType} {kas : List RExpr} {x e' : RExpr}, MemOK m → I m →
    Plug r (.op (.call fn es fty gen) ty (.val (.ptr (.blk bg 0 .whole)) [] :: kas)) x e' → ArgVals kas vs →
    ∃ s, CallStep L E log r c k a stk m none s
  ret : ∀ {Q : State → Prop} {m : Mem} {e : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame} {blk : Block}
    {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody} {a' : Act} {m' : Mem} {bs : List BlockId},
    MemOK m → I m → m.blocks bg = some blk → blk.kind = .function (some u) sym →
    L.funDefIn u sym = some (d, body) → BindParams L (Act.start u d body) m body.params.toList vs a' m' bs →
    (∀ w, ∃ fp e', PlugRet e (.hole fp) (.val w fp.settleCall) e') →
    (∀ w M fp e', R m w M → MemOK M → PlugRet e (.hole fp) (.val w fp.settleCall) e' →
      Exec L E log Q (.expr e' c k a stk M)) →
    Exec L E log Q (.stmt body.body (.endBlock bs .stop) a' (.internal e c k a :: stk) m')

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {I : Mem → Prop}
  {bg : BlockId} {es : Array Ast.Expr} {fty : FunType} {vs : List Val}

/-- A callee returning a fixed value meets `CalleeSpecH`. -/
theorem CalleeSpecR.toH {R : Mem → Mem → Prop} {w : Val} (hs : CalleeSpecR L E log a I R bg es fty vs w) :
    CalleeSpecH L E log a I (fun m w' M => w' = w ∧ R m M) bg es fty vs where
  internal := hs.internal
  step := hs.step
  ret hok hI hb hkd hdef hbind hex hk :=
    hs.ret hok hI hb hkd hdef hbind (hex w) fun M fp e' hR hok' hp => hk w M fp e' ⟨rfl, hR⟩ hok' hp

variable {R : Mem → Val → Mem → Prop}

/-- **`CalleeSpecR.exec` with the value a parameter of the relation**:
the continuation is given the value returned and a memory that `R`
relates to the memory of the call and the value. -/
theorem CalleeSpecH.exec (hs : CalleeSpecH L E log a I R bg es fty vs) {Q : State → Prop} {r : RExpr}
    {c : ExprCont} {k : Cont} {stk : List Frame} {m : Mem} (hok : MemOK m) (hI : I m)
    (hpos : ∀ fn args fty' gen ty kids x e', Plug r (.op (.call fn args fty' gen) ty kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → ∃ fn' gen' ty' kas, ArgVals kas vs ∧
        RExpr.op (.call fn args fty' gen) ty kids = .op (.call fn' es fty gen') ty' (.val (.ptr (.blk bg 0 .whole)) [] :: kas))
    (hk : ∀ fn gen ty kas f e', ArgVals kas vs →
      Plug r (.op (.call fn es fty gen) ty (.val (.ptr (.blk bg 0 .whole)) [] :: kas)) (.hole f) e' → Reads f →
      (∀ w, ∃ fp e'', PlugRet e' (.hole fp) (.val w fp.settleCall) e'') ∧
      ∀ w M fp e'', R m w M → MemOK M → PlugRet e' (.hole fp) (.val w fp.settleCall) e'' →
        Exec L E log Q (.expr e'' c k a stk M))
    {l : Option Event} {s : State} (hcs : CallStep L E log r c k a stk m l s) : l = none ∧ Exec L E log Q s := by
  have hint : CallsInternal L m r := by
    intro fn args fty' gen ty kids x e' p vs' fps b blk hp hv hn hb
    obtain ⟨fn', gen', ty', kas, hav, he⟩ := hpos _ _ _ _ _ _ _ _ hp (valsOf_done hv)
    cases he
    obtain ⟨fps₀, hv₀, -⟩ := hav.valsOf
    simp [C.valsOf, hv₀] at hv
    obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn; subst hn
    exact hs.internal hok hI hb
  obtain ⟨rfl, fn, args, fty', gen, ty, kids, e', p, vs', fps, b, blk, u, sym, d, body, a', m', bs, hplug, hv, hn, hb,
    hkd, hdef, hbind, rfl⟩ := callStep_internal hint hcs
  refine ⟨rfl, ?_⟩
  obtain ⟨fn', gen', ty', kas, hav, he⟩ := hpos _ _ _ _ _ _ _ _ hplug (valsOf_done hv)
  cases he
  obtain ⟨fps₀, hv₀, hfr⟩ := hav.valsOf
  simp [C.valsOf, hv₀] at hv
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
  simp [Mem.norm] at hn; subst hn
  have hr : Reads ([] :: fps₀).flatten := by simpa using reads_flatten hfr
  obtain ⟨hex, hk'⟩ := hk _ _ _ _ _ _ hav hplug hr
  exact hs.ret hok hI hb hkd hdef hbind hex hk'

variable [E.PreTrue] {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos}
  {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos}

/-- **The call `g(e₁, …, eₙ)` reaches a value the callee's relation
gives** (module documentation): from a sound memory `m₀` with the
callee's precondition, its arguments' values `vs`, every execution makes
the call and reaches some value `w` in a sound memory `M`, with
`R m₀ w M`. -/
theorem exec_callH {c : ExprCont} {kk : Cont} {stk : List Frame} {m₀ : Mem}
    (hc : NotAsm c) (hs : CalleeSpecH L E log a I R bg es fty vs) (hI : I m₀)
    (hok₀ : MemOK m₀) (hbg : refBlock ⟨L, a⟩ rg = some bg) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) :
    Exec L E log (fun s => ∃ M w fp, R m₀ w M ∧ MemOK M ∧ s = .expr (.val w fp) c kk a stk M)
      (.expr (.src (callNE rg tg lvg pTg lfg es fty geng tyg catg lg)) c kk a stk m₀) := by
  refine exec_calls (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M k => (M = m₀ ∧ CallN ⟨L, a⟩ M rg tg lvg pTg lfg es fty geng tyg catg lg bg k) ∨
      ∃ w fp, R m₀ w M ∧ MemOK M ∧ k = .val w fp)
    μ hc ?_ ?_ ?_ ?_ ?_ m₀ _ (.inl ⟨rfl, .src⟩)
  · rintro M k (⟨rfl, h⟩ | ⟨w, fp, hR, hok, rfl⟩) hd
    · simp [h.done] at hd
    · exact .done ⟨M, w, fp, hR, hok, rfl⟩
  · rintro M k (⟨rfl, h⟩ | ⟨w, fp, -, -, rfl⟩) hd
    · have hrd := h.redexes
      refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_of_reads h.reads, ?_⟩
      intro fn args fty' gen' ty' kids y e' hp hkd' _
      obtain ⟨-, kas, hav, rfl⟩ := h.call_pos hv hp hkd'
      obtain ⟨s, hs'⟩ := hs.step hok₀ hI (Plug.here (r' := .hole [])) hav
      exact ⟨none, s, hs'⟩
    · simp [RExpr.done] at hd
  · rintro M k (⟨rfl, h⟩ | ⟨w, fp, -, -, rfl⟩) hd
    · rcases h.progress hv with ⟨r₀, y, r', hp, hb, hred⟩ | ⟨kas, hav, rfl⟩
      · exact step_of_red (not_exprConflict_of_reads h.reads) hb hp hred
      · obtain ⟨s, hs'⟩ := hs.step hok₀ hI (Plug.here (r' := .hole [])) hav
        exact ⟨s, .call (not_exprConflict_of_reads h.reads) hs' h.rmwOpen⟩
    · simp [RExpr.done] at hd
  · rintro M k (⟨rfl, h⟩ | ⟨w, fp, -, -, rfl⟩) hd r₀ y r' m' hp hin hred
    · obtain ⟨rfl, h', hlt⟩ := h.step hbg hv hp hin hred
      exact ⟨.inl ⟨rfl, h'⟩, hlt⟩
    · simp [RExpr.done] at hd
  · rintro M k (⟨rfl, h⟩ | ⟨w, fp, -, -, rfl⟩) hd l' s hcs'
    · refine hs.exec hok₀ hI (fun fn args fty' gen' ty' kids y e' hp hkd' => ?_)
        (fun fn gen' ty' kas f e' hav hp hfr => ?_) hcs'
      · obtain ⟨-, kas, hav, rfl⟩ := h.call_pos hv hp hkd'
        rcases readyN_plug hav hp with ⟨he, -⟩ | ⟨_, _, he⟩
        · exact ⟨_, _, _, kas, hav, he⟩
        · cases he
      · obtain ⟨rfl, kas', hav', rfl⟩ := h.call_pos hv hp (argKids_done hav)
        refine ⟨fun _ => ⟨f, _, .here⟩, fun w M₂ fp e'' hR₂ hok₂ hpr => ?_⟩
        obtain ⟨he, rfl⟩ := plugRet_hole hpr
        cases he
        refine .done (.inr ⟨M₂, _, rfl, .inr ⟨w, _, hR₂, hok₂, rfl⟩, ?_⟩)
        simp [μ, μl]
    · simp [RExpr.done] at hd

/-- **`T *x = g(e₁, …, eₙ);`, `g` meeting `CalleeSpecH`** (module
documentation): the declaration of a pointer local `x` (`PtrVar`) whose
object is the cell `b`, which every memory of a return leaves readable
(`hcb`), initialised by the call, which returns pointers (`hw`): every
execution goes on from `storePtrMem M b 0 q`, `q` the pointer returned
and `M` the sound memory of the return, `R m₀ (.ptr q) M`. As for
`exec_initPtrCall`, the initializer is the bare call, of `x`'s type. -/
theorem exec_initPtrCallH {Q : State → Prop} {x : String} {k : Cont} {stk : List Frame} {m₀ : Mem} {b : BlockId}
    {lv : LocalVar} (hs : CalleeSpecH L E log a I R bg es fty vs) (hI : I m₀)
    (hok₀ : MemOK m₀) (hb : a.locals x = some b) (hlv : a.localVar x = some lv) (hpv : PtrVar L.target lv)
    (hw : ∀ w M, R m₀ w M → ∃ q, w = .ptr q) (hcb : ∀ w M, R m₀ w M → ReadAt M b 0 8 8)
    (hbg : refBlock ⟨L, a⟩ rg = some bg) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (h : ∀ q M, R m₀ (.ptr q) M → MemOK M → Exec L E log Q (.stmt .null k a stk (storePtrMem M b 0 q))) :
    Exec L E log Q (.stmt (.init x #[.store #[] (callNE rg tg lvg pTg lfg es fty geng tyg catg lg)]) k a stk m₀) := by
  refine exec_initEnter hb hlv hpv.not_comp (hpv.no_bf _ _) ((exec_callH notAsm_init hs hI hok₀ hbg hv).bind ?_)
  rintro _ ⟨M, w, fp, hR, hok, rfl⟩
  obtain ⟨q, rfl⟩ := hw _ _ hR
  obtain ⟨c, hch, hacc⟩ := hpv.access
  exact exec_initValPtr hch hpv.not_comp (hacc _) hpv.not_vol (hcb _ _ hR) (h q M hR hok)
end

/-! ### Callees that relink a list -/

/-- Keys in order: each node's key no greater than any later one's
(`merge`'s and `sort`'s result). -/
def SortedKeys (ns : List (BlockId × Int)) : Prop := ns.Pairwise fun x y => x.2 ≤ y.2

/-- **The return of a callee passed the nodes `ns₀`** (module
documentation): writes into those nodes, a frame, and the value a pointer
heading a list of the same nodes with their keys, in an order with `K`. -/
def ListRet (N : NodeShape) (ns₀ : List (BlockId × Int)) (K : List (BlockId × Int) → Prop) (m : Mem) (w : Val)
    (M : Mem) : Prop :=
  (∃ mc, WrAt (cellsOf ns₀) m mc ∧ KeepsP mc M) ∧
    ∃ p ns, w = .ptr p ∧ ListAt N M p ns ∧ ns.Perm ns₀ ∧ K ns

section
variable {N : NodeShape} {ns₀ : List (BlockId × Int)} {K : List (BlockId × Int) → Prop} {m M : Mem} {w : Val}

/-- The value is a pointer. -/
theorem ListRet.ptr (h : ListRet N ns₀ K m w M) : ∃ q, w = .ptr q := by
  obtain ⟨-, p, -, rfl, -⟩ := h; exact ⟨p, rfl⟩

/-- **A block that existed at the call and is not one of the nodes is
as it was**, such as the caller's locals. -/
theorem ListRet.blocks_old (h : ListRet N ns₀ K m w M) {b : BlockId} (hb : b ∉ cellsOf ns₀)
    (hlt : b < m.next) : M.blocks b = m.blocks b := by
  obtain ⟨⟨mc, hw, hk⟩, -⟩ := h
  rw [hk.old (by rw [hw.next]; exact hlt), hw.blocks_not_mem hb]

/-- A readable slot outside the nodes stays one. -/
theorem ListRet.readAt (h : ListRet N ns₀ K m w M) {b : BlockId} {off n al : Nat}
    (hb : b ∉ cellsOf ns₀) (hlt : b < m.next) (hr : ReadAt m b off n al) : ReadAt M b off n al := by
  obtain ⟨blk, hblk, hok⟩ := hr
  exact ⟨blk, by rw [h.blocks_old hb hlt]; exact hblk, hok⟩

/-- A list elsewhere stays. -/
theorem ListRet.lseg (h : ListRet N ns₀ K m w M) (hf : Mem.Fresh m) {p q : Ptr} {ns : List (BlockId × Int)}
    (hl : LSeg N m p ns q) (hd : ∀ b ∈ cellsOf ns, b ∉ cellsOf ns₀) : LSeg N M p ns q := by
  obtain ⟨⟨mc, hw, hk⟩, -⟩ := h
  exact (hw.lseg hl hd).keepsP (hw.fresh hf) hk
end

/-- **What `merge(a, b)` is passed**: two sorted lists from `pa` and
`pb` over distinct nodes. Its specification is `CalleeSpecH` with this
precondition and `ListRet N (ns₁ ++ ns₂) SortedKeys`. -/
def MergePre (N : NodeShape) (pa pb : Ptr) (ns₁ ns₂ : List (BlockId × Int)) (m : Mem) : Prop :=
  ListAt N m pa ns₁ ∧ ListAt N m pb ns₂ ∧ SortedKeys ns₁ ∧ SortedKeys ns₂ ∧ (cellsOf (ns₁ ++ ns₂)).Nodup

/-- **What `sort(list)` is passed**: a list from `p`. Its specification
is `CalleeSpecH` with this precondition and `ListRet N ns SortedKeys`. -/
def SortPre (N : NodeShape) (p : Ptr) (ns : List (BlockId × Int)) (m : Mem) : Prop := ListAt N m p ns

/-- **A sorted permutation of a list with distinct keys is the list
sorted**: what `merge` or `sort` returns over nodes of distinct keys is
determined. -/
theorem SortedKeys.eq_of_perm {ns ns' : List (BlockId × Int)} (h : SortedKeys ns) (h' : SortedKeys ns')
    (hp : ns.Perm ns') (hk : ∀ x ∈ ns', ∀ y ∈ ns', x.2 = y.2 → x = y) : ns = ns' :=
  hp.eq_of_pairwise (fun x y hx hy h₁ h₂ => hk x (hp.subset hx) y hy (Int.le_antisymm h₁ h₂)) h h'

end VerifiedCC.Logic
