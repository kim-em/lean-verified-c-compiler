/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Ptrdiff.FindSpec
import TrackerTheorems.Logic.CallArg
import TrackerTheorems.Logic.Internal

/-!
# A call of `find`

A ready call `find(p, end, v)` of two pointers and an `int` in range,
anywhere in a caller's expression, makes a silent step into `find`'s
body, with its parameters bound as `FindSpec` starts from (`fdEntry`, in
the activation `fdAct u m.next`): `fd_callStep`; that step is its only
one (`fd_callStep_inv`).
-/

namespace TrackerTheorems.Ptrdiff

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

section
variable {L : Linked} {E : EnvSpec} {u bf : Nat} {log : List Event} {a : Act} {m : Mem} {p q : Ptr} {v : Int}

/-- **`find`'s parameters bound**: two pointer cells and an `int` cell,
at the next blocks. -/
theorem bindParams_fd (hT : L.target = Target.x86_64_linux) (hv : Fits true 4 v) {pl : BlockId → Nat} {X : Nat}
    (hs : CallSlot m pl X) :
    BindParams L (Act.start u fdDecl fdBody) m fdBody.params.toList [.ptr p, .ptr q, .int v] (fdAct u m.next)
      (fdEntry L u m p q v) (List.range' m.next 3) := by
  have := bindParams_args (fdArgs_fit (p := p) (q := q) hT hv) (a := Act.start u fdDecl fdBody) hs
  rwa [fdBody_names] at this

/-- The only binding of `find`'s parameters is `bindParams_fd`'s. -/
theorem bindParams_fd_inv (hT : L.target = Target.x86_64_linux) (hv : Fits true 4 v) {a' : Act} {m' : Mem}
    {bs : List BlockId}
    (h : BindParams L (Act.start u fdDecl fdBody) m fdBody.params.toList [.ptr p, .ptr q, .int v] a' m' bs) :
    bs = List.range' m.next 3 ∧ a' = fdAct u m.next ∧ m' = fdEntry L u m p q v := by
  have := bindParams_args_inv (fdArgs_fit (p := p) (q := q) hT hv) h
  rwa [fdBody_names] at this

/-- **The call of `find`** enters its body: a ready call of `find`'s
block `bf` in the caller's expression `r`, its arguments the values `p`,
`q` and `v` of the types `int *`, `int *` and `int`, with footprints of
reads, the pointers live (`Passable`), from a sound memory, steps silently into the body, its
parameters bound (`fdEntry`) in the activation `fdAct u m.next`. -/
theorem fd_callStep (hL : FdLink L u bf) (hu : a.unit = u) (hok : MemOK m) (hb : FindBlock u bf m)
    {r : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame} {fn : Ast.Expr} {args : Array Ast.Expr} {gen : Bool}
    {ty : QualType} {kids : List RExpr} {x e' : RExpr} {fps : List Footprint}
    (hplug : Plug r (.op (.call fn args fdFty gen) ty kids) x e')
    (hvs : valsOf kids = some (.ptr (.blk bf 0 .whole) :: [.ptr p, .ptr q, .int v], fps)) (hfps : ∀ f ∈ fps, Reads f)
    (hty : args.toList.map (·.ty.ty) = [.pointer tI, .pointer tI, .int .int]) (hv : Fits true 4 v)
    (hpl : m.LivePtr (m.norm p)) (hql : m.LivePtr (m.norm q)) :
    ∃ e'', Plug r (.op (.call fn args fdFty gen) ty kids) (.hole fps.flatten) e'' ∧
      CallStep L E log r c k a stk m none
        (.stmt fdBody.body (.endBlock (List.range' m.next 3) .stop) (fdAct u m.next) (.internal e'' c k a :: stk)
          (fdEntry L u m p q v)) := by
  obtain ⟨e'', hp'⟩ := VerifiedCC.Logic.Plug.any hplug (.hole fps.flatten)
  obtain ⟨blk, hblk, hal, hkd⟩ := hb
  obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
  have hcP : L.CompatTy a.unit u (.pointer tI) (.pointer tI) := by rw [hu]; exact hL.argCompatP
  have hcI : L.CompatTy a.unit u (.int .int) (.int .int) := by rw [hu]; exact hL.argCompatI
  refine ⟨e'', hp', .internal hp' hvs (noConflict_reads hfps) rfl hblk hal hkd hL.defn fdDecl_variadic
    (by rw [hu, fdDecl_type]; exact hL.compat) ?_ ?_ fdBody_hasVolParam rfl (bindParams_fd hL.target hv hs)⟩
  · rw [hty, fdBody_incoming]
    exact .cons (.inl hcP) (.cons (.inl hcP) (.cons (.inl hcI) .nil))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hpl
    · exact hql
    · simp [Passable, Val.Indet]

/-- A call step of `find`, made as `fd_callStep` says, is the one it
makes. -/
theorem fd_callStep_inv (hL : FdLink L u bf) (hb : FindBlock u bf m) {r : RExpr} {c : ExprCont} {k : Cont}
    {stk : List Frame} (hint : CallsInternal L m r)
    (hpos : ∀ fn args fty gen ty kids x e', Plug r (.op (.call fn args fty gen) ty kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → fty = fdFty ∧ ∃ fps, valsOf kids = some (.ptr (.blk bf 0 .whole) ::
        [.ptr p, .ptr q, .int v], fps))
    (hv : Fits true 4 v) {s : State} (hs : CallStep L E log r c k a stk m none s) :
    ∃ e'', s = .stmt fdBody.body (.endBlock (List.range' m.next 3) .stop) (fdAct u m.next)
      (.internal e'' c k a :: stk) (fdEntry L u m p q v) := by
  obtain ⟨-, fn, args, fty, gen, ty, kids, e', p', vs, fps, b', blk, u', sym, d, body, a', m'', bs, hplug, hvs,
    hnorm, hb', hkd, hdef, hbind, rfl⟩ := callStep_internal hint hs
  obtain ⟨-, fps', hvs'⟩ := hpos _ _ _ _ _ _ _ _ hplug (valsOf_done hvs)
  rw [hvs'] at hvs
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hvs
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hvs
  simp [Mem.norm] at hnorm; subst hnorm
  obtain ⟨blk₀, hb₀, -, hk₀⟩ := hb
  rw [hb₀] at hb'; cases hb'
  rw [hk₀] at hkd; cases hkd
  rw [hL.defn] at hdef; cases hdef
  obtain ⟨rfl, rfl, rfl⟩ := bindParams_fd_inv hL.target hv hbind
  exact ⟨_, rfl⟩
end

end TrackerTheorems.Ptrdiff
