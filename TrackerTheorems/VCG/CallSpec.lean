/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Spec
import TrackerTheorems.VCG.CallG
import TrackerTheorems.VCG.Reach

/-!
# A call of a function with a proved specification

A caller in the activation `a` calls the function whose block is `bg`, a
definition of unit `u` named `sym` (`FnBlock`), with the argument values
`vs`. Given the callee's `SilentSpec` and the facts a call step checks of
its definition (`Callee`: it is unit `u`'s definition of `sym`, not
variadic, of a type compatible with the call's, with no volatile
parameter, its result not returned in memory, not `_Noreturn`), the call
meets lvcc's generic callee interface `CalleeSpecH`
(`SilentSpec.calleeH`), with the relation the callee's postcondition.
So `exec_callH` (`TrackerTheorems/Logic/CallHeap.lean`) applies to it,
and the call is covered by this file's scalar call rules.
`exec_initPtrCallH` does not apply: it needs a pointer return, which
`ScalarRet` excludes.

The callee's parameters must be integers in range or pointers
(`ArgsFit`), which is what `TrackerTheorems/Logic/Frame.lean` binds; the
binding is then exactly `entryState`'s (`bindParams_entry`). The value
returned must be passable once the callee's objects die: an integer,
`void`'s missing value or any other value that is neither indeterminate
nor a pointer (`ScalarRet`); nauty's functions all return `int` or
`void`.

`reach_callG` is the same for an open specification, in the open
semantics, under the specification's invariant `I` of the state and the
trace and its waiting states `W`: `I` must be kept by the call's own
changes of memory (`IKeep`, `TrackerTheorems/VCG/Reach.lean`: reads, the
callee's frame pushed above every protected block, the frame freed), and
every execution returns into the caller with the postcondition, the trace
extended as the callee extends it, `I` holding there. The exception is
an execution that stops at a waiting state of `W`: it may idle there for
ever, or the environment may break its contract (`OpenSpec`, on choosing
`W`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- **The block `bg` is unit `u`'s function `sym`**, live. -/
def FnBlock (m : Mem) (bg : BlockId) (u : Nat) (sym : String) : Prop :=
  ∃ blk, m.blocks bg = some blk ∧ blk.alive ∧ blk.kind = .function (some u) sym

/-- **What a call step checks of the callee's definition**, from a caller
in unit `cu`, at the function type `fty` of the call. -/
structure Callee (L : Linked) (cu u : Nat) (sym : String) (d : FunctionDecl) (b : FunctionBody) (fty : FunType) :
    Prop where
  defn : L.funDefIn u sym = some (d, b)
  variadic : d.type.variadic = false
  compat : L.CompatTy u cu (.function d.type) (.function fty)
  vol : hasVolParam b = false
  retMem : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false
  noreturn : ¬ L.NoreturnFn d

/-- **A value the caller may receive whatever has died**: neither
indeterminate nor a pointer. -/
def ScalarVal (v : Val) : Prop := ¬ v.Indet ∧ ∀ q, v ≠ .ptr q

theorem ScalarVal.passable {v : Val} (h : ScalarVal v) (m : Mem) : Passable m v := by
  cases v with
  | ptr q => exact absurd rfl (h.2 q)
  | _ => exact h.1

theorem ScalarVal.int (z : Int) : ScalarVal (.int z) := ⟨by simp [Val.Indet], by simp⟩

theorem ScalarVal.void : ScalarVal .void := ⟨by simp [Val.Indet], by simp⟩

/-- A postcondition whose every value returned is a `ScalarVal`. -/
def ScalarRet (Post : Mem → Val → Mem → Prop) : Prop := ∀ m r M, Post m r M → ScalarVal r

section
variable {L : Linked} {u : Nat} {d : FunctionDecl} {b : FunctionBody}

/-- **The binding of integer and pointer parameters is `entryState`'s**:
from a sound memory, a binding exists (`bindParams_args`). -/
theorem bindParams_entry_exists {m : Mem} {vs : List Val} (hfit : ArgsFit L.target b.params.toList vs)
    (hok : MemOK m) :
    BindParams L (Act.start u d b) m b.params.toList vs (bindFrom (Act.start u d b) (paramNames b) m.next)
      (pushArgs (L.declTy u) m b.params.toList vs) (List.range' m.next b.params.size) := by
  obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
  have h := bindParams_args hfit (a := Act.start u d b) hs
  rwa [hfit.length, Array.length_toList] at h

/-- **The only binding of integer and pointer parameters** is
`entryState`'s. -/
theorem bindParams_entry {m : Mem} {vs : List Val} (hfit : ArgsFit L.target b.params.toList vs) {a' : Act}
    {m' : Mem} {bs : List BlockId} (h : BindParams L (Act.start u d b) m b.params.toList vs a' m' bs) :
    bs = List.range' m.next b.params.size ∧ a' = bindFrom (Act.start u d b) (paramNames b) m.next ∧
      m' = pushArgs (L.declTy u) m b.params.toList vs := by
  have := bindParams_args_inv hfit h
  rwa [hfit.length, Array.length_toList] at this
end

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {u : Nat} {sym : String} {d : FunctionDecl}
  {b : FunctionBody} {fty : FunType} {bg : BlockId} {es : Array Ast.Expr} {vs : List Val}

/-- The arguments agree with the parameters as the definition receives
them (`ArgsOK`), at the call's argument types: C17 6.5.2.2p7 for a call
through a prototype, p6 for a call with no prototype or of a K&R
definition. -/
abbrev ArgsAgree (L : Linked) (cu u : Nat) (b : FunctionBody) (d : FunctionDecl) (fty : FunType)
    (es : Array Ast.Expr) (vs : List Val) : Prop :=
  ArgsOK L.target (L.CompatTy cu u) (!fty.prototyped && b.knr) d.type.variadic (es.toList.map (·.ty.ty))
    (b.params.toList.map (·.incoming.ty.nonAtomic)) vs

/-- **A ready call of the callee has a step**, into its body. -/
theorem Callee.callStep (hC : Callee L a.unit u sym d b fty) (hfit : ArgsFit L.target b.params.toList vs)
    (hag : ArgsAgree L a.unit u b d fty es vs) {m : Mem} (hok : MemOK m) (hfb : FnBlock m bg u sym)
    (hpass : ∀ v ∈ vs, Passable m v) {r : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame} {fn : Ast.Expr}
    {gen : Bool} {ty : QualType} {fpf : Footprint} {kas : List RExpr} {x e' : RExpr} (hrf : Reads fpf)
    (hp : Plug r (.op (.call fn es fty gen) ty (.val (.ptr (.blk bg 0 .whole)) fpf :: kas)) x e')
    (hav : ArgVals kas vs) : ∃ s, CallStep L E log r c k a stk m none s := by
  obtain ⟨fps, hv, hfps⟩ := hav.valsOf
  obtain ⟨blk, hb, hal, hkd⟩ := hfb
  have hr : ∀ f ∈ fpf :: fps, Reads f := by
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hrf
    · exact hfps f hf
  obtain ⟨e'', hp'⟩ := VerifiedCC.Logic.Plug.any hp (.hole (fpf :: fps).flatten)
  exact ⟨_, .internal (p := .blk bg 0 .whole) (s := .whole) (vs := vs) hp' (by simp [valsOf, hv]) (noConflict_reads hr) (by simp [Mem.norm]) hb hal hkd hC.defn hC.variadic hC.compat
    hag hpass hC.vol (hC.retMem) (bindParams_entry_exists hfit hok)⟩

/-- **A callee with a silent specification meets `CalleeSpecH`**
(module documentation): the call's invariant is the callee's block
(`FnBlock`), its precondition of the arguments `vs` and their
passability; the relation is its postcondition. -/
theorem SilentSpec.calleeH {Pre : List Val → Mem → Prop} {Post : List Val → Mem → Val → Mem → Prop}
    (hS : SilentSpec L E u d b Pre Post) (hC : Callee L a.unit u sym d b fty)
    (hfit : ArgsFit L.target b.params.toList vs) (hag : ArgsAgree L a.unit u b d fty es vs)
    (hsc : ScalarRet (Post vs)) :
    CalleeSpecH L E log a (fun m => FnBlock m bg u sym ∧ Pre vs m ∧ ∀ v ∈ vs, Passable m v) (Post vs) bg es fty vs where
  internal hok hI hb := by
    obtain ⟨⟨blk', hb', -, hkd⟩, -⟩ := hI
    rw [hb] at hb'; cases hb'
    exact ⟨u, sym, d, b, hkd, hC.defn, hC.variadic, hC.vol, hC.retMem⟩
  step hok hI hp hargs := hC.callStep hfit hag hok hI.1 hI.2.2 reads_nil hp hargs
  ret hok hI hb hkd hdef hbind hex hk := by
    obtain ⟨⟨blk', hb', -, hkd'⟩, hpre, -⟩ := hI
    rw [hb] at hb'; cases hb'
    rw [hkd'] at hkd; cases hkd
    rw [hC.defn] at hdef; cases hdef
    obtain ⟨rfl, rfl, rfl⟩ := bindParams_entry hfit hbind
    refine hS log _ _ _ vs hok hpre fun k m₂ a' r hfn hu hok₂ hpo => ?_
    have hnr : ¬ L.NoreturnFn a'.fn := by rw [hfn]; exact hC.noreturn
    exact exec_retInternal (by rw [hfn, hu]; exact hC.retMem) ((hsc _ _ _ hpo).passable _) hnr (hex r)
      fun fp e' hpr => hk r _ fp e' hpo hok₂ hpr


/-! ### Into the callee and back -/

/-- **A call step of an expression whose ready calls are all of `bg`**
(`hpos`) is the callee's entry (`entryState`), silent, with the caller's
expression `e'` the expression with a hole where the call was. -/
theorem Callee.enter (hC : Callee L a.unit u sym d b fty) (hfit : ArgsFit L.target b.params.toList vs)
    {m : Mem} (hfb : FnBlock m bg u sym) {r : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame}
    (hpos : ∀ fn args fty' gen ty kids x e', Plug r (.op (.call fn args fty' gen) ty kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → ∃ fn' gen' ty' fpf kas, Reads fpf ∧ ArgVals kas vs ∧
        RExpr.op (.call fn args fty' gen) ty kids = .op (.call fn' es fty gen') ty' (.val (.ptr (.blk bg 0 .whole)) fpf :: kas))
    {l : Option Event} {s : State} (hcs : CallStep L E log r c k a stk m l s) :
    l = none ∧ ∃ fn gen ty fpf kas f e', Reads fpf ∧ ArgVals kas vs ∧
      Plug r (.op (.call fn es fty gen) ty (.val (.ptr (.blk bg 0 .whole)) fpf :: kas)) (.hole f) e' ∧ Reads f ∧
      s = entryState L u d b m vs (.internal e' c k a :: stk) := by
  obtain ⟨blk₀, hb₀, -, hkd₀⟩ := hfb
  have hint : CallsInternal L m r := by
    intro fn args fty' gen ty kids x e' p vs' fps b' blk hp hv hn hb
    obtain ⟨fn', gen', ty', fpf, kas, -, hav, he⟩ := hpos _ _ _ _ _ _ _ _ hp (valsOf_done hv)
    cases he
    obtain ⟨fps₀, hv₀, -⟩ := hav.valsOf
    simp [C.valsOf, hv₀] at hv
    obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn; subst hn
    rw [hb₀] at hb; cases hb
    exact ⟨u, sym, d, b, hkd₀, hC.defn, hC.variadic, hC.vol, hC.retMem⟩
  obtain ⟨rfl, fn, args, fty', gen, ty, kids, e', p, vs', fps, b', blk, u', sym', d', body, a', m', bs, hplug, hv, hn, hb,
    hkd, hdef, hbind, rfl⟩ := callStep_internal hint hcs
  refine ⟨rfl, ?_⟩
  obtain ⟨fn', gen', ty', fpf, kas, hrf, hav, he⟩ := hpos _ _ _ _ _ _ _ _ hplug (valsOf_done hv)
  cases he
  obtain ⟨fps₀, hv₀, hfr⟩ := hav.valsOf
  simp [C.valsOf, hv₀] at hv
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
  simp [Mem.norm] at hn; subst hn
  rw [hb₀] at hb; cases hb
  rw [hkd₀] at hkd; cases hkd
  rw [hC.defn] at hdef; cases hdef
  obtain ⟨rfl, rfl, rfl⟩ := bindParams_entry hfit hbind
  have hr : Reads (fpf :: fps₀).flatten := by simpa using reads_append hrf (reads_flatten hfr)
  exact ⟨_, _, _, fpf, kas, _, e', hrf, hav, hplug, hr, rfl⟩

/-- **The ready calls' preconditions hold** (`PreOK`) when every ready
call of `r` is of `bg` (`hpos`, as `Callee.enter`), a function block of
the units (`FnBlock`): no ready call is of the environment, whatever its
contract. -/
theorem preOK_of_pos {m : Mem} (hfb : FnBlock m bg u sym) {r : RExpr}
    (hpos : ∀ fn args fty' gen ty kids x e', Plug r (.op (.call fn args fty' gen) ty kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → ∃ fn' gen' ty' fpf kas, Reads fpf ∧ ArgVals kas vs ∧
        RExpr.op (.call fn args fty' gen) ty kids = .op (.call fn' es fty gen') ty' (.val (.ptr (.blk bg 0 .whole)) fpf :: kas)) :
    PreOK L E log r a m := by
  obtain ⟨blk₀, hb₀, -, hkd₀⟩ := hfb
  have key : ∀ fn args fty' gen ty kids x e' p vs' fps b blk sym', Plug r (.op (.call fn args fty' gen) ty kids) x e' →
      valsOf kids = some (.ptr p :: vs', fps) → (∃ s, m.norm p = .blk b 0 s) → m.blocks b = some blk →
      blk.kind = .function none sym' → False := by
    intro fn args fty' gen ty kids x e' p vs' fps b blk sym' hp hv hn hb hkd
    obtain ⟨fn', gen', ty', fpf, kas, -, hav, he⟩ := hpos _ _ _ _ _ _ _ _ hp (valsOf_done hv)
    cases he
    obtain ⟨fps₀, hv₀, -⟩ := hav.valsOf
    simp [C.valsOf, hv₀] at hv
    obtain ⟨⟨rfl, -⟩, -⟩ := hv
    obtain ⟨s, hn⟩ := hn
    simp [Mem.norm] at hn; obtain ⟨rfl, -⟩ := hn
    rw [hb₀] at hb; cases hb
    rw [hkd₀] at hkd; cases hkd
  exact ⟨fun fn args fty' gen ty kids e' p vs' fps b blk sym' _ _ _ _ hp hv hn hb hkd _ _ _ =>
      (key _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hv hn hb hkd).elim,
    fun fn args fty' gen ty kids e' p vs' fps b s blk sym' hp hv hn hb hkd _ =>
      (key _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hv ⟨s, hn⟩ hb hkd).elim⟩

/-- **No ready call, no precondition** (`PreOK`): an expression with no
call node. -/
theorem preOK_none {m : Mem} {r : RExpr}
    (h : ∀ fn args fty' gen ty kids x e', Plug r (.op (.call fn args fty' gen) ty kids) x e' → False) :
    PreOK L E log r a m :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ _ _ _ _ _ => (h _ _ _ _ _ _ _ _ hp).elim,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ _ _ _ => (h _ _ _ _ _ _ _ _ hp).elim⟩

/-- **The callee's return into the caller**: from a return of a scalar
value (`ScalarVal`) by the callee `d`, into the caller's expression `e`
with a hole, every execution goes on in the caller with the value in the
hole, in the frame-freed memory. -/
theorem Callee.ret {Q : State → Prop} (hC : Callee L a.unit u sym d b fty) {w : Val} (hw : ScalarVal w)
    {k' : Cont} {a' : Act} (hfn : a'.fn = d) (hu : a'.unit = u) {e : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame} {m₂ : Mem}
    (hex : ∃ fp e', PlugRet e (.hole fp) (.val w fp.settleCall) e')
    (h : ∀ fp e', PlugRet e (.hole fp) (.val w fp.settleCall) e' → Exec L E log Q (.expr e' c k a stk (m₂.freeAll k'.scopes))) :
    Exec L E log Q (.ret w k' a' (.internal e c k a :: stk) m₂) :=
  exec_retInternal (by rw [hfn, hu]; exact hC.retMem) (hw.passable _) (by rw [hfn]; exact hC.noreturn) hex h

/-- What a call needs of the callee and its arguments, from the caller's
memory `m`: the block (`FnBlock`), the arguments passable. -/
structure CallOK (L : Linked) (a : Act) (u : Nat) (sym : String) (d : FunctionDecl) (b : FunctionBody) (fty : FunType)
    (bg : BlockId) (es : Array Ast.Expr) (vs : List Val) (m : Mem) : Prop where
  callee : Callee L a.unit u sym d b fty
  fit : ArgsFit L.target b.params.toList vs
  agree : ArgsAgree L a.unit u b d fty es vs
  ok : MemOK m
  fn : FnBlock m bg u sym
  pass : ∀ v ∈ vs, Passable m v

variable {f : Ast.Expr} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos}

/-- The ready calls of the call `f(e₁, …, eₙ)` as it is evaluated are
the call itself, of `bg` (`Callee.enter`'s `hpos`). -/
theorem CallG.pos {m : Mem} {k : RExpr} (h : CallG ⟨L, a⟩ m f es fty gen ty cat l bg k)
    (hv : argVals ⟨L, a⟩ m es.toList = some vs) :
    ∀ fn args fty' gen' ty' kids x e', Plug k (.op (.call fn args fty' gen') ty' kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → ∃ fn'' gen'' ty'' fpf kas, Reads fpf ∧ ArgVals kas vs ∧
        RExpr.op (.call fn args fty' gen') ty' kids = .op (.call fn'' es fty gen'') ty'' (.val (.ptr (.blk bg 0 .whole)) fpf :: kas) := by
  intro fn args fty' gen' ty' kids y e' hp hkd'
  obtain ⟨-, fpf, kas, hrf, hav, rfl⟩ := h.call_pos hv hp hkd'
  rcases readyG_plug hav hp with ⟨he, -⟩ | ⟨_, _, he⟩
  · exact ⟨_, _, _, fpf, kas, hrf, hav, he⟩
  · cases he

/-- **The call `f(e₁, …, eₙ)` enters the callee**: from the memory `m₀`,
the designator `f` evaluating to `bg` (`hfs`) and the arguments to `vs`,
every execution reaches the callee's entry, the caller's expression a hole
with a footprint of reads. -/
theorem exec_enterG {c : ExprCont} {kk : Cont} {stk : List Frame} {m₀ : Mem} (hc : NotAsm c)
    (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) :
    Exec L E log (fun s => ∃ fp, Reads fp ∧ s = entryState L u d b m₀ vs (.internal (.hole fp) c kk a :: stk))
      (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀) := by
  refine exec_callsP (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M k => M = m₀ ∧ CallG ⟨L, a⟩ M f es fty gen ty cat l bg k) μ hc ?_ ?_ ?_ ?_ ?_ m₀ _ ⟨rfl, .src⟩
  · rintro M k ⟨rfl, h⟩ hd
    simp [h.done] at hd
  · rintro M k ⟨rfl, h⟩ hd
    have hrd := h.redexes
    refine ⟨preOK_of_pos hk.fn (h.pos hv), hrd.plug, hrd.plugRet, not_exprConflict_of_reads h.reads, ?_⟩
    intro fn args fty' gen' ty' kids y e' hp hkd' _
    obtain ⟨-, fpf, kas, hrf, hav, rfl⟩ := h.call_pos hv hp hkd'
    obtain ⟨s, hs'⟩ := hk.callee.callStep hk.fit hk.agree hk.ok hk.fn hk.pass hrf (Plug.here (r' := .hole [])) hav
    exact ⟨none, s, hs'⟩
  · rintro M k ⟨rfl, h⟩ hd
    rcases h.progress hv with ⟨r₀, y, r', hp, hb, hred⟩ | ⟨fpf, kas, hrf, hav, rfl⟩
    · exact step_of_red (not_exprConflict_of_reads h.reads) hb hp hred
    · obtain ⟨s, hs'⟩ := hk.callee.callStep hk.fit hk.agree hk.ok hk.fn hk.pass hrf (Plug.here (r' := .hole [])) hav
      exact ⟨s, .call (not_exprConflict_of_reads h.reads) hs' h.rmwOpen⟩
  · rintro M k ⟨rfl, h⟩ hd r₀ y r' m' hp hin hred
    obtain ⟨rfl, h', hlt⟩ := h.step hfs hv hp hin hred
    exact ⟨⟨rfl, h'⟩, hlt⟩
  · rintro M k ⟨rfl, h⟩ hd l' s hcs'
    obtain ⟨rfl, fn, gen', ty', fpf, kas, f', e', hrf, hav, hp, hfr, rfl⟩ :=
      hk.callee.enter hk.fit hk.fn (h.pos hv) hcs'
    refine ⟨rfl, .done (.inl ⟨f', hfr, ?_⟩)⟩
    obtain ⟨-, fpf', kas', -, hav', rfl⟩ := h.call_pos hv hp (fun kd hkd => by
      simp at hkd; rcases hkd with rfl | hkd
      · simp [RExpr.done]
      · exact hav.done kd hkd)
    rcases readyG_plug hav' hp with ⟨-, rfl⟩ | ⟨_, _, he⟩
    · rfl
    · cases he

/-- **The call `f(e₁, …, eₙ)` of a callee with a silent specification**
returns into the caller (module documentation): every execution reaches
a value `w` with a footprint of reads, in a sound memory `M` with the
callee's postcondition `Post vs m₀ w M`. -/
theorem exec_callG {Q : State → Prop} {Pre : List Val → Mem → Prop} {Post : List Val → Mem → Val → Mem → Prop}
    {c : ExprCont} {kk : Cont} {stk : List Frame} {m₀ : Mem} (hc : NotAsm c) (hS : SilentSpec L E u d b Pre Post)
    (hk : CallOK L a u sym d b fty bg es vs m₀) (hpre : Pre vs m₀) (hsc : ∀ w M, Post vs m₀ w M → ScalarVal w)
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (h : ∀ w M fp, Post vs m₀ w M → MemOK M → Reads fp → Exec L E log Q (.expr (.val w fp) c kk a stk M)) :
    Exec L E log Q (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀) := by
  refine (exec_enterG (gen := gen) (ty := ty) (cat := cat) (l := l) hc hk hfs hv).bind ?_
  rintro _ ⟨fp, hfp, rfl⟩
  refine hS log Q m₀ _ vs hk.ok hpre fun k' m₂ a' w hfn hu hok₂ hpo => ?_
  refine hk.callee.ret (hsc _ _ hpo) hfn hu ⟨fp, _, .here⟩ fun fp' e' hpr => ?_
  obtain ⟨he, rfl⟩ := plugRet_hole hpr
  cases he
  exact h w _ _ hpo hok₂ (reads_settleCall hfp)

/-- **The call `f(e₁, …, eₙ)` enters the callee**, in the open semantics
under an invariant `I` kept by the reads of the designator and the
arguments (`IKeep`): from the memory `m₀`, as `exec_enterG`. The cut at
the entry gives no `I` there; `reach_callG` establishes it. -/
theorem reach_enterG {I W : State × List Event → Prop} {K : BlockId → Prop} {c : ExprCont} {kk : Cont}
    {stk : List Frame} {m₀ : Mem} (hc : NotAsm c) (hk : CallOK L a u sym d b fty bg es vs m₀) (hIK : IKeep I K)
    (hI : I (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀, log))
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) :
    Reach (openLTS L E) I W
      (fun c' => ∃ fp, Reads fp ∧ c' = (entryState L u d b m₀ vs (.internal (.hole fp) c kk a :: stk), log))
      (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀, log) := by
  refine reach_calls (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M k => M = m₀ ∧ CallG ⟨L, a⟩ M f es fty gen ty cat l bg k) μ hc ?_ ?_ ?_ ?_ ?_ ?_ m₀ _ ⟨rfl, .src⟩
  · rintro M k ⟨rfl, -⟩
    exact hIK.same rfl rfl hI
  · rintro M k ⟨rfl, h⟩ hd
    simp [h.done] at hd
  · rintro M k ⟨rfl, h⟩ hd
    have hrd := h.redexes
    refine ⟨preOK_of_pos hk.fn (h.pos hv), hrd.plug, hrd.plugRet, not_exprConflict_of_reads h.reads, ?_⟩
    intro fn args fty' gen' ty' kids y e' hp hkd' _
    obtain ⟨-, fpf, kas, hrf, hav, rfl⟩ := h.call_pos hv hp hkd'
    obtain ⟨s, hs'⟩ := hk.callee.callStep hk.fit hk.agree hk.ok hk.fn hk.pass hrf (Plug.here (r' := .hole [])) hav
    exact ⟨none, s, hs'⟩
  · rintro M k ⟨rfl, h⟩ hd
    rcases h.progress hv with ⟨r₀, y, r', hp, hb, hred⟩ | ⟨fpf, kas, hrf, hav, rfl⟩
    · exact step_of_red (not_exprConflict_of_reads h.reads) hb hp hred
    · obtain ⟨s, hs'⟩ := hk.callee.callStep hk.fit hk.agree hk.ok hk.fn hk.pass hrf (Plug.here (r' := .hole [])) hav
      exact ⟨s, .call (not_exprConflict_of_reads h.reads) hs' h.rmwOpen⟩
  · rintro M k ⟨rfl, h⟩ hd r₀ y r' m' hp hin hred
    obtain ⟨rfl, h', hlt⟩ := h.step hfs hv hp hin hred
    exact ⟨⟨rfl, h'⟩, hlt⟩
  · rintro M k ⟨rfl, h⟩ hd l' s hcs'
    obtain ⟨rfl, fn, gen', ty', fpf, kas, f', e', hrf, hav, hp, hfr, rfl⟩ :=
      hk.callee.enter hk.fit hk.fn (h.pos hv) hcs'
    refine ⟨rfl, .done (.inl ⟨f', hfr, ?_⟩)⟩
    obtain ⟨-, fpf', kas', -, hav', rfl⟩ := h.call_pos hv hp (fun kd hkd => by
      simp at hkd; rcases hkd with rfl | hkd
      · simp [RExpr.done]
      · exact hav.done kd hkd)
    rcases readyG_plug hav' hp with ⟨-, rfl⟩ | ⟨_, _, he⟩
    · rfl
    · cases he

/-- **The call `f(e₁, …, eₙ)` of a callee with an open specification**,
in the open semantics: as `exec_callG`, under the invariant `I` of the
callee's specification, kept by every change of memory that keeps the
protected blocks `K` (`IKeep`), all of them below `m₀.next` (so not the
callee's frame); the trace extended as the callee's postcondition says,
and `I` given at the caller's state the call returns to. -/
theorem reach_callG {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    {c : ExprCont} {kk : Cont} {stk : List Frame} {m₀ : Mem} (hc : NotAsm c) (hstk : Internal stk)
    (hS : OpenSpec L E I W u d b Pre Post) (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀, log))
    (hpre : Pre log vs m₀) (hsc : ∀ w log' M, Post log vs m₀ w log' M → ScalarVal w)
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (h : ∀ w log' M fp, Post log vs m₀ w log' M → MemOK M → Reads fp →
      I (.expr (.val w fp) c kk a stk M, log') →
      Reach (openLTS L E) I W Q (.expr (.val w fp) c kk a stk M, log')) :
    Reach (openLTS L E) I W Q (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀, log) := by
  refine (reach_enterG (W := W) (gen := gen) (ty := ty) (cat := cat) (l := l) hc hk hIK hI hfs hv).bind ?_
  rintro _ ⟨fp, hfp, rfl⟩
  have hIe : I (entryState L u d b m₀ vs (.internal (.hole fp) c kk a :: stk), log) :=
    hIK _ _ log m₀ _ rfl rfl (Kept.pushArgs hk.fit hk.ok.fresh hK) hI
  refine hS log Q m₀ _ vs hstk hIe hk.ok hpre fun k' m₂ a' w log' hI' hfn hu hok₂ hpo => ?_
  refine reach_retInternal (by rw [hfn, hu]; exact hk.callee.retMem) ((hsc _ _ _ hpo).passable _)
    (by rw [hfn]; exact hk.callee.noreturn) ⟨fp, _, .here⟩ hI' fun fp' e' hpr => ?_
  obtain ⟨he, rfl⟩ := plugRet_hole hpr
  cases he
  exact h w log' _ _ hpo hok₂ (reads_settleCall hfp) (hIK _ _ log' m₂ _ rfl rfl (Kept.freeAll m₂ _) hI')
end

end VerifiedCC.Logic.VCG
