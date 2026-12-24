/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.PrintSpec
import TrackerTheorems.Logic.CallArg
import TrackerTheorems.Logic.Internal

/-!
# A call of `print_long`

A ready call `print_long(x)`, for a `long` `x`, from an activation of
the unit `u` that `PlLink`'s function-type compatibility is about, from a sound memory
(`MemOK`) with `print_long`'s and `putchar`'s blocks live (`PlBlocks`),
under the link's premises (`PlLink`) and with a read-only argument
footprint, makes a silent step into its body, with the frame `PrintSpec` starts from (`pl_callStep`); that
step is its only one (`pl_callStep_inv`). Both `main`'s call and
`print_long`'s own recursive call use these.
-/

namespace TrackerTheorems.Cells

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

section
variable {L : Linked} {E : EnvSpec} {u bp bc : Nat} {log : List Event} {a : Act} {m : Mem} {t : QualType}
  {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} {x : Int} {fpa : Footprint} {c : ExprCont}
  {kk : Cont} {stk : List Frame}

/-- The ready call of `print_long`. -/
abbrev plReady (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos) (e : Ast.Expr) (bp : BlockId) (x : Int)
    (fpa : Footprint) : RExpr :=
  ready1 (.global "print_long" none) t lv pT lf e plFty false tVoid bp x fpa

/-- A `long` value fits `long`'s 8 signed bytes. -/
theorem fits_long {x : Int} (h0 : -2 ^ 63 ≤ x) (h1 : x < 2 ^ 63) : Fits true 8 x := by
  simp only [Fits, ↓reduceIte]; exact ⟨h0, h1⟩

theorem plArgs_fit (hT : L.target = Target.x86_64_linux) (h0 : -2 ^ 63 ≤ x) (h1 : x < 2 ^ 63) :
    ArgsFit L.target plBody.params.toList [.int x] := by
  rw [plBody_params]
  exact .int (plParam_int hT) (fits_long h0 h1) .nil

theorem bindParams_pl (hT : L.target = Target.x86_64_linux) (h0 : -2 ^ 63 ≤ x) (h1 : x < 2 ^ 63)
    {pl : BlockId → Nat} {X : Nat} (hs : CallSlot m pl X) :
    BindParams L (Act.start u plDecl plBody) m plBody.params.toList [Val.int x] (plAct u m.next)
      (plEntry L u m x) (List.range' m.next 1) := by
  have := bindParams_args (plArgs_fit hT h0 h1) (a := Act.start u plDecl plBody) hs
  rwa [plBody_names] at this

theorem pl_callsInternal (hL : PlLink L E u bp bc) (hb : PlBlocks u bp bc m) {y : Int} :
    CallsInternal L m (plReady t lv pT lf e bp y fpa) := by
  intro fn args fty gen ty kids x' e' p vs fps b blk hplug hv hn hb'
  obtain ⟨⟨blk₀, hb₀, -, hk₀⟩, -⟩ := hb
  rcases ready1_plug hplug with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
  simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
  simp [Mem.norm] at hn; subst hn
  rw [hb₀] at hb'; cases hb'
  exact ⟨u, "print_long", plDecl, plBody, hk₀, hL.defn, plDecl_variadic, plBody_hasVolParam, rfl⟩

/-- **The call of `print_long`**, from an activation of unit `u`
(`a.unit = u`), from a sound memory with the blocks
`PlBlocks` asks, under `PlLink`, its argument a `long` and its
footprint reads only, enters its body, in the frame `PrintSpec` starts
from: its parameter in a cell at `m.next`
(`plEntry`), in the activation `plAct u m.next`. -/
theorem pl_callStep (hL : PlLink L E u bp bc) (hu : a.unit = u) (hok : MemOK m) (hb : PlBlocks u bp bc m)
    (he : e.ty.ty = .int .long) (h0 : -2 ^ 63 ≤ x) (h1 : x < 2 ^ 63) (hfa : Reads fpa) :
    CallStep L E log (plReady t lv pT lf e bp x fpa) c kk a stk m none
      (.stmt plBody.body (.endBlock (List.range' m.next 1) .stop) (plAct u m.next)
        (.internal (.hole [[], fpa].flatten) c kk a :: stk) (plEntry L u m x)) := by
  obtain ⟨⟨blk, hblk, hal, hkd⟩, -⟩ := hb
  obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
  refine .internal .here rfl (noConflict_reads (by simp; exact ⟨reads_nil, hfa⟩)) rfl hblk hal hkd hL.defn
    plDecl_variadic (by rw [hu, ← plDecl_type]; exact hL.compat) ?_
    (fun v hv => by simp at hv; subst hv; simp [Passable, Val.Indet]) plBody_hasVolParam rfl
    (bindParams_pl hL.target h0 h1 hs)
  rw [hu, plBody_incoming]
  simp only [List.map, he]
  exact .cons (.inl hL.argCompat) .nil

/-- The call step of `print_long` is the one `pl_callStep` makes. -/
theorem pl_callStep_inv (hL : PlLink L E u bp bc) (hb : PlBlocks u bp bc m) (h0 : -2 ^ 63 ≤ x) (h1 : x < 2 ^ 63)
    {s : State} (hs : CallStep L E log (plReady t lv pT lf e bp x fpa) c kk a stk m none s) :
    s = .stmt plBody.body (.endBlock (List.range' m.next 1) .stop) (plAct u m.next)
        (.internal (.hole [[], fpa].flatten) c kk a :: stk) (plEntry L u m x) := by
  obtain ⟨-, fn, args, fty, gen, ty, kids, e', p, vs, fps, b', blk, u', sym, d, body, a', m'', bs, hplug, hv,
    hnorm, hb', hkd, hdef, hbind, rfl⟩ := callStep_internal (pl_callsInternal hL hb) hs
  obtain ⟨⟨blk₀, hb₀, -, hk₀⟩, -⟩ := hb
  rcases ready1_plug hplug with ⟨he, rfl⟩ | ⟨w, fp, he⟩ <;> cases he
  simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
  simp [Mem.norm] at hnorm; subst hnorm
  rw [hb₀] at hb'; cases hb'
  rw [hk₀] at hkd; cases hkd
  rw [hL.defn] at hdef; cases hdef
  have := bindParams_args_inv (plArgs_fit hL.target h0 h1) hbind
  rw [plBody_names] at this
  obtain ⟨rfl, rfl, rfl⟩ := this
  rfl
end

end TrackerTheorems.Cells
