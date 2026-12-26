/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CallArg
import TrackerTheorems.Logic.Internal
import TrackerTheorems.Logic.Frame
import VerifiedCCLogic.Lvalue
import VerifiedCCLogic.PtrStmt

/-!
# A function returning its pointer parameter, converted

(Sketch; the definition is normative.) A function of one pointer parameter whose body returns it converted to
another pointer type,

    static const unsigned char *bytes_of(const unsigned *w) { return (const unsigned char *)w; }

(`CastFn`: the shape of the definition, the conversion a
`pointerToPointer` one: C17 6.3.2.3p7 between object pointer types,
6.3.2.3p2 when it adds qualifiers, 6.3.2.3p1 to or from `void *`), meets
the generic callee interface (`castCallee`, `CalleeSpec`): a call from
an activation of the definition's unit `u` (a call from another
translation unit, through a compatible prototype, is not covered) with
the argument a block pointer `.blk b o .whole` of a live block, `o` a
multiple of the alignment `ptrAlign` gives for the result's pointee type
and the block aligned to it by its recorded alignment or its fixed
address (`CastArg`, `BlkAligned`; for an ordinary character
pointee that is 1 on this target, so every offset qualifies), returns
the same pointer, silently, in a sound memory that keeps the caller's.
`CastArg` asks no bounds: callers establish those for any later access
(C17 6.5.3.2p4, 6.5.6p8).

* (Sketch; the definition is normative.) `ptrVal_rdLocal`: the rvalue of an unqualified object or `void`
  pointer local (a `.ptr` access chunk; not a function pointer, whose
  chunk is `.fnPtr`, C17 6.2.5p20) is the pointer its cell holds, when the cell's eight bytes are the fragments
  of one stored pointer (`ptrCellAt`; bytes written otherwise, such as
  the zero bytes `memset(&p, 0, sizeof p)` leaves, which read as null
  through `Mem.Decode.ptrInts`, are not covered);
* (Sketch; the definition is normative.) `ptrVal_castLocal`: `(T *)p`, elaborated as `.conv .pointerToPointer`
  (an identity cast, elaborated as `.conv .cast`, is not covered), for
  `p` such a local whose cell holds the fragments of one stored
  `.blk b o .whole`, is `.blk b o .whole` when the block is live, `o` is a multiple of
  `T`'s alignment and the block is aligned to it (`BlkAligned`,
  `castPtr_aligned`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem LeanCFrontend LeanCFrontend.Ast

/-- **The rvalue of a pointer local** `x`, not `volatile`, of an object or
`void` pointer type `t` of 8 bytes (a `.ptr` access chunk; a function
pointer's is `.fnPtr`), unqualified (the lvalue and its rvalue have the one
type `t`, C17 6.3.2.1p2; the pointee may be qualified): the pointer its
cell `b` holds, when the cell's eight bytes are the fragments of one
stored pointer (`ptrCellAt`). Other bytes, such as the zero bytes
`memset(&x, 0, sizeof x)` leaves (C17 7.24.6.1p2), which `C.Step` reads
as null (`Mem.Decode.ptrInts`), are not covered. (Sketch; the definition is normative.) -/
theorem ptrVal_rdLocal {X : Ctx} {m : Mem} {x : String} {t : QualType} {l₁ l₂ : SrcPos} {b : BlockId} {q : Ptr}
    (ht : ptrTy t = true) (hd : declVol X (.local x) = false) (hb : refBlock X (.local x) = some b)
    (ha : accessOf X.L.target (X.L.enums X.act.unit) t = some (.ptr, 8)) (hq : ptrCellAt m b 0 8 = some q) :
    ptrVal X m (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) false false []) t .rvalue l₂) = some q := by
  simp [ptrVal, readPtr, ht, hd, hb, ha, hq]

/-- **`(T *)x`**, elaborated as `.conv .pointerToPointer` (an identity
cast is elaborated as `.conv .cast` and is not covered), for an
unqualified object or `void` pointer local `x` (a `.ptr` access chunk,
not a function pointer's `.fnPtr`) whose cell's eight bytes are the fragments
of one stored `.blk b o .whole` (`ptrCellAt`, as for `ptrVal_rdLocal`; zero
bytes are not covered), a block pointer of a live block with `o` a multiple of the alignment
`ptrAlign` gives for `T` and the block aligned to it (`BlkAligned`)
(C17 6.3.2.3p7 between object pointer types): the same pointer.
No bounds are asked. -/
theorem ptrVal_castLocal {X : Ctx} {m : Mem} {x : String} {t ty : QualType} {q₀ q : QualType} {l₁ l₂ l₃ : SrcPos}
    {f₁ f₂ : Bool} {b bx : BlockId} {o : Nat} {blk : Block}
    (ht : ptrTy t = true) (hd : declVol X (.local x) = false) (hbx : refBlock X (.local x) = some bx)
    (ha : accessOf X.L.target (X.L.enums X.act.unit) t = some (.ptr, 8)) (hq : ptrCellAt m bx 0 8 = some (.blk b o .whole))
    (htt : t.ty = .pointer q₀) (hty : ty.ty = .pointer q)
    (hblk : m.blocks b = some blk) (hal : blk.alive = true) (hoff : ptrAlign X.L.target (X.L.prog X.act.unit) q ∣ o)
    (hba : BlkAligned blk (ptrAlign X.L.target (X.L.prog X.act.unit) q)) :
    ptrVal X m (.mk (.conv .pointerToPointer
      (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) false false []) t .rvalue l₂) f₁ f₂ []) ty .rvalue l₃) =
      some (.blk b o .whole) := by
  rw [ptrVal_pconv (ptrVal_rdLocal ht hd hbx ha hq)]
  simp only [Ast.Expr.ty, htt, hty]
  exact castPtr_aligned hblk hal hoff hba

/-- `return (T *)p;`, the cast function's body, with the conversion a
`.conv .pointerToPointer` one (not an identity cast, which the frontend
elaborates as `.conv .cast`) and `p` read at its unqualified pointer
type `tP`. -/
abbrev castRetS (pn : String) (tP tR : QualType) (l₁ l₂ l₃ : SrcPos) (f₁ f₂ : Bool) : Stmt :=
  .ret (some (.mk (.conv .pointerToPointer
    (.mk (.conv .lvalue (.mk (.var (.local pn)) tP .lvalue l₁) false false []) tP .rvalue l₂) f₁ f₂ []) tR .rvalue l₃))

/-- **A cast function**: unit `u` defines `sym` as `d` with `body`, of
type `tR (tP)` with a prototype, not `noreturn`, its one parameter
`pn` an unqualified pointer of type `tP` (to `q₀`, which may be
qualified; `PtrParam`), not `volatile`, its body
`{ return (tR) pn; }` with `tR` a pointer to `q`, the cast's type the
return type itself (`castRetS`: a cast to another type, which the
`return` then converts as if by assignment, C17 6.8.6.4p3, is not
covered); its type and parameter
type compatible with themselves (what a call checks). -/
structure CastFn (L : Linked) (u : Nat) (sym : String) (d : FunctionDecl) (body : FunctionBody) (pn : String)
    (tP tR q₀ q : QualType) : Prop where
  target : L.target = Target.x86_64_linux
  defn : L.funDefIn u sym = some (d, body)
  type : d.type = .mk tR [tP] false true
  compat : L.CompatTy u u (.function d.type) (.function (.mk tR [tP] false true))
  argCompat : L.CompatTy u u tP.ty tP.ty
  hasVol : hasVolParam body = false
  noret : ¬ L.NoreturnFn d
  param : ∃ p₁, body.params.toList = [p₁] ∧ PtrParam L.target p₁ ∧ p₁.var.name = pn ∧
    p₁.incoming.ty.nonAtomic = tP.ty
  vol : ∀ b, declVol ⟨L, bindFrom (Act.start u d body) [pn] b⟩ (.local pn) = false
  ptr : ptrTy tP = true
  access : accessOf L.target (L.enums u) tP = some (.ptr, 8)
  tP_ty : tP.ty = .pointer q₀
  tR_ty : tR.ty = .pointer q
  body_eq : ∃ l₁ l₂ l₃ f₁ f₂, body.body = .block #[] #[castRetS pn tP tR l₁ l₂ l₃ f₁ f₂]

/-- A cast function's result, a pointer, is not returned in memory. -/
theorem CastFn.retNotMem {L : Linked} {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody} {pn : String}
    {tP tR q₀ q : QualType} (hF : CastFn L u sym d body pn tP tR q₀ q) :
    retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false := by
  rw [hF.type]; show retInMem _ _ _ tR.ty = false; rw [hF.tR_ty]; rfl

/-- **What a call of the cast function needs of the memory**: `bf` the
live block of the function `sym` defined in unit `u`
(`.function (some u) sym`), and the argument `.blk b o .whole` a block pointer of a live block,
`o` a multiple of the alignment `ptrAlign` gives for `q`, the result's
pointee type, and the block aligned to it (`BlkAligned`: by its recorded
alignment or its fixed address). No size or bounds
check: callers establish what a later access needs (C17 6.5.3.2p4,
6.5.6p8). A null argument (`.addr 0`), whose conversion is defined
(6.3.2.3p2, p4), is not a block pointer and not covered. (Sketch; the
definition is normative.) -/
def CastArg (L : Linked) (u : Nat) (sym : String) (bf b o : Nat) (q : QualType) (m : Mem) : Prop :=
  (∃ blk, m.blocks bf = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) sym) ∧
    ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ ptrAlign L.target (L.prog u) q ∣ o ∧
      BlkAligned blk (ptrAlign L.target (L.prog u) q)

/-- `CastArg` holds of every memory that keeps the blocks. -/
theorem CastArg.of_blocks {L : Linked} {u : Nat} {sym : String} {bf b o : Nat} {q : QualType} {m m' : Mem}
    (h : CastArg L u sym bf b o q m) (hf : m'.blocks bf = m.blocks bf) (hb : m'.blocks b = m.blocks b) :
    CastArg L u sym bf b o q m' := by
  obtain ⟨⟨blk, h1, h2, h3⟩, blk', h4, h5⟩ := h
  exact ⟨⟨blk, hf.trans h1, h2, h3⟩, blk', hb.trans h4, h5⟩

section
variable {L : Linked} {E : EnvSpec} {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody} {pn : String}
  {tP tR q₀ q : QualType}

/-- **A call of a cast function returns its argument**, as the generic
callee interface says (`CalleeSpec`): the call is made from an
activation of unit `u`, with one argument expression of type `tP` whose
value is `.blk b o .whole`, from a memory with `CastArg`. (Sketch; the definition is normative.) -/
theorem castCallee (hF : CastFn L u sym d body pn tP tR q₀ q) (log : List Event) {a : Act} (ha : a.unit = u)
    {bf b o : Nat} {es : Array Ast.Expr} (hty : es.toList.map (·.ty.ty) = [tP.ty]) :
    CalleeSpec L E log a (CastArg L u sym bf b o q) bf es (.mk tR [tP] false true) [.ptr (.blk b o .whole)]
      (.ptr (.blk b o .whole)) where
  internal hok hI hb := by
    obtain ⟨⟨blk', hb', -, hkd⟩, -⟩ := hI
    rw [hb] at hb'; cases hb'
    have hv : d.type.variadic = false := by rw [hF.type]; rfl
    exact ⟨u, sym, d, body, hkd, hF.defn, hv, hF.hasVol, hF.retNotMem⟩
  step {m r c k stk fn gen ty kas x e'} hok hI hp hargs := by
    obtain ⟨fps, hv, hfps⟩ := hargs.valsOf
    obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
    obtain ⟨p₁, hps, hpp, hpn, hinc⟩ := hF.param
    obtain ⟨e'', hp'⟩ := VerifiedCC.Logic.Plug.any hp (.hole ([] :: fps).flatten)
    obtain ⟨⟨blk, hblk, hal, hkd⟩, blk', hb', hal', -⟩ := hI
    have hfit : ArgsFit L.target body.params.toList [.ptr (.blk b o .whole)] := by rw [hps]; exact .ptr hpp .nil
    have hc : L.CompatTy a.unit u tP.ty tP.ty := by rw [ha]; exact hF.argCompat
    have hvs : valsOf (.val (.ptr (.blk bf 0 .whole)) [] :: kas) = some (.ptr (.blk bf 0 .whole) :: [.ptr (.blk b o .whole)], [] :: fps) := by
      simp [valsOf, hv]
    refine ⟨_, .internal hp' hvs (noConflict_reads ?_) rfl hblk hal hkd hF.defn
      (by rw [hF.type]; rfl) (by rw [ha]; exact hF.compat) ?_ ?_ hF.hasVol hF.retNotMem (bindParams_args hfit hs)⟩
    · intro f hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact reads_nil
      · exact hfps f hf
    · rw [hty, hps]
      simp only [List.map_cons, List.map_nil, hinc]
      exact .cons (.inl hc) .nil
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      simpa [Passable, Val.Indet, Mem.norm, LivePtr, Mem.isAlive, hb'] using hal'
  ret {Q m e c k stk blk u' sym' d' body' a' m' bs} hok hI hb hkd hdef hbind hex hk := by
    obtain ⟨⟨blk₀, hb₀, -, hk₀⟩, blkq, hbq, halq, hoff, hba⟩ := hI
    rw [hb] at hb₀; cases hb₀
    rw [hk₀] at hkd; cases hkd
    rw [hF.defn] at hdef; cases hdef
    obtain ⟨p₁, hps, hpp, hpn, -⟩ := hF.param
    have hfit : ArgsFit L.target body.params.toList [.ptr (.blk b o .whole)] := by rw [hps]; exact .ptr hpp .nil
    obtain ⟨rfl, rfl, rfl⟩ := bindParams_args_inv hfit hbind
    have hnames : body.params.toList.map (·.var.name) = [pn] := by rw [hps]; simp [hpn]
    rw [hnames]
    obtain ⟨l₁, l₂, l₃, f₁, f₂, hbody⟩ := hF.body_eq
    rw [hbody]
    have hbl : b < m.next := Nat.lt_of_not_le fun h' => by rw [hok.fresh _ h'] at hbq; cases hbq
    have hbq' : (pushArgs (L.declTy u) m body.params.toList [.ptr (.blk b o .whole)]).blocks b = some blkq := by
      rw [pushArgs_blocks_lt hfit hbl, hbq]
    have hcell := (pushArgs_ptr (dt := L.declTy u) hfit m 0 (by simp) rfl).1
    simp only [Nat.add_zero] at hcell
    have hv := ptrVal_castLocal (X := ⟨L, bindFrom (Act.start u d body) [pn] m.next⟩) (l₁ := l₁) (l₂ := l₂)
      (l₃ := l₃) (f₁ := f₁) (f₂ := f₂) hF.ptr (hF.vol m.next) (by simp [refBlock, bindFrom, Act.bind])
      hF.access hcell hF.tP_ty hF.tR_ty hbq' halq hoff hba
    refine exec_block_nil (exec_nullSeq (exec_retPtr hv ?_))
    have hpush := pushArgs_pushed (dt := L.declTy u) hfit m
    have hokE : MemOK (pushArgs (L.declTy u) m body.params.toList [.ptr (.blk b o .whole)]) := MemOK.pushArgs (dt := L.declTy u) hfit hok
    have hsc : (Cont.seq [] (.endBlock [] (.endBlock (List.range' m.next [Val.ptr (.blk b o .whole)].length) .stop))).scopes =
        List.range' m.next 1 := by simp [Cont.scopes]
    have hK := Keeps.callN hok.fresh hpush (Keeps.refl hokE.fresh)
    obtain ⟨pl, hpl⟩ := hokE.minv.consistent
    have hC := Keeps.callN_consistent hpush (Keeps.refl hokE.fresh) hpl
    have hpass : Passable (pushArgs (L.declTy u) m body.params.toList [.ptr (.blk b o .whole)]) (.ptr (.blk b o .whole)) := by
      simpa [Passable, Val.Indet, Mem.norm, LivePtr, Mem.isAlive, hbq'] using halq
    refine exec_retInternal hF.retNotMem hpass hF.noret hex
      fun fp e' hpr => ?_
    rw [hsc]
    exact hk _ fp e' hK (hok.keeps hK ⟨_, hC⟩) hpr
end

end VerifiedCC.Logic
