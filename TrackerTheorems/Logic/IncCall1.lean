/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Call1
import TrackerTheorems.Logic.IncAsgCall

/-!
# `f(*(O + I))`, the argument converted

The call `f(A)` whose one argument `A` is the object `*(O + I)` read
(`Lc`, its lvalue conversion, C17 6.3.2.1p2) and converted as if by
assignment (`Ac`, 6.5.2.2p7) to the parameter's integer type, `I` an
increment or decrement of an integer variable (`IncAsg`'s `IAS`):
`putchar(buf[--len])`. `I`'s store is a side effect of the argument,
made before the call (6.5.2.2p10), at any point of the argument's
evaluation the semantics allows: at once, or deferred (`.pend`) and
lifted through the conversions (`Red.pendLift`) until it is made. The
forms are `IncAsg`'s (`DF`) under the two conversions (`LF`, `XF`), with
those under `I`'s pending store (`LF0`, `AF0`), and the call's (`KF`).
From the source, every execution reaches the call ready to be made, its
argument's value the converted byte read, with `I`'s store made
(`exec_call1Inc`). The argument's footprint has `I`'s write, so the call
is made by `reach_putchar`.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- The two conversions over `*(O + I)`: its lvalue conversion, to `tC`,
and that converted as if by assignment, to `tA`. -/
structure LdC where
  cL : Bool
  fL : Bool
  rL : List ConvKind
  tC : QualType
  catC : ValueCat
  lC : SrcPos
  cA : Bool
  fA : Bool
  rA : List ConvKind
  tA : QualType
  catA : ValueCat
  lA : SrcPos

namespace LdC
variable (S : IAS) (D : LdC)

/-- `*(O + I)`, read. -/
abbrev Lc : Ast.Expr := .mk (.conv .lvalue S.Lx D.cL D.fL D.rL) D.tC D.catC D.lC
/-- The value read, converted. -/
abbrev Ac : Ast.Expr := .mk (.conv .assign (D.Lc S) D.cA D.fA D.rA) D.tA D.catA D.lA
/-- The read's node. -/
abbrev nL : ExprNode := .conv .lvalue S.Lx D.cL D.fL D.rL
/-- The conversion's node. -/
abbrev nA : ExprNode := .conv .assign (D.Lc S) D.cA D.fA D.rA

end LdC

/-- The premises of the read: `*(O + I)` a non-volatile integer lvalue
of `n` bytes, whose object holds `c` before and after `I`'s store, and
the conversions between integer types. -/
structure LdC.OK (L : Linked) (a : Act) (m : Mem) (S : IAS) (D : LdC) (n : Nat) (sg : Bool) (al : Nat)
    (c : Int) (kC kA : IntKind) : Prop where
  vol : S.tL.quals.volatile = false
  tL : S.tL.ty = .int kC
  tC : D.tC.ty = .int kC
  tA : D.tA.ty = .int kA
  acc : accessOf L.target (L.enums a.unit) S.tL = some (.int n sg, al)
  cell : ∀ M, S.InM L.target m M → cellValAt M S.bo S.off n sg al = some c

/-! ### The read's node -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS} {D : LdC} {n : Nat} {sg : Bool} {al : Nat} {c : Int}
  {kC kA : IntKind}

/-- The read's touch. -/
abbrev LdC.touch (M : Mem) (S : IAS) (n : Nat) (sg : Bool) : Touch :=
  ⟨false, S.bo, S.off, (Chunk.int n sg).size, false, false, MemberRepr M S.bo S.off S.Lx, touchKindAt M S.bo S.off (.int n sg) S.Lx⟩

theorem wat_touch {M : Mem} {fp : Footprint} (hf : WAt S.bx fp) : WAt S.bx (fp ++ [LdC.touch M S n sg]) :=
  wat_append hf (wat_reads fun t ht => by simp at ht; subst ht; rfl)

/-- **The read is inert** when its operand, once evaluated, is `q`, the
object holding `c` in every memory revealing more of `M`'s. -/
theorem inert_loadQ (hS : S.PtrOK L a m) (hD : D.OK L a m S n sg al c kC kA) {M : Mem}
    (hc : cellValAt M S.bo S.off n sg al = some c) {k : RExpr}
    (hk : k.done.isSome → ∃ fp, k = .loc S.q fp ∧ WAt S.bx fp)
    (hkb : ∀ x c i t ks, k ≠ .op (.bitField x c i) t ks) :
    Inert L a M (.op (D.nL S) D.tC [k]) := by
  have hvl := hD.vol
  have htl := hD.tL
  have hex : ∀ M₁, cellValAt M₁ S.bo S.off n sg al = some c → (∀ k' ∈ [k], k'.done.isSome) →
      ∃ r' m', Red ⟨L, a⟩ (.op (D.nL S) D.tC [k]) M₁ r' m' := by
    intro M₁ hc₁ hd
    obtain ⟨fp, rfl, hf⟩ := hk (hd k (by simp))
    exact ⟨_, _, .load hD.vol hD.acc (loadV_cellAt hc₁) (not_writeClash_wat hf hS.ne)⟩
  have hrv : ∀ {M₁}, Mem.RevealMore M M₁ → cellValAt M₁ S.bo S.off n sg al = some c := fun hrm => by
    rw [cellValAt_congr (shapeOf_revealMore hrm _)]; exact hc
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv <;> simp_all [Ast.Expr.ty]
    notVolRedex := by cases k <;> simp [VolRedex, Ast.Expr.ty, hD.vol]
    notAtomic := by intro _ _ _ _ _ h; cases h <;> simp_all [Ast.Expr.ty]
    notAtomicVol := by intro _ _ _ _ _ h; cases h <;> simp_all [Ast.Expr.ty]
    notAtomicRedex := by cases k <;> simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h <;> simp_all [Ast.Expr.ty]
    notAgg := by intro _ _ _ he hagg; cases he; simp [AggNodeIn, Ast.Expr.ty, hD.tL] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn => exact hn (hex _ (hrv hrm) hs.1)
      | picked hrm hrc hpk hs hn =>
        obtain ⟨t, p, c', al', hrt, ha, -, hsz, hres⟩ := hrc
        cases k with
        | loc p' fp =>
          obtain ⟨fp', he, -⟩ := hk rfl; cases he
          simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
          obtain ⟨rfl, rfl⟩ := hrt
          have hacc := hD.acc
          simp only [Ast.Expr.ty] at ha
          rw [hacc] at ha
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ha)
          obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
          have hc₀ := hrv hrm
          obtain ⟨blk, ints, hblk, hok, -, -⟩ := cellValAt_some hc₀
          cases hpk with
          | mk hb₀ _ _ hex =>
            obtain ⟨i, hi, hu⟩ := hex
            rw [hblk] at hb₀; cases hb₀
            obtain ⟨x', hx'⟩ := cellValAt_byte hc₀ hblk (i := i) (by simp only [Chunk.size] at hsz; omega)
            rw [hx'] at hu; cases hu
        | _ => simp [readTarget] at hrt
      | volObj hacc htv hen hva hres hb hvt hs =>
        cases k with
        | loc p' fp =>
          obtain ⟨fp', he, -⟩ := hk rfl; cases he
          simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
          obtain ⟨rfl, rfl, rfl⟩ := hacc
          obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
          exact not_volTouch (by simpa using namedObj_volFree hS.vol) (cellValAt_nonvol hc hb) hvt
        | _ => simp [accessed] at hacc
      | volCplxLoad hv => simp [Ast.Expr.ty, hD.vol] at hv
      | nullptrAccess hn => cases k <;> simp [NullptrRedex, Ast.Expr.ty, hD.tL] at hn
      | bitField _ hb _ =>
        cases hb
        exact hkb _ _ _ _ _ rfl
      | volBitField =>
        have hba := ‹bfAccessed _ = some _›
        cases k <;> simp [bfAccessed] at hba
        rename_i nd _ ks
        cases nd <;> first | exact hkb _ _ _ _ _ rfl | simp_all
      | volAgg =>
        have hacc := ‹accessed _ = some _›
        have htc : _ = CType.composite _ := ‹_ = CType.composite _›
        cases k <;> simp [accessed] at hacc
        obtain ⟨-, rfl, -⟩ := hacc
        simp [Ast.Expr.ty, hD.tL] at htc
      | volVa =>
        have hva := ‹_ ∈ vaAccessed _›
        cases k <;> simp [vaAccessed] at hva
      | _ => simp_all
    slice := fun hs => hex _ hc hs.1 }

/-- **The read's steps**, its operand not pending: the load of `c`. -/
theorem red_loadQ (hD : D.OK L a m S n sg al c kC kA) {M M' : Mem} (hc : cellValAt M S.bo S.off n sg al = some c)
    {k r' : RExpr} (hk : ∀ st e, k ≠ .pend st e) (hq : k.done.isSome → ∃ fp, k = .loc S.q fp ∧ WAt S.bx fp)
    (hkb : ∀ x c i t ks, k ≠ .op (.bitField x c i) t ks) (hred : Red ⟨L, a⟩ (.op (D.nL S) D.tC [k]) M r' M') :
    M' = M ∧ ∃ fp, k = .loc S.q fp ∧ r' = .val (.int c) (fp ++ [LdC.touch M S n sg]) ∧ WAt S.bx fp := by
  have hvl := hD.vol
  have htl := hD.tL
  cases hred
  case load hacc _ hld =>
    obtain ⟨_, he, hf⟩ := hq rfl; cases he
    rw [show S.Lx.ty = S.tL from rfl, hD.acc] at hacc; cases hacc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_cellAt_inv hc hld
    exact ⟨rfl, _, rfl, rfl, hf⟩
  case pendLift i _ _ _ hk' =>
    match i, hk' with
    | 0, hk' => simp at hk'; exact (hk _ _ hk').elim
  case bfLoad => exact (hkb _ _ _ _ _ rfl).elim
  all_goals simp_all [storeLhs, Ast.Expr.ty, RExpr.done]

/-! ### The conversion's node -/

theorem red_convA_op {X : Ctx} {M M' : Mem} {e : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {ty : QualType}
    {k x : RExpr} {k₁ k₂ : IntKind} (hk : ∀ st r, k ≠ .pend st r) (he : e.ty.ty = .int k₁) (ht : ty.ty = .int k₂)
    (h : Red X (.op (.conv .assign e cst fe rp) ty [k]) M x M') :
    ∃ v fp, k = .val (.int v) fp ∧ x = .val (.int (convInt X.L.target k₂ v)) fp ∧ M' = M := by
  cases h with
  | conv hc =>
    cases hc with
    | int _ h₁ h₂ => rw [ht] at h₂; cases h₂; exact ⟨_, _, rfl, rfl, rfl⟩
    | _ => simp_all
  | pendLift _ hi =>
    rcases List.getElem?_eq_some_iff.mp hi with ⟨hlt, hget⟩
    simp at hlt; subst hlt
    exact (hk _ _ (by simpa using hget)).elim
  | _ => simp_all [storeLhs, Ast.Expr.ty]

theorem inert_convA_op {M : Mem} {e : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {ty : QualType} {k : RExpr}
    {k₁ k₂ : IntKind} (hv : ∀ v fp, k = .val v fp → ∃ x, v = .int x)
    (hl : ∀ p fp, k ≠ .loc p fp) (he : e.ty.ty = .int k₁) (ht : ty.ty = .int k₂) :
    Inert L a M (.op (.conv .assign e cst fe rp) ty [k]) where
  notBuiltin := rfl
  notCall := by intros; simp
  notVol := by intro _ _ _ _ h; cases h
  notVolRedex := by simp [VolRedex]
  notAtomic := by intro _ _ _ _ _ h; cases h
  notAtomicVol := by intro _ _ _ _ _ h; cases h
  notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
  notAtomicUBSome := by intro _ _ h; cases h
  notAgg := by intro _ _ _ h; cases h; simp [AggNodeIn]
  notStmtExpr := by intros; simp
  notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
  notVolRMWRedex := by simp [VolRMWRedex]
  notUB := by
    have hred : ∀ m₁, RedInSlice L.target (L.enums a.unit) (.op (.conv .assign e cst fe rp) ty [k]) →
        ∃ r' m', Red ⟨L, a⟩ (.op (.conv .assign e cst fe rp) ty [k]) m₁ r' m' := by
      intro m₁ hs
      simp only [RedInSlice, List.mem_singleton, forall_eq] at hs
      obtain ⟨hd, -⟩ := hs
      cases k with
      | val v fp => obtain ⟨x, rfl⟩ := hv v fp rfl; exact ⟨_, _, .conv (.int (.inr (.inr (.inr (.inl rfl)))) (by rw [he]; rfl) (by rw [ht]; rfl))⟩
      | loc p fp => exact (hl p fp rfl).elim
      | _ => simp [RExpr.done] at hd
    intro h
    cases h with
    | placed _ hs hn => exact hn (hred _ hs)
    | picked _ _ _ hs hn => exact hn (hred _ hs)
    | bitField _ hbf => cases hbf
    | _ => simp_all [NullptrRedex, accessed, bfAccessed, vaAccessed]
  slice hs := by
    simp only [RedInSlice, List.mem_singleton, forall_eq] at hs
    obtain ⟨hd, -⟩ := hs
    cases k with
    | val v fp => obtain ⟨x, rfl⟩ := hv v fp rfl; exact ⟨_, _, .conv (.int (.inr (.inr (.inr (.inl rfl)))) (by rw [he]; rfl) (by rw [ht]; rfl))⟩
    | loc p fp => exact (hl p fp rfl).elim
    | _ => simp [RExpr.done] at hd
end

/-! ### The forms -/

section
variable (L : Linked) (a : Act) (m : Mem) (S : IAS) (D : LdC) (c : Int) (kA : IntKind)

/-- `*(O + I)` read, under `I`'s pending store: the read's node over
`*(O + I)` with `I`'s value known, or the byte read. -/
inductive LF0 : RExpr → Prop
  | node {k} : LV L a m S k → LF0 (.op (D.nL S) D.tC [k])
  | val {fp} : WAt S.bx fp → LF0 (.val (.int c) fp)

/-- The forms of `*(O + I)` read. -/
inductive LF : RExpr → Mem → Prop
  | src : LF (.src (D.Lc S)) m
  | node {k M} : DF L a m S k M → LF (.op (D.nL S) D.tC [k]) M
  | vd {fp} : WAt S.bx fp → LF (.val (.int c) fp) (S.mS L.target m)
  | vp {k} : LF0 L a m S D c k → LF (.pend (S.iP L.target) k) m

/-- The read converted, under `I`'s pending store. -/
inductive AF0 : RExpr → Prop
  | node {k} : LF0 L a m S D c k → AF0 (.op (D.nA S) D.tA [k])
  | val {fp} : WAt S.bx fp → AF0 (.val (.int (convInt L.target kA c)) fp)

/-- The forms of the argument, the read converted. -/
inductive XF : RExpr → Mem → Prop
  | src : XF (.src (D.Ac S)) m
  | node {k M} : LF L a m S D c k M → XF (.op (D.nA S) D.tA [k]) M
  | vd {fp} : WAt S.bx fp → XF (.val (.int (convInt L.target kA c)) fp) (S.mS L.target m)
  | vp {k} : AF0 L a m S D c kA k → XF (.pend (S.iP L.target) k) m
end

/-- The work left in the read. -/
def lW (O lv : Ast.Expr) : RExpr → Nat
  | .src _ => 2 * (2 * (ew O + 2 * (ew lv + 3) + 3) + 2) + 2
  | .op _ _ [k] => 2 * dW O lv k + 1
  | .pend _ k => lW O lv k + 1
  | _ => 0

/-- The work left in the argument. -/
def xW (O lv : Ast.Expr) : RExpr → Nat
  | .src _ => 2 * (2 * (2 * (ew O + 2 * (ew lv + 3) + 3) + 2) + 2) + 2
  | .op _ _ [k] => 2 * lW O lv k + 1
  | .pend _ k => xW O lv k + 1
  | _ => 0

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS} {D : LdC} {n : Nat} {sg : Bool} {al : Nat} {c : Int}
  {kC kA : IntKind}

theorem LF0.nc {k : RExpr} (h : LF0 L a m S D c k) : ¬ ExprConflict k := by
  cases h with
  | node hv => exact not_exprConflict_one hv.nc
  | val => exact not_exprConflict_val

theorem LF0.not_pend {k : RExpr} (h : LF0 L a m S D c k) {st : PendStore} {e : RExpr} : k ≠ .pend st e := by
  cases h <;> simp

theorem LF0.lift {k : RExpr} (h : LF0 L a m S D c k) : LF L a m S D c k (S.mS L.target m) := by
  cases h with
  | node hv => exact .node (.vd hv)
  | val hf => exact .vd hf

theorem LF.nc {k : RExpr} {M : Mem} (h : LF L a m S D c k M) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hd => exact not_exprConflict_one hd.nc
  | vd => exact not_exprConflict_val
  | vp hk => exact not_exprConflict_pend' hk.nc

theorem LF.done {k : RExpr} {M : Mem} (h : LF L a m S D c k M) {v : Val} {fp : Footprint} (he : k = .val v fp) :
    v = .int c ∧ M = S.mS L.target m := by
  cases h <;> cases he; exact ⟨rfl, rfl⟩

theorem AF0.nc {k : RExpr} (h : AF0 L a m S D c kA k) : ¬ ExprConflict k := by
  cases h with
  | node hk => exact not_exprConflict_one hk.nc
  | val => exact not_exprConflict_val

theorem XF.nc {k : RExpr} {M : Mem} (h : XF L a m S D c kA k M) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hl => exact not_exprConflict_one hl.nc
  | vd => exact not_exprConflict_val
  | vp hk => exact not_exprConflict_pend' hk.nc

variable (hS : S.PtrOK L a m) (hD : D.OK L a m S n sg al c kC kA)
include hS hD

theorem LF0.inert {M : Mem} (hM : S.InM L.target m M) {k r₀ x k' : RExpr} (h : LF0 L a m S D c k)
    (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | node hv =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_loadQ hS hD (hD.cell M hM) hv.done_q hv.not_bitField
    · exact hv.inert hS hM hp'
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem LF0.inertRet {M : Mem} (hM : S.InM L.target m M) {k r₀ x k' : RExpr} (h : LF0 L a m S D c k)
    (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | node hv =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact inert_loadQ hS hD (hD.cell M hM) hv.done_q hv.not_bitField
    · exact hv.inertRet hS hM hp'
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

theorem LF.inert {k r₀ x k' : RExpr} {M : Mem} (h : LF L a m S D c k M) (hp : Plug k r₀ x k') :
    Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hd =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_loadQ hS hD (hD.cell _ hd.inM) (fun h => (hd.done_q h).imp fun _ h => ⟨h.1, h.2.1⟩)
        hd.not_bitField
    · exact hd.inert hS hp'
  | vd => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val
  | vp hk =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => exact hk.inert hS hD (.inl rfl) hp'

theorem LF.inertRet {k r₀ x k' : RExpr} {M : Mem} (h : LF L a m S D c k M) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hd =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact inert_loadQ hS hD (hD.cell _ hd.inM) (fun h => (hd.done_q h).imp fun _ h => ⟨h.1, h.2.1⟩)
        hd.not_bitField
    · exact hd.inertRet hS hp'
  | vd => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val
  | vp hk =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => exact hk.inertRet hS hD (.inl rfl) hp'

theorem AF0.inert {M : Mem} (hM : S.InM L.target m M) {k r₀ x k' : RExpr} (h : AF0 L a m S D c kA k)
    (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | node hk =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · refine inert_convA_op (fun v fp he => ?_) (fun p fp he => ?_) hD.tC hD.tA
      · subst he; cases hk; exact ⟨_, rfl⟩
      · subst he; cases hk
    · exact hk.inert hS hD hM hp'
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem AF0.inertRet {M : Mem} (hM : S.InM L.target m M) {k r₀ x k' : RExpr} (h : AF0 L a m S D c kA k)
    (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | node hk =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · refine inert_convA_op (fun v fp he => ?_) (fun p fp he => ?_) hD.tC hD.tA
      · subst he; cases hk; exact ⟨_, rfl⟩
      · subst he; cases hk
    · exact hk.inertRet hS hD hM hp'
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

theorem XF.inert {k r₀ x k' : RExpr} {M : Mem} (h : XF L a m S D c kA k M) (hp : Plug k r₀ x k') :
    Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hl =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · refine inert_convA_op (fun v fp he => ?_) (fun p fp he => ?_) hD.tC hD.tA
      · obtain ⟨rfl, -⟩ := hl.done he; exact ⟨_, rfl⟩
      · subst he; cases hl
    · exact hl.inert hS hD hp'
  | vd => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val
  | vp hk =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => exact hk.inert hS hD (.inl rfl) hp'

theorem XF.inertRet {k r₀ x k' : RExpr} {M : Mem} (h : XF L a m S D c kA k M) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hl =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · refine inert_convA_op (fun v fp he => ?_) (fun p fp he => ?_) hD.tC hD.tA
      · obtain ⟨rfl, -⟩ := hl.done he; exact ⟨_, rfl⟩
      · subst he; cases hl
    · exact hl.inertRet hS hD hp'
  | vd => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val
  | vp hk =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => exact hk.inertRet hS hD (.inl rfl) hp'

/-! ### The steps -/

theorem LF0.step {k r₀ x k' : RExpr} {M' : Mem} (h : LF0 L a m S D c k) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ m x M') : M' = m ∧ LF0 L a m S D c k' ∧ lW S.O S.lv k' < lW S.O S.lv k := by
  cases h with
  | node hv =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩
    · obtain ⟨rfl, fp, rfl, rfl, hf⟩ := red_loadQ hD (hD.cell m (.inl rfl)) (fun _ _ => hv.not_pend) hv.done_q
        hv.not_bitField hred
      exact ⟨rfl, .val (wat_touch hf), by simp [lW]⟩
    · obtain ⟨rfl, hv', hw⟩ := hv.step hS (.inl rfl) hp' hred
      exact ⟨rfl, .node hv', by simp [lW]; omega⟩
  | val => obtain ⟨rfl, -⟩ := plug_val hp; cases hred

theorem LF.step {k r₀ x k' : RExpr} {M M' : Mem} (h : LF L a m S D c k M) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x M') : LF L a m S D c k' M' ∧ lW S.O S.lv k' < lW S.O S.lv k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node .src, by simp [lW, dW]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kd _ hd =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩
    · by_cases hpe : ∃ st e, kd = .pend st e
      · obtain ⟨st, e, rfl⟩ := hpe
        cases hd with
        | vp hv =>
          cases hred
          case pendLift i _ _ _ hk' =>
            match i, hk' with
            | 0, hk' =>
              simp at hk'; obtain ⟨rfl, rfl⟩ := hk'
              exact ⟨by simpa using LF.vp (.node hv), by simp [lW, dW]; omega⟩
          all_goals simp_all [storeLhs, compoundLhs, vmStride]
        | vd hv => exact (hv.not_pend rfl).elim
      · obtain ⟨rfl, fp, rfl, rfl, hf⟩ := red_loadQ hD (hD.cell _ hd.inM) (fun st e he => hpe ⟨st, e, he⟩)
          (fun h => (hd.done_q h).imp fun _ h => ⟨h.1, h.2.1⟩) hd.not_bitField hred
        obtain ⟨-, -, -, rfl⟩ := hd.done_q rfl
        exact ⟨.vd (wat_touch hf), by simp [lW]⟩
    · obtain ⟨hd', hw⟩ := hd.step hS hp' hred
      exact ⟨.node hd', by simp [lW]; omega⟩
  | vd => obtain ⟨rfl, -⟩ := plug_val hp; cases hred
  | vp hk =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.inc.red_pend hred
      exact ⟨hk.lift, by cases hk <;> simp [lW]⟩
    | pend hp' =>
      obtain ⟨rfl, hk', hw⟩ := hk.step hS hD hp' hred
      exact ⟨.vp hk', by simp [lW]; omega⟩

theorem AF0.step {k r₀ x k' : RExpr} {M' : Mem} (h : AF0 L a m S D c kA k) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ m x M') : M' = m ∧ AF0 L a m S D c kA k' ∧ xW S.O S.lv k' < xW S.O S.lv k := by
  cases h with
  | node hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩
    · obtain ⟨v, fp, rfl, rfl, rfl⟩ := red_convA_op (e := D.Lc S) (fun _ _ => hk.not_pend) hD.tC hD.tA hred
      cases hk with
      | val hf => exact ⟨rfl, .val hf, by simp [xW]⟩
    · obtain ⟨rfl, hk', hw⟩ := hk.step hS hD hp' hred
      exact ⟨rfl, .node hk', by simp [xW]; omega⟩
  | val => obtain ⟨rfl, -⟩ := plug_val hp; cases hred

theorem XF.step {k r₀ x k' : RExpr} {M M' : Mem} (h : XF L a m S D c kA k M) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x M') : XF L a m S D c kA k' M' ∧ xW S.O S.lv k' < xW S.O S.lv k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node .src, by simp [xW, lW]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kl _ hl =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩
    · by_cases hpe : ∃ st e, kl = .pend st e
      · obtain ⟨st, e, rfl⟩ := hpe
        cases hl with
        | vp hk =>
          cases hred
          case pendLift i _ _ _ hk' =>
            match i, hk' with
            | 0, hk' =>
              simp at hk'; obtain ⟨rfl, rfl⟩ := hk'
              exact ⟨by simpa using XF.vp (.node hk), by simp [xW, lW]; omega⟩
          all_goals simp_all [storeLhs, compoundLhs, vmStride]
      · obtain ⟨v, fp, rfl, rfl, rfl⟩ := red_convA_op (e := D.Lc S) (fun st e he => hpe ⟨st, e, he⟩) hD.tC hD.tA hred
        cases hl with
        | vd hf => exact ⟨.vd hf, by simp [xW]⟩
    · obtain ⟨hl', hw⟩ := hl.step hS hD hp' hred
      exact ⟨.node hl', by simp [xW]; omega⟩
  | vd => obtain ⟨rfl, -⟩ := plug_val hp; cases hred
  | vp hk =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.inc.red_pend hred
      cases hk with
      | node hk => exact ⟨.node hk.lift, by simp [xW]⟩
      | val hf => exact ⟨.vd hf, by simp [xW]⟩
    | pend hp' =>
      obtain ⟨rfl, hk', hw⟩ := hk.step hS hD hp' hred
      exact ⟨.vp hk', by simp [xW]; omega⟩
/-! ### Progress -/

theorem LF0.exists {k : RExpr} (h : LF0 L a m S D c k) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ m x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | @node k₁ hv =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hv.exists hS (.inl rfl) hd₁
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨fp, rfl, hf⟩ := hv.done_q (by simp [hd₁])
      exact ⟨_, _, _, _, .here,
        .load hD.vol hD.acc (loadV_cellAt (hD.cell m (.inl rfl))) (not_writeClash_wat hf hS.ne), rfl⟩
  | val => simp [RExpr.done] at hd

theorem LF.exists {k : RExpr} {M : Mem} (h : LF L a m S D c k M) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal hS.inc.cell
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node k₁ M₁ hd' =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hd'.exists hS hd₁
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨fp, rfl, hf, -⟩ := hd'.done_q (by simp [hd₁])
      exact ⟨_, _, _, _, .here,
        .load hD.vol hD.acc (loadV_cellAt (hD.cell _ hd'.inM)) (not_writeClash_wat hf hS.ne), rfl⟩
  | vd => simp [RExpr.done] at hd
  | vp => exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩

theorem AF0.exists {k : RExpr} (h : AF0 L a m S D c kA k) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ m x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | @node k₁ hk =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hk.exists hS hD hd₁
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      cases hk with
      | node => simp [RExpr.done] at hd₁
      | val => exact ⟨_, _, _, _, .here, .conv (.int (.inr (.inr (.inr (.inl rfl)))) (by show intKindIn _ D.tC.ty = _; rw [hD.tC]; rfl) (by show intKindIn _ D.tA.ty = _; rw [hD.tA]; rfl)), rfl⟩
  | val => simp [RExpr.done] at hd

theorem XF.exists {k : RExpr} {M : Mem} (h : XF L a m S D c kA k M) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal hS.inc.cell
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node k₁ M₁ hl =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hl.exists hS hD hd₁
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      cases hl with
      | vd => exact ⟨_, _, _, _, .here, .conv (.int (.inr (.inr (.inr (.inl rfl)))) (by show intKindIn _ D.tC.ty = _; rw [hD.tC]; rfl) (by show intKindIn _ D.tA.ty = _; rw [hD.tA]; rfl)), rfl⟩
      | _ => simp [RExpr.done] at hd₁
  | vd => simp [RExpr.done] at hd
  | vp => exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩
end

/-! ### The call -/

section
variable (L : Linked) (a : Act) (m : Mem) (S : IAS) (D : LdC) (c : Int) (kA : IntKind) (g : GC)

/-- **The forms of `g(A)`** before the call: its source, or the call node
over the designator and the argument in its forms. -/
inductive KF : RExpr → Mem → Prop
  | src : KF (.src (call1E g.r g.t g.lv g.pT g.lf (D.Ac S) g.fty g.gen g.ty g.cat g.l)) m
  | op {kf ka M} : FnF ⟨L, a⟩ m (.mk (.var g.r) g.t .lvalue g.lv) false false g.pT .rvalue g.lf g.bf kf →
      XF L a m S D c kA ka M →
      KF (.op (.call (decayE g.r g.t g.lv g.pT g.lf) #[D.Ac S] g.fty g.gen) g.ty [kf, ka]) M
end

/-- The work left in the call. -/
def kW (O lv : Ast.Expr) : RExpr → Nat
  | .src _ => xW O lv (.src O) + 5
  | .op _ _ [kf, ka] => μ kf + xW O lv ka + 1
  | _ => 0

theorem FnF.touched_nil {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {lv : SrcPos} {cst fe : Bool}
    {pT : QualType} {cat : ValueCat} {l : SrcPos} {b : BlockId} {k : RExpr}
    (h : FnF X m (.mk (.var r) t .lvalue lv) cst fe pT cat l b k) : k.touched = [] := by
  cases h with
  | src => simp [RExpr.touched]
  | op hk => rcases hk.var_cases with rfl | ⟨b, -, rfl⟩ <;> simp [RExpr.touched, touchedList]
  | val => simp [RExpr.touched]

/-- Two operands whose first reads and writes nothing do not conflict. -/
theorem not_kidsConflict_nil₁ {n : ExprNode} {k₁ k₂ : RExpr} (h : k₁.touched = []) :
    ¬ KidsConflict (unseqKids n [k₁, k₂]) := by
  intro hc
  obtain ⟨i, j, ki, kj, hij, hi, hj, x, hx, y, hy, -⟩ := hc.of_unseq
  match i, j, hi, hj with
  | 0, 0, _, _ => exact hij rfl
  | 0, 1, hi, _ => simp at hi; subst hi; rw [h] at hx; cases hx
  | 1, 0, _, hj => simp at hj; subst hj; rw [h] at hy; cases hy
  | 1, 1, _, _ => exact hij rfl

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS} {D : LdC} {n : Nat} {sg : Bool} {al : Nat} {c : Int}
  {kC kA : IntKind} {g : GC}

theorem KF.nc {k : RExpr} {M : Mem} (h : KF L a m S D c kA g k M) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | op hf hx =>
    exact not_exprConflict_two (not_exprConflict_of_reads hf.reads) hx.nc (not_kidsConflict_nil₁ hf.touched_nil)

theorem KF.done {k : RExpr} {M : Mem} (h : KF L a m S D c kA g k M) : k.done = none := by
  cases h <;> rfl

variable (hS : S.OK L a m) (hD : D.OK L a m S n sg al c kC kA)
include hS hD

theorem KF.inert {k r₀ x k' : RExpr} {M : Mem} (h : KF L a m S D c kA g k M) (hp : Plug k r₀ x k') :
    Inert L a M r₀ ∨ CallAt r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact .inl (inert_src (by intros; simp))
  | op hf hx =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp₁, -⟩ | ⟨_, hp₁, -⟩
    · exact .inr ⟨_, _, _, _, _, _, rfl⟩
    · exact ((hf.mem (M := M)).redexes.plug _ _ _ hp₁).imp id (·.toAt)
    · exact .inl (hx.inert hS hD hp₁)

theorem KF.inertRet {k r₀ x k' : RExpr} {M : Mem} (h : KF L a m S D c kA g k M) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ ∨ CallAt r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact .inl (inert_src (by intros; simp))
  | op hf hx =>
    rcases plugRet_pair_eq hp with ⟨rfl, -⟩ | ⟨_, hp₁, -⟩ | ⟨_, hp₁, -⟩
    · exact .inr ⟨_, _, _, _, _, _, rfl⟩
    · exact ((hf.mem (M := M)).redexes.plugRet _ _ _ hp₁).imp id (·.toAt)
    · exact .inl (hx.inertRet hS hD hp₁)

/-- A call node with its operands done is the call, ready. -/
theorem KF.call_pos {k x k' : RExpr} {M : Mem} {fn args fty' gen' ty' kids} (h : KF L a m S D c kA g k M)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    ∃ fpa, WAt S.bx fpa ∧ M = S.mS L.target m ∧
      k = ready1 g.r g.t g.lv g.pT g.lf (D.Ac S) g.fty g.gen g.ty g.bf (convInt L.target kA c) fpa := by
  cases h with
  | src => cases (plug_src hp).1
  | @op kf ka _ hf hx =>
    rcases plug_pair hp with ⟨he, -⟩ | ⟨_, hp₁, -⟩ | ⟨_, hp₁, -⟩
    · cases he
      obtain ⟨ff, hff⟩ := Option.isSome_iff_exists.mp (hd kf (by simp))
      obtain ⟨rfl, rfl⟩ := hf.done hff
      have hda := hd ka (by simp)
      cases hx with
      | vd hfa => exact ⟨_, hfa, rfl, rfl⟩
      | _ => simp [RExpr.done] at hda
    · exact (hf.not_plug_call hp₁).elim
    · exact ((hx.inert hS hD hp₁).notCall _ _ _ _ _ _ rfl).elim

theorem KF.step {k r₀ x k' : RExpr} {M M' : Mem} (h : KF L a m S D c kA g k M)
    (hb : refBlock ⟨L, a⟩ g.r = some g.bf) (hp : Plug k r₀ x k') (hi : Inert L a M r₀)
    (hred : Red ⟨L, a⟩ r₀ M x M') : KF L a m S D c kA g k' M' ∧ kW S.O S.lv k' < kW S.O S.lv k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_call_src hred
    exact ⟨.op .src .src, by simp [kW, xW, μ, esz]; omega⟩
  | op hf hx =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨_, hp₁, rfl⟩ | ⟨_, hp₁, rfl⟩
    · exact absurd rfl (hi.notCall _ _ _ _ _ _)
    · obtain ⟨rfl, hf', hlt⟩ := (hf.mem (M := M)).step hb hp₁ hred
      exact ⟨.op hf'.mem hx, by simp only [kW]; omega⟩
    · obtain ⟨hx', hlt⟩ := hx.step hS hD hp₁ hred
      exact ⟨.op hf hx', by simp only [kW]; omega⟩

theorem KF.progress {k : RExpr} {M : Mem} (h : KF L a m S D c kA g k M) :
    (∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false) ∨
      ∃ fpa, WAt S.bx fpa ∧ M = S.mS L.target m ∧
        k = ready1 g.r g.t g.lv g.pT g.lf (D.Ac S) g.fty g.gen g.ty g.bf (convInt L.target kA c) fpa := by
  cases h with
  | src => exact .inl ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @op kf ka _ hf hx =>
    cases hdf : kf.done with
    | none =>
      obtain ⟨r₀, x, k', hp, hbi, hr⟩ := (hf.mem (M := M)).progress hdf
      exact .inl ⟨r₀, x, _, _, .kid (i := 0) rfl hp, hr, hbi⟩
    | some ff =>
      obtain ⟨rfl, rfl⟩ := hf.done hdf
      cases hda : ka.done with
      | none =>
        obtain ⟨r₀, x, k', M', hp, hr, hbi⟩ := hx.exists hS hD hda
        exact .inl ⟨r₀, x, _, _, .kid (i := 1) rfl hp, hr, hbi⟩
      | some _ =>
        cases hx with
        | vd hfa => exact .inr ⟨_, hfa, rfl, rfl⟩
        | _ => simp [RExpr.done] at hda

/-- **Up to the call `g(*(O + I))`**: from the call's state in any form,
every execution reaches the call ready to be made, its argument the
converted value `c` read, `I`'s store made. -/
theorem exec_call1Inc {E : EnvSpec} [E.PreTrue] {log : List Event} {ec : ExprCont} {kk : Cont} {stk : List Frame}
    (hc : NotAsm ec) (hb : refBlock ⟨L, a⟩ g.r = some g.bf) :
    ∀ k M, KF L a m S D c kA g k M →
      Exec L E log (fun s => ∃ fpa, WAt S.bx fpa ∧
          s = .expr (ready1 g.r g.t g.lv g.pT g.lf (D.Ac S) g.fty g.gen g.ty g.bf (convInt L.target kA c) fpa)
            ec kk a stk (S.mS L.target m))
        (.expr k ec kk a stk M) := by
  intro k
  induction hμ : kW S.O S.lv k using Nat.strongRecOn generalizing k with
  | _ n' ih =>
    intro M hk
    by_cases hrd : ∃ fpa, WAt S.bx fpa ∧ M = S.mS L.target m ∧
        k = ready1 g.r g.t g.lv g.pT g.lf (D.Ac S) g.fty g.gen g.ty g.bf (convInt L.target kA c) fpa
    · obtain ⟨fpa, hfa, rfl, rfl⟩ := hrd
      exact .done ⟨fpa, hfa, rfl⟩
    have hcs : ∀ fn args fty' gen' ty' kids x e', Plug k (.op (.call fn args fty' gen') ty' kids) x e' →
        (∀ kd ∈ kids, kd.done.isSome) → k.rmwOpen = false → ∃ l s, CallStep L E log k ec kk a stk M l s :=
      fun _ _ _ _ _ _ _ _ hp hd _ => absurd (hk.call_pos hS hD hp hd) hrd
    have hcls := fun {l s} (hs : Step L E log (.expr k ec kk a stk M) l s) =>
      step_callsA (fun _ _ _ h => hk.inert hS hD h) (fun _ _ _ h => hk.inertRet hS hD h) hk.nc hk.done hc hcs hs
    have hno : ∀ {l s}, ¬ CallStep L E log k ec kk a stk M l s := fun hcs' => by
      obtain ⟨fn, args, fty', gen', ty', kids, x, e', hp, hd, -⟩ := callStep_plug hcs'
      exact hrd (hk.call_pos hS hD hp hd)
    rcases hk.progress hS hD with ⟨r₀, x, k', M', hp₀, hr₀, hbi⟩ | h
    · refine .step ⟨_, .exprStep hk.nc (by unfold PlugRed; simp only [hbi]; exact hp₀) hr₀⟩ (fun l s hs => ?_)
        fun s hs => ?_
      · rcases hcls hs with ⟨hl, -⟩ | hcs'
        · exact hl
        · exact (hno hcs').elim
      · rcases hcls hs with ⟨-, r₁, x₁, k₁, m₁, hp₁, hi₁, hr₁, rfl⟩ | hcs'
        · obtain ⟨hk', hlt⟩ := hk.step hS hD hb hp₁ hi₁ hr₁
          exact ih _ (hμ ▸ hlt) k₁ rfl m₁ hk'
        · exact (hno hcs').elim
    · exact absurd h hrd
end

end VerifiedCC.Logic
