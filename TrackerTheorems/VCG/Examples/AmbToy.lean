/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbCall
import TrackerTheorems.VCG.AmbRun
import TrackerTheorems.VCG.AmbPost
import TrackerTheorems.VCG.Spec
import TrackerTheorems.Logic.Open
import VerifiedCCLogic.AssignLv

/-!
# An ambiguous argument, end to end (untrusted)

The leaf `int f(int *p) { *p = 1; return 0; }`, its AST written by hand
(in the frontend's forms, source locations left default), in a
one-function unit `toyP`:

* `toyP`'s `f` is of the fragment (`toy_leafOK`, by `decide`);
* at the literal argument `.blk b 0 .whole`, the body's store is a
  derivation (`view_reach`, by the statement rules of `VerifiedCCLogic`)
  to the statement after it, where `*p`'s cell holds `1`;
* at a real argument that is an ambiguous pointer `.amb b₁ b₂ j .whole`
  (what `malloc` may give, two adjacent blocks), the real entry state
  simulates the view's (`toy_simR`, `entry_simR_of_call`), and the
  view's derivation is the real state's (`toy_real`, `reach_of_view`),
  with the cell holding `1` in the real memory too (`MRel.cellValAt_of_view`);
* for an explicit memory with one committed class, adjacent candidates
  and the pointer in the parameter's slot, the cells premise of
  `entry_simR_of_call` holds, `UpperOK` included (`fix_hcells`).

The view's entry memory is the literal one (`viewMem`, `litPtr`): the
committed class's pointer in `p`'s cell reads there as `.blk b₂ 0 .whole`
(`lit_cell`).
-/

namespace VerifiedCC.Logic.VCG.Examples.AmbToy

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Proof.Progress LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### The leaf -/

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `int *`. -/
abbrev tP : QualType := .mk (.pointer tI) {} none
/-- A source location. -/
def l0 : SrcPos := default

/-- `p`, read. -/
def pRd : Ast.Expr := .mk (.conv .lvalue (.mk (.var (.local "p")) tP .lvalue l0) false false []) tP .rvalue l0
/-- `*p`. -/
def lhs : Ast.Expr := .mk (.deref pRd false) tI .lvalue l0
/-- `1`. -/
def one : Ast.Expr := .mk (.intConst 1) tI .rvalue l0
/-- `0`. -/
def zero : Ast.Expr := .mk (.intConst 0) tI .rvalue l0
/-- `*p = 1;`. -/
def sStore : Stmt := .expr (.mk (.assign lhs one) tI .rvalue l0)
/-- `return 0;`. -/
def sRet : Stmt := .ret (some zero)

/-- `f`'s body. -/
def toyB : FunctionBody :=
  { params := #[{ var := { name := "p", type := tP, align := 8, loc := l0 }, incoming := tP }]
    locals := #[]
    body := .block #[] #[sStore, sRet] }

/-- `f`'s declaration. -/
def toyD : FunctionDecl :=
  { (default : FunctionDecl) with
    name := "f"
    symbol := "f"
    type := FunType.mk tI [tP] false true
    linkage := Linkage.external
    definition := FunctionDef.external
    body := some toyB }

/-- The unit. -/
def toyP : Program := { (default : Program) with target := "x86_64-linux", functions := #[toyD] }

theorem toy_defBody : defBody? toyP "f" = some toyB := rfl

/-- **`f` is of the fragment.** -/
theorem toy_leafOK : LeafOK toyP "f" = true := by decide

/-- **The unit is typed** at every flag combination `UnitsAt` asks
(`Typed.checkAt`), so `UnitsAt` of a link of `toyP` can hold. -/
theorem toy_typed (fl va vo am mem : Bool) : VerifiedCC.Frontend.Typed.checkAt fl toyP va vo am false mem = true := by
  cases fl <;> cases va <;> cases vo <;> cases am <;> cases mem <;> decide +kernel

/-- **`UnitsAt` of a link of the one unit `toyP`**, at every flag
combination: the unit premise of `fix_real` is satisfiable. -/
theorem toy_unitsAt {F : Flags} {L : Linked} (hT : L.target = Target.x86_64_linux) (hL : L.units = [toyP]) :
    UnitsAt F L where
  target := hT
  typed P hP := by
    rw [hL, List.mem_singleton] at hP; subst hP
    obtain ⟨fl, vo, va, am, mem⟩ := F
    have hb : (toyP.functions.toList.all fun d => d.body.all fun b => bodyVaOk toyP b) = true := by decide +kernel
    simp only [hb, toy_typed, Bool.or_true, Bool.and_self]
  scope P hP := by
    rw [hL, List.mem_singleton] at hP; subst hP; decide +kernel
  incoming P hP d hd b hb p hp := by
    rw [hL, List.mem_singleton] at hP; subst hP
    simp only [toyP, List.mem_singleton] at hd; subst hd
    simp only [toyD, Option.some.injEq] at hb; subst hb
    simp only [toyB, List.mem_singleton] at hp; subst hp
    exact ⟨by decide +kernel, fun _ => by decide +kernel⟩
  memRes P hP d hd b _ hr := by
    rw [hL, List.mem_singleton] at hP; subst hP
    simp only [toyP, List.mem_singleton] at hd; subst hd
    rw [hT] at hr; exact absurd hr (by decide +kernel)
  incomingTy P hP d hd b hb p hp := by
    rw [hL, List.mem_singleton] at hP; subst hP
    simp only [toyP, List.mem_singleton] at hd; subst hd
    simp only [toyD, Option.some.injEq] at hb; subst hb
    simp only [toyB, List.mem_singleton] at hp; subst hp
    rfl

/-! ### The view: the store at a literal argument -/

/-- `f`'s activation, `p` bound to block `pb` (`bindFrom … ["p"] pb`). -/
abbrev actT (u : Nat) (pb : BlockId) : Act := bindFrom (Act.start u toyD toyB) (paramNames toyB) pb

theorem toy_fit (q : Ptr) : ArgsFit Target.x86_64_linux toyB.params.toList [.ptr q] :=
  .ptr (PtrParam.x86 (t := tI) (an := none) rfl rfl rfl) .nil

theorem acc_tP (es : Array EnumInfo) : accessOf Target.x86_64_linux es tP = some (.ptr, 8) := rfl
theorem acc_tI (es : Array EnumInfo) : accessOf Target.x86_64_linux es tI = some (.int 4 true, 4) := rfl
theorem ref_p (L : Linked) (u pb : Nat) : refBlock ⟨L, actT u pb⟩ (.local "p") = some pb := rfl
theorem ptr_tP : ptrTy tP = true := rfl
theorem decl_p (L : Linked) (u pb : Nat) : declVol ⟨L, actT u pb⟩ (.local "p") = false := rfl

/-- **The store, in the view**: at any memory whose cell of `p` holds
the literal pointer `.blk b 0 .whole` to a writable `int` slot, the
body's first statement is a derivation to the return, with `*p`'s cell
holding `1`. -/
theorem view_exec {L : Linked} {E : EnvSpec} {log : List Event} {u pb b : Nat} {bs : List BlockId}
    {stk : List Frame} {V : Mem} (hT : L.target = Target.x86_64_linux)
    (hp : ptrCellAt V pb 0 8 = some (.blk b 0 .whole)) (hs : SlotAt V b 0 4 4) :
    Exec L E log (fun t => ∃ V', t = .stmt .null (.seq [sRet] (.endBlock [] (.endBlock bs .stop))) (actT u pb) stk V' ∧
        cellValAt V' b 0 4 true 4 = some 1)
      (.stmt toyB.body (.endBlock bs .stop) (actT u pb) stk V) := by
  have ha : AsgL ⟨L, actT u pb⟩ V lhs one b 0 (.int 4 true) 4 (.int 1) ((bytesOfInt 4 1).map AByte.int) := by
    refine ⟨?_, ?_, ?_, hs, rfl, .inl ⟨4, true, 1, rfl, rfl, rfl, ?_⟩⟩
    · simp only [lhs, pRd, locVal, ptrVal, readPtr, hT, acc_tP, ref_p, decl_p, ptr_tP, hp]; rfl
    · simp [volFree, namedObj, ptrObj, lhs, pRd]
    · show accessOf _ _ tI = _
      rw [hT, acc_tI]
    · simp [pureVal, one]
  exact exec_block_nil (exec_nullSeq (exec_assignLStmt ha (.done ⟨_, rfl, cellValAt_setMem_self hs.readAt 1⟩)))

/-- After the store: the return next, `*p`'s cell (block `b`) holding `1`. -/
def AfterStore (b : BlockId) (c : State × List Event) : Prop :=
  ∃ k a stk V, c.1 = .stmt .null (.seq [sRet] k) a stk V ∧ cellValAt V b 0 4 true 4 = some 1

theorem afterStore_live {b : BlockId} {c : State × List Event} (h : AfterStore b c) : LiveSt c.1 := by
  obtain ⟨k, a, stk, V, e, -⟩ := h; rw [e]; trivial

/-- `view_exec` as a derivation of the open semantics. -/
theorem view_reach {L : Linked} {E : EnvSpec} {log : List Event} {u pb b : Nat} {bs : List BlockId}
    {stk : List Frame} {V : Mem} (hT : L.target = Target.x86_64_linux)
    (hp : ptrCellAt V pb 0 8 = some (.blk b 0 .whole)) (hs : SlotAt V b 0 4 4) :
    Reach (openLTS L E) (fun _ => True) (fun _ => False) (AfterStore b)
      (.stmt toyB.body (.endBlock bs .stop) (actT u pb) stk V, log) :=
  Exec.reach (P := fun _ => True) (view_exec hT hp hs) trivial fun _ ⟨_, e, hc⟩ => .done ⟨_, _, _, _, e, hc⟩

/-! ### Back to the real memory -/

/-- A real state the view's `AfterStore` lifts to holds `1` at `*p` too. -/
theorem afterStore_real {F : Flags} {L : Linked} {b : BlockId} {c : State × List Event}
    (h : Lift (SimR F L) (AfterStore b) c) :
    ∃ k a stk M, c.1 = .stmt .null (.seq [sRet] k) a stk M ∧ cellValAt M b 0 4 true 4 = some 1 := by
  obtain ⟨⟨c₁, t⟩, ⟨K, ⟨-, hr⟩, -⟩, k, a, stk, V, e, hv⟩ := h
  obtain ⟨s₁, t'⟩ := c
  simp only at e hr ⊢
  subst e
  cases hr with
  | stmt hm => exact ⟨k, a, _, _, rfl, hm.cellValAt_of_view hv⟩

/-! ### The real entry -/

/-- The real entry memory: `M` with `p`'s cell pushed, holding `q`. -/
abbrev entM (L : Linked) (u : Nat) (M : Mem) (q : Ptr) : Mem := pushArgs (L.declTy u) M toyB.params.toList [.ptr q]

/-- The real entry state of `f` at the argument `q` (`entryState`). -/
abbrev entS (L : Linked) (u : Nat) (M : Mem) (q : Ptr) (stk : List Frame) : State :=
  entryState L u toyD toyB M [.ptr q] stk

/-- **`SimR` at `f`'s real entry** (`entry_simR_of_call`), its open
premises named:
* `hS`, `SInvAt` at entry (ALL.txt row 838facbe);
* `hP`, `PInv` at entry (the `PInv` row);
* `hne`, `hf`, `hadj`, `hcb`, the memory facts `NoEmptyLive`,
  `EAmbFresh`, `EAdj` and `ConsBelow` (from `MemOK.ambFresh`,
  `MemOK.ambAdj` and `MemOK.cons`, `entry_simR_of_memOK`);
* `hcells`, each committed class `Kc` has a pointer cell with adjacent
  candidates (`UpperOK`), discharged for an explicit memory by
  `fix_hcells`. -/
theorem toy_simR {F : Flags} {L : Linked} {u : Nat} {M : Mem} {q : Ptr} {stk : List Frame} {log : List Event}
    {Kc : List Nat} (hT : L.target = Target.x86_64_linux) (hu : L.units[u]? = some toyP)
    (hS : SInvAt F L (entS L u M q stk)) (hP : PInv F L (entS L u M q stk))
    (hne : NoEmptyLive (entM L u M q)) (hf : EAmbFresh (entM L u M q)) (hadj : EAdj (entM L u M q))
    (hcb : ConsBelow (entM L u M q) (entM L u M q).next)
    (hcells : ∀ i ∈ Kc, ∃ b off al b₁ b₂ j sb, ptrCellAt (entM L u M q) b off al = some (.amb b₁ b₂ j sb) ∧
      (entM L u M q).ambRep j = (entM L u M q).ambRep i ∧ (entM L u M q).choiceOf j ≠ some false ∧
      UpperOK (entM L u M q) b₁ b₂) :
    SimR F L (entS L u M q stk, log) (viewAt Kc (entS L u M q stk, log)) :=
  entry_simR_of_call (a := actT u M.next) hT hu toy_defBody rfl toy_leafOK hS hP hne hf hadj hcb hcells

/-- **The literal view at entry**: `p`'s cell, holding an ambiguity of a
committed class, holds in the view the start of its upper candidate. -/
theorem lit_cell {L : Linked} {u : Nat} {M : Mem} {b₁ b₂ j : Nat} {Kc : List Nat}
    (hin : inKc Kc (entM L u M (.amb b₁ b₂ j .whole)) j = true) :
    ptrCellAt (viewMem Kc (entM L u M (.amb b₁ b₂ j .whole))) (M.next + 0) 0 8 = some (.blk b₂ 0 .whole) := by
  rw [ptrCellAt_viewMem, (pushArgs_ptr (toy_fit _) M 0 (by simp) rfl).1]
  simp [litPtr, hin]

/-- The view's entry memory has the same writable slots. -/
theorem slot_view {Kc : List Nat} {m : Mem} {b off n al : Nat} (h : SlotAt m b off n al) :
    SlotAt (viewMem Kc m) b off n al := by
  obtain ⟨blk, hb, hok, hw⟩ := h
  exact ⟨litBlk Kc m blk, by rw [viewMem_blocks, hb]; rfl, hok, hw⟩

/-- **The view's derivation, the real state's** (`reach_of_view`): at a
real argument `.amb b₁ b₂ j .whole`, from `f`'s real entry, a derivation
whose every state simulates the view's, ending where the view has `*p`'s
cell holding `1`.

The argument's class is committed (`hin`): the view then reads `p`'s
cell as the literal `.blk b₂ 0 .whole` (`lit_cell`). -/
theorem toy_real {fl vo va am mem : Bool} {L : Linked} {E : EnvSpec} {u : Nat} {M : Mem} {b₁ b₂ j : Nat}
    {stk : List Frame} {log : List Event} {Kc : List Nat}
    (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L) (hvv : va = true → vo = false ∧ am = false)
    (hT : L.target = Target.x86_64_linux) (hu : L.units[u]? = some toyP)
    (hS : SInvAt ⟨fl, vo, va, am, mem⟩ L (entS L u M (.amb b₁ b₂ j .whole) stk))
    (hP : PInv ⟨fl, vo, va, am, mem⟩ L (entS L u M (.amb b₁ b₂ j .whole) stk))
    (hne : NoEmptyLive (entM L u M (.amb b₁ b₂ j .whole))) (hf : EAmbFresh (entM L u M (.amb b₁ b₂ j .whole)))
    (hadj : EAdj (entM L u M (.amb b₁ b₂ j .whole)))
    (hcb : ConsBelow (entM L u M (.amb b₁ b₂ j .whole)) (entM L u M (.amb b₁ b₂ j .whole)).next)
    (hcells : ∀ i ∈ Kc, ∃ b off al c₁ c₂ j' sb,
      ptrCellAt (entM L u M (.amb b₁ b₂ j .whole)) b off al = some (.amb c₁ c₂ j' sb) ∧
      (entM L u M (.amb b₁ b₂ j .whole)).ambRep j' = (entM L u M (.amb b₁ b₂ j .whole)).ambRep i ∧
      (entM L u M (.amb b₁ b₂ j .whole)).choiceOf j' ≠ some false ∧ UpperOK (entM L u M (.amb b₁ b₂ j .whole)) c₁ c₂)
    (hin : inKc Kc (entM L u M (.amb b₁ b₂ j .whole)) j = true)
    (hb₂ : b₂ < M.next) (hs : SlotAt M b₂ 0 4 4) :
    Reach (openLTS L E) (Lift (SimR ⟨fl, vo, va, am, mem⟩ L) fun _ => True) (Lift (SimR ⟨fl, vo, va, am, mem⟩ L) fun _ => False)
      (Lift (SimR ⟨fl, vo, va, am, mem⟩ L) (AfterStore b₂)) (entS L u M (.amb b₁ b₂ j .whole) stk, log) :=
  reach_of_view hU hvv (fun _ h => h) (fun _ h => afterStore_live h)
    (view_reach (E := E) (log := log) hT (lit_cell hin) (slot_view (pushArgs_slotAt_lt (toy_fit _) hb₂ hs))) _
    (toy_simR hT hu hS hP hne hf hadj hcb hcells)

/-- **`*p` holds `1` in the real memory**: `toy_real`'s posts, moved to
the real states (`MRel.cellValAt_of_view`). -/
theorem toy_real_cell {fl vo va am mem : Bool} {L : Linked} {E : EnvSpec} {u : Nat} {M : Mem} {b₁ b₂ j : Nat}
    {stk : List Frame} {log : List Event} {Kc : List Nat}
    (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L) (hvv : va = true → vo = false ∧ am = false)
    (hT : L.target = Target.x86_64_linux) (hu : L.units[u]? = some toyP)
    (hS : SInvAt ⟨fl, vo, va, am, mem⟩ L (entS L u M (.amb b₁ b₂ j .whole) stk))
    (hP : PInv ⟨fl, vo, va, am, mem⟩ L (entS L u M (.amb b₁ b₂ j .whole) stk))
    (hne : NoEmptyLive (entM L u M (.amb b₁ b₂ j .whole))) (hf : EAmbFresh (entM L u M (.amb b₁ b₂ j .whole)))
    (hadj : EAdj (entM L u M (.amb b₁ b₂ j .whole)))
    (hcb : ConsBelow (entM L u M (.amb b₁ b₂ j .whole)) (entM L u M (.amb b₁ b₂ j .whole)).next)
    (hcells : ∀ i ∈ Kc, ∃ b off al c₁ c₂ j' sb,
      ptrCellAt (entM L u M (.amb b₁ b₂ j .whole)) b off al = some (.amb c₁ c₂ j' sb) ∧
      (entM L u M (.amb b₁ b₂ j .whole)).ambRep j' = (entM L u M (.amb b₁ b₂ j .whole)).ambRep i ∧
      (entM L u M (.amb b₁ b₂ j .whole)).choiceOf j' ≠ some false ∧ UpperOK (entM L u M (.amb b₁ b₂ j .whole)) c₁ c₂)
    (hin : inKc Kc (entM L u M (.amb b₁ b₂ j .whole)) j = true)
    (hb₂ : b₂ < M.next) (hs : SlotAt M b₂ 0 4 4) :
    Reach (openLTS L E) (Lift (SimR ⟨fl, vo, va, am, mem⟩ L) fun _ => True) (Lift (SimR ⟨fl, vo, va, am, mem⟩ L) fun _ => False)
      (fun c => ∃ k a stk' M', c.1 = .stmt .null (.seq [sRet] k) a stk' M' ∧ cellValAt M' b₂ 0 4 true 4 = some 1)
      (entS L u M (.amb b₁ b₂ j .whole) stk, log) :=
  (toy_real (E := E) hU hvv hT hu hS hP hne hf hadj hcb hcells hin hb₂ hs).bind fun _ h => .done (afterStore_real h)

/-! ### A committed ambiguous argument, explicitly -/

/-- The lower candidate: 16 exposed bytes at address 4096. -/
def blkLo : Block :=
  { size := 16, align := 16, contents := fun _ => .undef, alive := true, addr := some 4096, exposed := true,
    born := 0, died := none, kind := .object true, owner := .envHeap, ty := .untyped, shared := true }

/-- The upper candidate: 16 exposed live bytes of the environment's heap,
at 4112, the lower's end. -/
def blkHi : Block := { blkLo with addr := some 4112, born := 1 }

/-- Two adjacent heap blocks, `0` and `1`, the class `0` committed to the
upper (`ambChoice 0 = some true`). -/
def m₀ : Mem :=
  { Mem.empty with
    blocks := (fun b => if b = 0 then some blkLo else if b = 1 then some blkHi else none)
    next := 2
    clock := 2
    ambChoice := (fun r => if r = 0 then some true else none)
    ambNext := 1 }

/-- `malloc`'s ambiguous pointer to the upper block's start. -/
abbrev qAmb : Ptr := .amb 0 1 0 .whole

/-- The real entry memory at `qAmb`: `p`'s cell is block `2`. -/
abbrev fixM (L : Linked) (u : Nat) : Mem := entM L u m₀ qAmb

/-- The classes the fixture's view commits: the class `0` of `qAmb`. -/
abbrev fixKc : List Nat := [0]

theorem setMem_ambRep (m : Mem) (b off : Nat) (bs : List AByte) : (setMem m b off bs).ambRep = m.ambRep := by
  unfold setMem; split <;> rfl

theorem setMem_ambChoice (m : Mem) (b off : Nat) (bs : List AByte) :
    (setMem m b off bs).ambChoice = m.ambChoice := by
  unfold setMem; split <;> rfl

theorem fixM_ambRep (L : Linked) (u : Nat) : (fixM L u).ambRep = id := by
  show (setMem (m₀.alloc 8 8 (L.declTy u tP) (.object true) .unit false).1 m₀.next 0 (ptrFrags qAmb)).ambRep = _
  exact setMem_ambRep _ _ _ _
theorem fixM_ambChoice (L : Linked) (u : Nat) : (fixM L u).ambChoice = m₀.ambChoice := by
  show (setMem (m₀.alloc 8 8 (L.declTy u tP) (.object true) .unit false).1 m₀.next 0 (ptrFrags qAmb)).ambChoice = _
  exact setMem_ambChoice _ _ _ _

theorem fixM_cell (L : Linked) (u : Nat) : ptrCellAt (fixM L u) (m₀.next + 0) 0 8 = some qAmb :=
  (pushArgs_ptr (toy_fit qAmb) m₀ 0 (by decide) rfl).1

/-- **The cells premise, at an explicit memory**: the committed class `0`
has `p`'s cell holding `.amb 0 1 0 .whole`, its choice not the lower,
with adjacent candidates, `UpperOK` included. -/
theorem fix_hcells (L : Linked) (u : Nat) :
    ∀ i ∈ fixKc, ∃ b off al b₁ b₂ j sb, ptrCellAt (fixM L u) b off al = some (.amb b₁ b₂ j sb) ∧
      (fixM L u).ambRep j = (fixM L u).ambRep i ∧ (fixM L u).choiceOf j ≠ some false ∧ UpperOK (fixM L u) b₁ b₂ := by
  intro i hi
  simp only [List.mem_singleton] at hi
  subst hi
  refine ⟨_, 0, 8, 0, 1, 0, .whole, fixM_cell L u, rfl, ?_, ?_⟩
  · simp [Mem.choiceOf, fixM_ambRep, fixM_ambChoice, m₀]
  · intro blk₁ blk₂ h₁ h₂
    rw [pushArgs_blocks_lt (toy_fit qAmb) (show 0 < m₀.next by decide)] at h₁
    rw [pushArgs_blocks_lt (toy_fit qAmb) (show 1 < m₀.next by decide)] at h₂
    simp only [m₀, Option.some.injEq, reduceIte, Nat.one_ne_zero] at h₁ h₂
    subst h₁ h₂
    decide

/-- The committed class is not empty, and its pointer is an ambiguity. -/
example (L : Linked) (u : Nat) : ptrCellAt (fixM L u) 2 0 8 = some (.amb 0 1 0 .whole) := fixM_cell L u


theorem fix_inKc (L : Linked) (u : Nat) : inKc fixKc (fixM L u) 0 = true := by
  simp [inKc, fixM_ambRep]

/-- **The fixture's view commits the argument's class**: in the view's
entry memory (`viewMem fixKc`), `p`'s cell holds the literal pointer to
the upper block's start. Fails if `fixKc` selects no class or the literal
rewrite stops. -/
theorem fix_view_cell (L : Linked) (u : Nat) :
    ptrCellAt (viewMem fixKc (fixM L u)) 2 0 8 = some (.blk 1 0 .whole) := by
  rw [ptrCellAt_viewMem, show (2 : Nat) = m₀.next + 0 from rfl, fixM_cell]
  simp only [Option.map_some, litPtr, fix_inKc, reduceIte]

theorem fix_slot : SlotAt m₀ 1 0 4 4 :=
  ⟨blkHi, rfl, by decide, rfl, fun _ _ _ _ _ h => h⟩

/-! #### The fixture's memory facts -/

/-- `p`'s cell as `Mem.alloc` gives it, before the store. -/
def freshB (L : Linked) (u : Nat) : Block :=
  { size := 8, align := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 2, died := none, kind := .object true, owner := .unit, ty := L.declTy u tP, eff := fun _ => none,
    regLike := false }

/-- The memory `fixM` is the store of `qAmb` into the fresh cell. -/
theorem fixM_eq (L : Linked) (u : Nat) :
    fixM L u = setMem (m₀.alloc 8 8 (L.declTy u tP) (.object true) .unit false).1 m₀.next 0 (ptrFrags qAmb) := rfl

theorem fixM_blocks (L : Linked) (u : Nat) (b : BlockId) :
    (fixM L u).blocks b = if b = 2 then some (Mem.setBytes (freshB L u) 0 (ptrFrags qAmb)) else m₀.blocks b := by
  rw [fixM_eq]
  unfold setMem
  by_cases hb : b = 2
  · subst hb; rfl
  · simp only [hb, ↓reduceIte]
    show (if b = 2 then _ else (if b = 2 then _ else m₀.blocks b)) = _
    simp [hb]

theorem fixM_constraints (L : Linked) (u : Nat) : (fixM L u).constraints = [] := by
  rw [fixM_eq]; unfold setMem; split <;> rfl

theorem fixM_extCalls (L : Linked) (u : Nat) : (fixM L u).extCalls = fun _ => none := by
  rw [fixM_eq]; unfold setMem; split <;> rfl

theorem fixM_ambNext (L : Linked) (u : Nat) : (fixM L u).ambNext = 1 := by
  rw [fixM_eq]; unfold setMem; split <;> rfl

theorem ptrFrags_getD {q p : Ptr} {i k : Nat} (h : (ptrFrags q).getD i .undef = .frag p k) : p = q := by
  unfold ptrFrags at h
  by_cases hi : i < 8
  · simp [List.getD_eq_getElem?_getD, hi] at h; exact h.1.symm
  · simp [List.getD_eq_getElem?_getD, hi] at h

/-- Every fragment `fixM` holds is of `qAmb`. -/
theorem fixM_frag {L : Linked} {u : Nat} {b : BlockId} {blk : Block} (hb : (fixM L u).blocks b = some blk)
    {i : Nat} {p : Ptr} {k : Nat} (h : blk.contents i = .frag p k) : p = qAmb := by
  rw [fixM_blocks] at hb
  by_cases e : b = 2
  · simp only [e, ↓reduceIte, Option.some.injEq] at hb
    subst hb
    simp only [Mem.setBytes, freshB] at h
    split at h
    · exact ptrFrags_getD h
    · cases h
  · simp only [e, ↓reduceIte, m₀] at hb
    split at hb
    · cases hb; cases h
    · split at hb
      · cases hb; cases h
      · cases hb

/-- The only ambiguity `fixM` holds is `qAmb`'s. -/
theorem fixM_eAmbAt {L : Linked} {u : Nat} {b₁ b₂ j : Nat} (h : EAmbAt (fixM L u) b₁ b₂ j) :
    b₁ = 0 ∧ b₂ = 1 ∧ j = 0 := by
  rcases h with ⟨b, blk, i, s, k, hb, -, -, -, hc⟩ | ⟨c, hc, -⟩ | ⟨f, h, cs, hf, -⟩
  · have e := fixM_frag hb hc
    simp only [qAmb, Ptr.amb.injEq] at e
    exact ⟨e.1, e.2.1, e.2.2.1⟩
  · rw [fixM_constraints] at hc; cases hc
  · rw [fixM_extCalls] at hf; cases hf

theorem fix_ne (L : Linked) (u : Nat) : NoEmptyLive (fixM L u) := by
  intro b blk hb _
  rw [fixM_blocks] at hb
  by_cases e : b = 2
  · simp only [e, ↓reduceIte, Option.some.injEq] at hb
    subst hb; show 0 < 8; decide
  · simp only [e, ↓reduceIte, m₀] at hb
    split at hb
    · cases hb; decide
    · split at hb
      · cases hb; decide
      · cases hb

theorem fix_fresh (L : Linked) (u : Nat) : EAmbFresh (fixM L u) where
  rep k hk j hj := by rw [fixM_ambRep]; exact hj
  below b₁ b₂ j h := by rw [fixM_ambNext, (fixM_eAmbAt h).2.2]; decide
  pairs b₁ b₂ j b₁' b₂' j' h h' _ := by
    obtain ⟨e₁, e₂, -⟩ := fixM_eAmbAt h
    obtain ⟨e₁', e₂', -⟩ := fixM_eAmbAt h'
    exact ⟨e₁.trans e₁'.symm, e₂.trans e₂'.symm⟩

theorem fix_cons (L : Linked) (u : Nat) : ConsBelow (fixM L u) (fixM L u).next := by
  intro c hc; rw [fixM_constraints] at hc; cases hc

theorem fix_adj (L : Linked) (u : Nat) : EAdj (fixM L u) := by
  intro b₁ b₂ j h
  obtain ⟨rfl, rfl, -⟩ := fixM_eAmbAt h
  refine ⟨by decide, blkLo, blkHi, 4096, ?_, ?_, rfl, rfl, rfl, by decide⟩
  · rw [fixM_blocks]; rfl
  · rw [fixM_blocks]; rfl

/-- **`entry_simR_of_call` at the explicit memory**, `Kc = [0]`, the cells
premise (`fix_hcells`) and the memory facts (`fix_ne`, `fix_fresh`,
`fix_adj`, `fix_cons`) discharged. -/
theorem fix_simR {F : Flags} {L : Linked} {u : Nat} {stk : List Frame} {log : List Event}
    (hT : L.target = Target.x86_64_linux) (hu : L.units[u]? = some toyP)
    (hS : SInvAt F L (entS L u m₀ qAmb stk)) (hP : PInv F L (entS L u m₀ qAmb stk)) :
    SimR F L (entS L u m₀ qAmb stk, log) (viewAt fixKc (entS L u m₀ qAmb stk, log)) :=
  toy_simR hT hu hS hP (fix_ne L u) (fix_fresh L u) (fix_adj L u) (fix_cons L u) (fix_hcells L u)

/-- **`toy_real_cell` at the explicit memory**: from the real entry with
`p` holding `.amb 0 1 0 .whole`, the derivation to `*p`'s cell, block
`1`'s first `int`, holding `1` in the real memory. -/
theorem fix_real {fl vo va am mem : Bool} {L : Linked} {E : EnvSpec} {u : Nat} {stk : List Frame} {log : List Event}
    (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L) (hvv : va = true → vo = false ∧ am = false)
    (hT : L.target = Target.x86_64_linux) (hu : L.units[u]? = some toyP)
    (hS : SInvAt ⟨fl, vo, va, am, mem⟩ L (entS L u m₀ qAmb stk)) (hP : PInv ⟨fl, vo, va, am, mem⟩ L (entS L u m₀ qAmb stk)) :
    Reach (openLTS L E) (Lift (SimR ⟨fl, vo, va, am, mem⟩ L) fun _ => True) (Lift (SimR ⟨fl, vo, va, am, mem⟩ L) fun _ => False)
      (fun c => ∃ k a stk' M', c.1 = .stmt .null (.seq [sRet] k) a stk' M' ∧ cellValAt M' 1 0 4 true 4 = some 1)
      (entS L u m₀ qAmb stk, log) :=
  toy_real_cell hU hvv hT hu hS hP (fix_ne L u) (fix_fresh L u) (fix_adj L u) (fix_cons L u) (fix_hcells L u) (fix_inKc L u) (by decide) fix_slot

/-- **`fix_real` in a link of the one unit `toyP`**: `UnitsAt` discharged
(`toy_unitsAt`); the state invariants at entry (`SInvAt`, `PInv`) are the
caller's. -/
theorem fix_real_one {fl vo va am mem : Bool} {L : Linked} {E : EnvSpec} {stk : List Frame} {log : List Event}
    (hvv : va = true → vo = false ∧ am = false)
    (hT : L.target = Target.x86_64_linux) (hL : L.units = [toyP])
    (hS : SInvAt ⟨fl, vo, va, am, mem⟩ L (entS L 0 m₀ qAmb stk)) (hP : PInv ⟨fl, vo, va, am, mem⟩ L (entS L 0 m₀ qAmb stk)) :
    Reach (openLTS L E) (Lift (SimR ⟨fl, vo, va, am, mem⟩ L) fun _ => True) (Lift (SimR ⟨fl, vo, va, am, mem⟩ L) fun _ => False)
      (fun c => ∃ k a stk' M', c.1 = .stmt .null (.seq [sRet] k) a stk' M' ∧ cellValAt M' 1 0 4 true 4 = some 1)
      (entS L 0 m₀ qAmb stk, log) :=
  fix_real (toy_unitsAt hT hL) hvv hT (by rw [hL]; rfl) hS hP

end VerifiedCC.Logic.VCG.Examples.AmbToy
