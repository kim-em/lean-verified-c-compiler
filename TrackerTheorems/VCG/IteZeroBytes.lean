/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.VolRead
import TrackerTheorems.VCG.FrameStore
import TrackerTheorems.VCG.ItePtr

/-!
# `if (p)` on a pointer variable holding zero integer bytes

For an object or `void` pointer accessed with the `.ptr` chunk (a
function pointer's `.fnPtr` load decodes with `Decode.fnInts`, not
covered here). C17 6.7.9p10 makes a pointer object with static storage
duration and no initializer a null pointer; on the repository's x86-64
representation the null pointer is all-zero bytes, and the startup model
(`InitMem`) writes them as integer bytes. Such an object therefore holds
integer bytes, not a stored pointer's fragments, so its read as a pointer
is no `ptrVal` (`ptrCellAt` asks the fragments): the load decodes the
bytes as an integer converted to a pointer (`Mem.Decode.ptrInts`), which
draws an ambiguity identifier (`Mem.bumpAmb`). For the integer 0 the
conversion is the null pointer: no block is at address 0
(`AddrPos`, kept by revealing more addresses, `AddrPos.revealMore`).

* `load_zero`, `load_zero_inv`: the read, and that it is the only one.
* `step_zload`: the step of the read, to the null pointer, in the memory
  with the identifier drawn.
* `reach_iteZeroPtr`, `reach_vcg_iteZeroPtr`: `if (p) t else e` on such
  a variable `p` goes to `e`, in `m.bumpAmb`; over the frame
  (`FrB.bumpAmb`) the entry memory is as it was.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### No block at address 0 -/

/-- **Every revealed address is positive.** -/
def AddrPos (m : Mem) : Prop := ∀ b blk a, m.blocks b = some blk → blk.addr = some a → 0 < a

theorem _root_.VerifiedCC.Logic.MemOK.addrPos {m : Mem} (h : MemOK m) : AddrPos m := by
  intro b blk a hb ha
  obtain ⟨pl, hpl, -⟩ := h.minv.consistent
  obtain ⟨-, hpos, -, hpa⟩ := hpl b blk hb
  rw [← hpa a ha]; exact hpos

namespace AddrPos
variable {m : Mem}

theorem update (h : AddrPos m) {b : BlockId} {blk : Block} {a : Nat} (ha : 0 < a) :
    AddrPos (m.update b { blk with addr := some a }) := by
  intro b' blk' a' hb' ha'
  simp only [Mem.update] at hb'
  split at hb'
  · cases hb'; simp at ha'; omega
  · exact h b' blk' a' hb' ha'

theorem reveal (h : AddrPos m) {b : BlockId} {m' : Mem} {a : Nat} (hr : Mem.Reveal m b m' a) : AddrPos m' := by
  cases hr with
  | known => exact h
  | fresh _ _ _ hv => exact h.update hv.2.1

theorem revealDead (h : AddrPos m) {p : Ptr} {m' : Mem} (hr : Mem.RevealDead m p m') : AddrPos m' := by
  cases hr with
  | known => exact h
  | fresh _ _ _ hv => exact h.update hv.2.1
  | none => exact h
  | other => exact h

theorem revealMore (h : AddrPos m) {m' : Mem} (hr : Mem.RevealMore m m') : AddrPos m' := by
  induction hr with
  | refl => exact h
  | step hr _ ih => exact ih (h.reveal hr)
  | dead hr _ ih => exact ih (h.revealDead hr)

theorem bumpAmb (h : AddrPos m) : AddrPos m.bumpAmb := h

/-- **The integer 0 converted to a pointer is the null pointer.** -/
theorem intToPtr (h : AddrPos m) : m.IntToPtr 0 (.addr 0) :=
  .none fun b blk a hc => by
    obtain ⟨hb, -, -, -, ha, hle, -⟩ := hc
    have := h b blk a hb ha
    simp at hle; omega

theorem intToPtr_inv (h : AddrPos m) {p : Ptr} (hp : m.IntToPtr 0 p) : p = .addr 0 := by
  have hno : ∀ b blk a, ¬ Cand m (0 : BitVec 64).toNat b blk a := by
    rintro b blk a ⟨hb, -, -, -, ha, hle, -⟩
    have := h b blk a hb ha
    simp at hle; omega
  cases hp with
  | none => rfl
  | one hc => exact (hno _ _ _ hc).elim
  | two _ hc => exact (hno _ _ _ hc).elim

end AddrPos

/-! ### The read -/

/-- Integer bytes have no pointer fragment to make whole. -/
theorem wholePtr_of_ints {bs : List AByte} {ints : List (BitVec 8)} (h : intsOf bs = some ints) :
    Mem.wholePtr bs = none := by
  cases bs with
  | nil => rfl
  | cons x bs => cases x <;> simp_all [intsOf, Mem.wholePtr]

/-- Integer bytes reveal nothing. -/
theorem revealFrags_of_ints (m : Mem) {bs : List AByte} {ints : List (BitVec 8)} (h : intsOf bs = some ints) :
    Mem.RevealFrags m bs m := by
  induction bs generalizing ints with
  | nil => exact .nil
  | cons x bs ih =>
    cases x <;> simp [intsOf] at h
    obtain ⟨_, h1, -⟩ := h
    exact .other (fun _ _ h => by cases h) (ih h1)

theorem revealFrags_ints {m m' : Mem} {bs : List AByte} {ints : List (BitVec 8)} (h : intsOf bs = some ints)
    (he : Mem.RevealFrags m bs m') : m' = m := by
  induction he generalizing ints with
  | nil => rfl
  | fragLive => simp [intsOf] at h
  | fragDead => simp [intsOf] at h
  | other _ _ ih =>
    rename_i b _ _ _
    cases b <;> simp [intsOf] at h
    obtain ⟨_, h1, -⟩ := h
    exact ih h1

section
variable {m : Mem} {b : BlockId} {al : Nat}

/-- The bytes of a pointer cell holding the integer 0. -/
theorem zero_bytes (hz : cellValAt m b 0 8 false al = some 0) :
    ∃ blk ints, m.blocks b = some blk ∧ ReadOK blk 0 8 al ∧ intsOf (Mem.getBytes blk 0 8) = some ints ∧
      BitVec.ofNat 64 (natOfBytes ints) = 0 := by
  obtain ⟨blk, ints, hb, hok, hi, hv⟩ := cellValAt_some hz
  refine ⟨blk, ints, hb, hok, hi, ?_⟩
  simp only [intOfBytes, Bool.false_eq_true, ite_false] at hv
  have : natOfBytes ints = 0 := by exact_mod_cast hv.symm
  rw [this]; rfl

/-- **The read as a pointer of a cell holding the integer 0**: the null
pointer, an identifier drawn. -/
theorem load_zero (hz : cellValAt m b 0 8 false al = some 0) (hp : AddrPos m) {ps : PtrSub} :
    m.Load .ptr al (.blk b 0 ps) b 0 m.bumpAmb (.ptr (.addr 0)) := by
  obtain ⟨blk, ints, hb, hok, hi, h0⟩ := zero_bytes hz
  refine .mk (show m.Resolve (.blk b 0 ps) 8 al b 0 from resolve_at hb hok) hb ?_
  have hc : m.commit (.blk b 0 ps) true = m := rfl
  rw [hc]
  have hip : m.IntToPtr (BitVec.ofNat 64 (natOfBytes ints)) (.addr (BitVec.ofNat 64 (natOfBytes ints))) := by
    rw [h0]; exact hp.intToPtr
  have := Mem.Decode.ptrInts (m := m) (wholePtr_of_ints hi) (revealFrags_of_ints m hi) (intBytes_of_ints m hi) hip
  rw [h0] at this
  exact this

theorem load_zero_inv (hz : cellValAt m b 0 8 false al = some 0) (hp : AddrPos m) {ps : PtrSub} {b' off' : Nat}
    {m' : Mem} {v : Val} (hl : m.Load .ptr al (.blk b 0 ps) b' off' m' v) :
    b' = b ∧ off' = 0 ∧ m' = m.bumpAmb ∧ v = .ptr (.addr 0) := by
  obtain ⟨blk, ints, hb, hok, hi, h0⟩ := zero_bytes hz
  cases hl with
  | mk hr hb' hd =>
    obtain ⟨e1, e2⟩ := resolve_at_inv (show m.Resolve (.blk b 0 ps) 8 al b' off' from hr)
    subst b' off'
    rw [hb] at hb'; cases hb'
    have hc : m.commit (.blk b 0 ps) true = m := rfl
    rw [hc] at hd
    simp only [Chunk.size] at hd
    cases hd with
    | ptrWhole hw => rw [wholePtr_of_ints hi] at hw; cases hw
    | ptrInts _ hrf hib hip =>
      obtain rfl := revealFrags_ints hi hrf
      rw [intBytes_of_ints _ hi] at hib; cases hib
      rw [h0] at hip
      obtain rfl := hp.intToPtr_inv hip
      exact ⟨rfl, rfl, rfl, rfl⟩
    | ptrIndet _ hrf hib =>
      obtain rfl := revealFrags_ints hi hrf
      rw [intBytes_of_ints _ hi] at hib; cases hib
    | indet hne => exact absurd rfl hne

theorem loadV_zero (hz : cellValAt m b 0 8 false al = some 0) (hp : AddrPos m) {ps : PtrSub} :
    m.LoadV .ptr al (.blk b 0 ps) b 0 m.bumpAmb (.ptr (.addr 0)) :=
  Mem.LoadV.ofLoad (load_zero hz hp) (by simp)

theorem loadV_zero_inv (hz : cellValAt m b 0 8 false al = some 0) (hp : AddrPos m) {ps : PtrSub} {b' off' : Nat}
    {m' : Mem} {v : Val} (hl : m.LoadV .ptr al (.blk b 0 ps) b' off' m' v) :
    b' = b ∧ off' = 0 ∧ m' = m.bumpAmb ∧ v = .ptr (.addr 0) := by
  cases hl with
  | wide _ hl₁ hx hpk _ =>
    obtain ⟨rfl, rfl, -, -⟩ := load_zero_inv hz hp hl₁
    obtain ⟨blk, ints, hb, -, hi, -⟩ := zero_bytes hz
    cases hpk with
    | mk hb₀ _ _ hex =>
      obtain ⟨i, hi', hu⟩ := hex
      rw [hb] at hb₀; cases hb₀
      obtain ⟨x, hx'⟩ := intsOf_mem hi (blk.contents (0 + i))
        (by simp [Mem.getBytes]; exact ⟨i, by simpa [hx, Chunk.size] using hi', by simp⟩)
      rw [hx'] at hu; cases hu
  | other _ hl => exact load_zero_inv hz hp hl

end

/-! ### The steps of the read -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem}
  {r : VarRef} {t : QualType} {l : SrcPos} {cst fe : Bool} {rp : List ConvKind} {ty : QualType} {cat : ValueCat}
  {loc : SrcPos} {c : ExprCont} {k : Cont} {stk : List Frame} {q₀ : QualType}

/-- The conversion node over an operand not yet done is inert
(`inert_vconv`, for a pointer type). -/
theorem inert_zconv (ht : t.ty = .pointer q₀) :
    Inert L a m (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.src (.mk (.var r) t .lvalue l)]) := by
  have hk : (RExpr.src (.mk (.var r) t .lvalue l)).done = none := rfl
  have hsl : RedInSlice L.target (L.enums a.unit) (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty
      [.src (.mk (.var r) t .lvalue l)]) → False := fun hs => by have := hs.1 _ (List.mem_singleton_self _); simp [RExpr.done] at this
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by
      intro hv
      unfold VolRedex at hv
      split at hv <;> simp_all [RExpr.done]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      obtain ⟨-, -, ⟨c', hc'⟩, -⟩ := hagg
      change t.ty = _ at hc'
      rw [ht] at hc'; cases hc'
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu
      all_goals first
        | (simp [RExpr.done] at hk; done)
        | exact hsl ‹_›
        | (cases ‹BFRedex _ _ _›; done)
        | (simp_all [accessed, NullptrRedex]; done)
        | (cases ‹BFRedex _ _ _›)
    slice := fun hs => (hsl hs).elim }

/-- **The variable** designates its block (`step_vvar`, for a pointer
type). -/
theorem step_zvar (ht : t.ty = .pointer q₀) {b : BlockId} (hb : refBlock ⟨L, a⟩ r = some b)
    (hc : NotAsm c) {l' : Option Event} {s : State}
    (hs : Step L E log (.expr (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.src (.mk (.var r) t .lvalue l)])
      c k a stk m) l' s) :
    l' = none ∧ s = .expr (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.loc (.blk b 0 .whole) []])
      c k a stk m := by
  have hpe : PE ⟨L, a⟩ m (.mk (.var r) t .lvalue l) (.src (.mk (.var r) t .lvalue l)) :=
    .src (.inr (.inl ⟨r, t, l, rfl, by simp [hb]⟩))
  obtain ⟨rfl, r₀, x, r', m', hp, hred, rfl⟩ := step_inert
    (fun r₀ x r' hp => by
      rcases plug_single hp with ⟨rfl, -⟩ | ⟨k', hp', -⟩
      · exact inert_zconv ht
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hpe; exact he₀.inert)
    (fun r₀ x r' hp => by
      rcases plugRet_single hp with rfl | ⟨k', hp'⟩
      · exact inert_zconv ht
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hpe; exact he₀.inert)
    (not_exprConflict_one not_exprConflict_src) rfl hc hs
  rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k', hp', rfl⟩
  · cases hred
    rename_i i _ _ _ hk
    match i, hk with
    | 0, hk => simp at hk
    | _ + 1, hk => simp at hk
  · obtain ⟨rfl, rfl⟩ := plug_src hp'
    refine ⟨rfl, ?_⟩
    cases r with
    | «local» x =>
      cases hred with
      | localVar hx => simp [refBlock] at hb; rw [hb] at hx; cases hx; rfl
      | unfold hk => simp [kidsOf] at hk
      | vmUnfold hk => simp [vmKids] at hk
    | global s nm =>
      cases hred with
      | globalVar hx => simp [refBlock] at hb; rw [hb] at hx; cases hx; rfl
      | unfold hk => simp [kidsOf] at hk
      | vmUnfold hk => simp [vmKids] at hk

theorem only_zvar (ht : t.ty = .pointer q₀) {b : BlockId} (hb : refBlock ⟨L, a⟩ r = some b) (hc : NotAsm c) :
    Only L E log (.expr (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.src (.mk (.var r) t .lvalue l)])
        c k a stk m)
      (.expr (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.loc (.blk b 0 .whole) []]) c k a stk m) := by
  refine ⟨?_, fun _ _ hs => step_zvar ht hb hc hs⟩
  have hred : Red ⟨L, a⟩ (.src (.mk (.var r) t .lvalue l)) m (.loc (.blk b 0 .whole) []) m := by
    cases r with
    | «local» x => exact .localVar (by simpa [refBlock] using hb)
    | global s nm =>
      cases nm with
      | none => exact .globalVar (by simpa [refBlock] using hb)
      | some _ => simp [refBlock] at hb
  exact .exprStep (not_exprConflict_one not_exprConflict_src) (by unfold PlugRed; exact .kid (i := 0) rfl .here) hred

/-- The read's redex steps, in a memory with no block at address 0
(`AddrPos`), the cell a readable non-volatile `.ptr` access holding
0. -/
theorem red_zload (hvol : t.quals.volatile = false) {al : Nat}
    (ha : accessOf L.target (L.enums a.unit) t = some (.ptr, al)) {b : BlockId}
    (hz : cellValAt m b 0 8 false al = some 0) (hp : AddrPos m) :
    Red ⟨L, a⟩ (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.loc (.blk b 0 .whole) []]) m
      (.val (.ptr (.addr 0)) ([] ++ [⟨false, b, 0, Chunk.ptr.size, false, false, MemberRepr m b 0 (.mk (.var r) t .lvalue l),
        touchKindAt m b 0 .ptr (.mk (.var r) t .lvalue l)⟩])) m.bumpAmb :=
  .load hvol ha (loadV_zero hz hp) (by simp [WriteClash])


/-- **The read of a pointer variable holding the integer 0**: one silent
step, to the null pointer, in the memory with an identifier drawn. -/
theorem step_zload (ht : t.ty = .pointer q₀) (hvol : t.quals.volatile = false) (hd : declVol ⟨L, a⟩ r = false)
    {al : Nat}
    (ha : accessOf L.target (L.enums a.unit) t = some (.ptr, al)) {b : BlockId}
    (hz : cellValAt m b 0 8 false al = some 0) (hp : AddrPos m) (hc : NotAsm c) {l' : Option Event} {s : State}
    (hs : Step L E log (.expr (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.loc (.blk b 0 .whole) []])
      c k a stk m) l' s) :
    l' = none ∧ ∃ fp, s = .expr (.val (.ptr (.addr 0)) fp) c k a stk m.bumpAmb := by
  have hnc : ¬ ExprConflict (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.loc (.blk b 0 .whole) []]) :=
    not_exprConflict_one not_exprConflict_loc
  have hty : (Ast.Expr.mk (.var r) t .lvalue l).ty = t := rfl
  cases hs
  all_goals first
    | (exact absurd rfl (hc _ _ _ _ _))
    | (exact absurd ‹ExprCont.asmConflict _ _› (hc.noConflict _))
    | (simp [RExpr.done] at *; done)
    | skip
  case exprStep =>
    rename_i r₀ x r' m' _ hpr hr
    unfold PlugRed at hpr
    split at hpr
    · rename_i hbi
      rcases plugRet_single hpr with rfl | ⟨k', hp'⟩
      · nomatch hbi
      · obtain ⟨rfl, -⟩ := plugRet_loc hp'; nomatch hbi
    rcases plug_single hpr with ⟨rfl, rfl⟩ | ⟨k', hp', rfl⟩
    · cases hr
      all_goals first
        | (simp_all [storeLhs]; done)
        | (exfalso; rename_i hk; have := List.mem_of_getElem? hk; simp at this)
        | skip
      have ha' := ‹accessOf _ _ (Ast.Expr.ty _) = some _›
      have hl := ‹Mem.LoadV _ _ _ _ _ _ _ _›
      rw [hty, ha] at ha'; cases ha'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_zero_inv hz hp hl
      exact ⟨rfl, _, rfl⟩
    · obtain ⟨rfl, rfl⟩ := plug_loc hp'; cases hr
  case vol =>
    rename_i r₀ x _ _ hpl hv
    rcases plug_single hpl with ⟨rfl, rfl⟩ | ⟨k', hp', rfl⟩
    · cases hv with
      | load hv' => rw [hty, hvol] at hv'; cases hv'
    · obtain ⟨rfl, rfl⟩ := plug_loc hp'; cases hv
  all_goals exfalso
  case exprUB =>
    rcases plug_single ‹Plug _ _ _ _› with ⟨rfl, -⟩ | ⟨k', hp', -⟩
    · rename_i hn; exact hn ⟨_, _, red_zload hvol ha hz hp⟩
    · obtain ⟨rfl, -⟩ := plug_loc hp'; simp [RedInSlice] at *
  case exprUBSome =>
    rcases plug_single ‹Plug _ _ _ _› with ⟨rfl, -⟩ | ⟨k', hp', -⟩
    · cases ‹RedUB _ _ _› with
      | placed hrm _ hn => exact hn ⟨_, _, red_zload hvol ha (cellValAt_revealMore hrm hz) (hp.revealMore hrm)⟩
      | picked hrm hrc hpk _ _ =>
        obtain ⟨t', p', c', al', hrt, ha', -, hsz, hres⟩ := hrc
        simp only [readTarget] at hrt; cases hrt
        rw [hty, ha] at ha'; cases ha'
        simp only [Mem.norm] at hres
        obtain ⟨e1, e2⟩ := resolve_at_inv hres
        subst e1 e2
        obtain ⟨blk, ints, hb, -, hi, -⟩ := zero_bytes (cellValAt_revealMore hrm hz)
        cases hpk with
        | mk hb₀ _ _ hex =>
          obtain ⟨i, hi', hu⟩ := hex
          rw [hb] at hb₀; cases hb₀
          obtain ⟨x, hx'⟩ := intsOf_mem hi (blk.contents (0 + i))
            (by simp [Mem.getBytes]; exact ⟨i, by simpa [← hsz, Chunk.size] using hi', by simp⟩)
          rw [hx'] at hu; cases hu
      | volObj hacc _ _ _ hres hb hvt _ =>
        simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
        obtain ⟨rfl, rfl, rfl⟩ := hacc
        obtain ⟨e1, e2⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
        subst e1 e2
        exact not_volTouch (by simpa using namedObj_var hd) (cellValAt_nonvol hz hb) hvt
      | volVa hva => simp [vaAccessed] at hva
      | _ =>
        first
          | (cases ‹BFRedex _ _ _›; done)
          | (simp_all [accessed, NullptrRedex]; done)
          | (rcases ‹_ ∨ _› with h | h <;> simp_all [accessed, NullptrRedex])
    · obtain ⟨rfl, -⟩ := plug_loc hp'; exact inert_loc.notUB ‹_›
  case exprConflictUB => exact hnc ‹_›
  case volUB =>
    rcases plug_single ‹Plug _ _ _ _› with ⟨rfl, -⟩ | ⟨k', hp', -⟩
    · have hvr := ‹VolRedex _ _ _›
      simp only [VolRedex, hty, hvol] at hvr; simp at hvr
    · obtain ⟨rfl, -⟩ := plug_loc hp'; simp [VolRedex] at *
  case allocaUB | call | callUB | callPreUB | callPreCompUB | trap | stmtExprS | stmtExprUB =>
    first
      | (cases ‹CallStep _ _ _ _ _ _ _ _ _ _ _› <;>
          (rcases plug_single ‹Plug _ _ _ _› with ⟨h, -⟩ | ⟨_, hp', -⟩
           · cases h
           · obtain ⟨h, -⟩ := plug_loc hp'; cases h))
      | (rcases plug_single ‹Plug _ _ _ _› with ⟨h, -⟩ | ⟨_, hp', -⟩
         · cases h
         · obtain ⟨h, -⟩ := plug_loc hp'; cases h)
  case alloca =>
    rcases plugRet_single ‹PlugRet _ _ _ _› with h | ⟨_, hp'⟩
    · cases h
    · obtain ⟨h, -⟩ := plugRet_loc hp'; cases h
  case atomic | atomicVol =>
    rcases plugRet_single ‹PlugRet _ _ _ _› with rfl | ⟨_, hp'⟩
    · first | cases ‹AtomicStep _ _ _ _ _ _› | cases ‹AtomicVolStep _ _ _ _ _ _ _›
    · obtain ⟨rfl, -⟩ := plugRet_loc hp'
      first | cases ‹AtomicStep _ _ _ _ _ _› | cases ‹AtomicVolStep _ _ _ _ _ _ _›
  case atomicUB | atomicVolUB | atomicHitUB =>
    rcases plug_single ‹Plug _ _ _ _› with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · simp [AtomicRedex, AtomicNodeIn] at *
    · obtain ⟨rfl, -⟩ := plug_loc hp'; simp [AtomicRedex] at *
  case atomicUBSome =>
    rcases plug_single ‹Plug _ _ _ _› with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · cases ‹AtomicUBSome _ _ _›
    · obtain ⟨rfl, -⟩ := plug_loc hp'; cases ‹AtomicUBSome _ _ _›
  case exprAggUB =>
    rcases plug_single ‹Plug _ _ _ _› with ⟨h, -⟩ | ⟨_, hp', -⟩
    · cases h
      obtain ⟨-, -, ⟨c', hc'⟩, -⟩ := ‹AggNodeIn _ _ _ _ _ _›
      rw [hty, ht] at hc'; cases hc'
    · obtain ⟨h, -⟩ := plug_loc hp'; cases h
  case volRMW | volRMWReadConflictUB =>
    rcases plug_single ‹Plug2 _ _ _ _ _ _›.plug with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · cases ‹VolRMW _ _ _ _ _ _ _ _›
    · obtain ⟨rfl, -⟩ := plug_loc hp'; cases ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWUB =>
    rcases plug_single ‹Plug _ _ _ _› with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · simp [VolRMWRedex] at *
    · obtain ⟨rfl, -⟩ := plug_loc hp'; simp [VolRMWRedex] at *

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {r : VarRef} {t : QualType} {l : SrcPos} {cst fe : Bool} {rp : List ConvKind} {ty : QualType}
  {cat : ValueCat} {loc : SrcPos} {k : Cont} {stk : List Frame} {q₀ : QualType}

/-- **`if (p) t else e` on a non-volatile object or `void` pointer
variable `p` (the `.ptr` chunk) holding the integer 0** (module
documentation): the `else` branch, in the memory
with an identifier drawn (`Mem.bumpAmb`). -/
theorem reach_iteZeroPtr (hIK : IKeep I K) (ht : t.ty = .pointer q₀) (hvol : t.quals.volatile = false)
    (hd : declVol ⟨L, a⟩ r = false) {al : Nat} (ha : accessOf L.target (L.enums a.unit) t = some (.ptr, al))
    {b : BlockId} (hb : refBlock ⟨L, a⟩ r = some b) (hz : cellValAt m b 0 8 false al = some 0) (hp : AddrPos m)
    {s₁ s₂ : Stmt}
    (hI : I (.stmt (.ite (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc) s₁ s₂) k a stk m, log))
    (h : I (.stmt s₂ k a stk m.bumpAmb, log) → Reach (openLTS L E) I W Q (.stmt s₂ k a stk m.bumpAmb, log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.ite (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc) s₁ s₂) k a stk m, log) := by
  refine Only.reachSame hIK ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI fun hI₀ => ?_
  refine Only.reachSame hIK (only_vsrc notAsm_ite) rfl rfl hI₀ fun hI₁ => ?_
  refine Only.reachSame hIK (only_zvar ht hb notAsm_ite) rfl rfl hI₁ fun hI₂ => ?_
  have hstep : Step L E log
      (.expr (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.loc (.blk b 0 .whole) []]) (.ite s₁ s₂)
        k a stk m) none (.expr (.val (.ptr (.addr 0)) _) (.ite s₁ s₂) k a stk m.bumpAmb) :=
    .exprStep (not_exprConflict_one not_exprConflict_loc) (by unfold PlugRed; exact .here) (red_zload hvol ha hz hp)
  refine .step hI₂ (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS])
    (by simp [openLTS]) ⟨none, (_, log), hstep, by simp⟩ ?_
  rintro l' ⟨s', lg⟩ ⟨hs, hlg⟩
  obtain ⟨rfl, fp, rfl⟩ := step_zload ht hvol hd ha hz hp notAsm_ite hs
  simp only [Option.toList_none, List.append_nil] at hlg; subst hlg
  have hkm : Kept K m m.bumpAmb :=
    ⟨fun b blk' hb => .inr ⟨blk', hb, rfl, fun _ => rfl⟩, fun b blk hb => ⟨blk, hb⟩, Nat.le_refl _⟩
  have hI₃ := hIK.of_kept (s' := .expr (.val (.ptr (.addr 0)) fp) (.ite s₁ s₂) k a stk m.bumpAmb) rfl hI₂ rfl hkm
  exact Only.reachSame hIK (only_iteVal (truth_null _)) rfl rfl hI₃ h

/-- **`if (p) t else e` over the heap mode's frame**, `p` a non-volatile
object or `void` pointer variable (the `.ptr` chunk) holding the integer
0 (`reach_iteZeroPtr`): the
`else` branch, the frame holding over the same entry memory
(`FrB.bumpAmb`). -/
theorem reach_vcg_iteZeroPtr {m₀ : Mem} {S : List Scope} (hIK : IKeep I K) (hF : FrB true L m₀ a S m)
    (ht : t.ty = .pointer q₀) (hvol : t.quals.volatile = false)
    (hd : declVol ⟨L, a⟩ r = false) {al : Nat} (ha : accessOf L.target (L.enums a.unit) t = some (.ptr, al))
    {b : BlockId} (hb : refBlock ⟨L, a⟩ r = some b) (hz : cellValAt m b 0 8 false al = some 0) {s₁ s₂ : Stmt}
    (hI : I (.stmt (.ite (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc) s₁ s₂) k a stk m, log))
    (h : FrB true L m₀ a S m.bumpAmb → I (.stmt s₂ k a stk m.bumpAmb, log) →
      Reach (openLTS L E) I W Q (.stmt s₂ k a stk m.bumpAmb, log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.ite (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc) s₁ s₂) k a stk m, log) :=
  reach_iteZeroPtr hIK ht hvol hd ha hb hz hF.base.ok.addrPos hI (h hF.bumpAmb)

end

end VerifiedCC.Logic.VCG
