/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Examples.CallFacts
import TrackerTheorems.VCG.CallRec

/-!
# The call example, proved

The functions of `TrackerTheorems/VCG/Examples/CallProgram.lean`, each
against a pure model, by the call rules of `TrackerTheorems/VCG/Call*.lean`:

* `sq` returns `x * x` (`sqSpec`);
* `both` calls `sq` directly and through the function pointer `tbl.f`
  (`*tbl.f`, read from the structure `tbl` whose field holds `sq`'s
  pointer, `TblAt`), and returns `a * a + a * a` (`bothSpec`);
* `sum`, recursive, returns `tri n`, `0` for `n ≤ 0` and
  `1 + 2 + ⋯ + n` otherwise (`sumSpec`, by `SilentSpec.rec` on `n`;
  `two_tri`: `2 * tri n = n * (n + 1)` for `n ≥ 0`), and `sum_to`
  returns what `sum` does (`sumToSpec`).

The link is any whose unit `u` is `program`, with the target, type
compatibility and symbol-resolution facts `ExLink` packages.
-/

namespace VerifiedCC.Logic.VCG.Examples.CallEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **The link**: x86-64, unit `u` defining the four functions, of which
`sq`'s, `sum`'s and `tbl`'s names resolve to the blocks `bsq`, `bsum` and
`btbl`, `int (int)` compatible with itself, and `int` with itself (what a
call checks), the unit's composite table `program`'s and its globals
`program`'s. -/
structure ExLink (L : Linked) (u bsq bsum btbl : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  defn : ∀ s ∈ fns, L.funDefIn u s = some (declOf s, bodyOf s)
  compat : L.CompatTy u u (.function iFty) (.function iFty)
  argCompat : L.CompatTy u u (.int .int) (.int .int)
  resolveSq : L.resolve u "sq" = some bsq
  resolveSum : L.resolve u "sum" = some bsum
  resolveTbl : L.resolve u "tbl" = some btbl
  comps : L.comps u = program.composites
  unit : L.units[u]? = some program

section
variable {L : Linked} {u bsq bsum btbl : Nat} (hL : ExLink L u bsq bsum btbl)
include hL

/-- What a call of the unit's `s` from the unit checks of it. -/
theorem callee {s : String} (hs : s ∈ fns) (hn : ¬ L.NoreturnFn (declOf s)) :
    Callee L u u s (declOf s) (bodyOf s) iFty where
  defn := hL.defn s hs
  variadic := decl_variadic hs
  compat := by rw [decl_type hs]; exact hL.compat
  vol := body_hasVolParam hs
  retMem := by rw [decl_type hs]; rfl
  noreturn := hn
end

/-! ### `sq` -/

/-- `sq`'s precondition: one `int` argument whose square is an `int`. -/
def SqPre (args : List Val) (_ : Mem) : Prop := ∃ x : Int, args = [.int x] ∧ -2 ^ 31 ≤ x ∧ x < 2 ^ 31 ∧ x * x < 2 ^ 31

/-- `sq`'s postcondition: it returns the square, keeping the caller's
memory. -/
def SqPost (args : List Val) (m : Mem) (r : Val) (M : Mem) : Prop :=
  ∃ x : Int, args = [.int x] ∧ r = .int (x * x) ∧ Keeps m M

theorem sq_nonneg' (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem sqSpec {L : Linked} {E : EnvSpec} {u : Nat} (hT : L.target = Target.x86_64_linux) :
    SilentSpec L E u sqD sqB SqPre SqPost := by
  intro log Q m stk args hm ⟨x, hx, h0, h1, h2⟩ hk
  subst hx
  have hs : "sq" ∈ fns := by simp [fns]
  have hf := args_fit hT hs h0 h1
  have hc := entry_cell (u := u) hT hs h0 h1 m
  obtain ⟨l₁, l₂, l₃, l₄, l, hb⟩ := sq_body
  unfold entryState
  rw [hb, body_size hs, sq_names]
  have hx : pureVal ⟨L, bindFrom (Act.start u sqD sqB) ["x"] m.next⟩
      (pushArgs (L.declTy u) m sqB.params.toList [.int x]) (rdI "x" l₁ l₂) = some x :=
    pv_rdI hT (by simp [bindFrom, Act.bind]) (by rfl) hc l₁ l₂
  have hx' : pureVal ⟨L, bindFrom (Act.start u sqD sqB) ["x"] m.next⟩
      (pushArgs (L.declTy u) m sqB.params.toList [.int x]) (rdI "x" l₃ l₄) = some x :=
    pv_rdI hT (by simp [bindFrom, Act.bind]) (by rfl) hc l₃ l₄
  refine exec_block_nil (exec_nullSeq (exec_ret
    (pv_arI hT hx hx' rfl rfl (intArith_mul_signed (by have := sq_nonneg' x; simp only [FitsSigned]; omega)) l) ?_))
  have hp := pushArgs_pushed (dt := L.declTy u) hf m
  obtain ⟨hK, hok⟩ := frame_end hm hp (Keeps.refl (hm.pushArgs hf).fresh) (hm.pushArgs hf)
  refine hk _ _ _ _ (by simp [bindFrom, Act.bind]; rfl) (by simp [bindFrom, Act.bind]; rfl) ?_ ⟨x, rfl, rfl, ?_⟩ <;>
    simpa [Cont.scopes] using ‹_›


/-! ### `both` -/

/-- `both`'s precondition: one `int` argument `x` with `x * x + x * x` an
`int`, `sq`'s block `bsq` the function, and `tbl` at `btbl` holding the
pointer to it. -/
def BothPre (u : Nat) (bsq btbl : BlockId) (args : List Val) (m : Mem) : Prop :=
  ∃ x : Int, args = [.int x] ∧ -2 ^ 31 ≤ x ∧ x < 2 ^ 31 ∧ x * x + x * x < 2 ^ 31 ∧ FnBlock m bsq u "sq" ∧
    TblAt m btbl bsq

/-- `both`'s postcondition: it returns `x * x + x * x`, keeping the
caller's memory. -/
def BothPost (args : List Val) (m : Mem) (r : Val) (M : Mem) : Prop :=
  ∃ x : Int, args = [.int x] ∧ r = .int (x * x + x * x) ∧ Keeps m M

section
variable {L : Linked} {u bsq bsum btbl : Nat} (hL : ExLink L u bsq bsum btbl)
include hL

theorem bothSpec {E : EnvSpec} : SilentSpec L E u bothD bothB (BothPre u bsq btbl) BothPost := by
  intro log Q m stk args hm ⟨x, hx, h0, h1, h2, hfn, htb⟩ hk
  subst hx
  have hT := hL.target
  have hsq0 : 0 ≤ x * x := sq_nonneg' x
  have hsqB : x * x < 2 ^ 31 := by generalize x * x = y at *; omega
  have hs : "both" ∈ fns := by simp [fns]
  have hsS : "sq" ∈ fns := by simp [fns]
  have hf := args_fit hT hs h0 h1
  have hc := entry_cell (u := u) hT hs h0 h1 m
  obtain ⟨ls, sb, hb⟩ := both_body
  unfold entryState
  rw [hb, body_size hs, both_names]
  have hok1 : MemOK (pushArgs (L.declTy u) m bothB.params.toList [.int x]) := hm.pushArgs hf
  have hp1 : Pushed m (pushArgs (L.declTy u) m bothB.params.toList [.int x]) 1 := pushArgs_pushed (dt := L.declTy u) hf m
  have hn1 : (pushArgs (L.declTy u) m bothB.params.toList [.int x]).next = m.next + 1 := pushArgs_next hf m
  generalize pushArgs (L.declTy u) m bothB.params.toList [.int x] = M1 at hok1 hp1 hn1 hc
  have hA : (bindFrom (Act.start u bothD bothB) ["a"] m.next).body = bodyOf "both" := rfl
  obtain ⟨lvA, hlvA, hiA⟩ := lv_int hA (.inl ⟨rfl, .inl rfl⟩)
  obtain ⟨lvS, hlvS, hiS⟩ := lv_int hA (.inl ⟨rfl, .inr (.inl rfl)⟩)
  obtain ⟨lvT, hlvT, hiT⟩ := lv_int hA (.inl ⟨rfl, .inr (.inr rfl)⟩)
  rw [← hT] at hiA hiS hiT
  obtain ⟨M2, hal, hp2, hc2, hok2⟩ := allocLocals_memOK (L := L) (xs := ["s", "t"])
    (a := bindFrom (Act.start u bothD bothB) ["a"] m.next)
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨lvS, 4, 4, hlvS, hiS.obj.local _ _⟩
      · exact ⟨lvT, 4, 4, hlvT, hiT.obj.local _ _⟩) hok1
  refine exec_block (xs := #["s", "t"]) hal ?_
  -- The frame: `a` at `m.next`, `s` and `t` after it.
  have hmn : ∀ b, m.blocks b ≠ none → b < m.next := fun b hb =>
    Nat.lt_of_not_le fun h => hb (hm.fresh b h)
  have hold : ∀ b, b < m.next → M2.blocks b = m.blocks b := fun b hb => by
    rw [hp2.old b (by rw [hn1]; bomega), hp1.old b hb]
  have hsq : bsq < m.next := by obtain ⟨blk, h, -⟩ := hfn; exact hmn _ (by simp [h])
  have htbl : btbl < m.next := by obtain ⟨blk, h, -⟩ := htb; exact hmn _ (by simp [h])
  have hcA : cellVal M2 m.next 4 true 4 = some x := (cellVal_of_blocks (hp2.old _ (by rw [hn1]; bomega)) _ _ _).trans hc
  have hcS : CellAt M2 M1.next 4 4 := by simpa using hc2 0 (by decide) hlvS (hiS.obj.local _ _)
  have hcT : CellAt M2 (M1.next + 1) 4 4 := by simpa using hc2 1 (by decide) hlvT (hiT.obj.local _ _)
  have hn2 : M2.next = M1.next + 2 := hp2.next
  generalize hA2 : bindFrom (bindFrom (Act.start u bothD bothB) ["a"] m.next) ["s", "t"] M1.next = A2
  have hA2u : A2.unit = u := by rw [← hA2]; rfl
  have hA2a : A2.locals "a" = some m.next := by rw [← hA2]; simp [bindFrom, Act.bind]
  have hA2s : A2.locals "s" = some M1.next := by rw [← hA2]; simp [bindFrom, Act.bind]
  have hA2t : A2.locals "t" = some (M1.next + 1) := by rw [← hA2]; simp [bindFrom, Act.bind]
  have hA2lv : ∀ y, A2.localVar y = (bindFrom (Act.start u bothD bothB) ["a"] m.next).localVar y := by
    intro y; rw [← hA2]; rfl
  have hdA := declVol_of_int (L := L) (A := A2) ((hA2lv _).trans hlvA) hiA
  have hpa : ∀ M : Mem, cellVal M m.next 4 true 4 = some x →
      argVals ⟨L, A2⟩ M (#[rdI "a" ls[2]! ls[3]!] : Array Ast.Expr).toList = some [.int x] := by
    intro M hM
    simp only [argVals, argVal_of_pureVal (pv_rdI hT hA2a hdA hM _ _)]
  have hcallee : Callee L A2.unit u "sq" sqD sqB iFty := by
    rw [hA2u]; exact callee hL hsS (decl_noreturn (.inl rfl) L)
  have hagree : ArgsAgree L A2.unit u sqB sqD iFty #[rdI "a" ls[2]! ls[3]!] [.int x] := by
    show ArgsOK _ _ _ _ _ (sqB.params.toList.map (·.incoming.ty.nonAtomic)) _
    rw [body_incoming hsS, hA2u]; exact .cons (.inl hL.argCompat) .nil
  have hpass : ∀ v ∈ [Val.int x], ∀ M, Passable M v := by
    intro v hv M; simp only [List.mem_singleton] at hv; subst hv; exact (ScalarVal.int x).passable _
  refine exec_nullSeq (exec_initCallG (sqSpec hT) (f := decG "sq" ls[0]! ls[1]!) (bg := bsq)
    ⟨hcallee, args_fit hT hsS h0 h1, hagree, hok2, fnBlock_of_blocks hfn (hold _ hsq), fun v hv => hpass v hv _⟩
    ⟨x, rfl, h0, h1, hsqB⟩ (fun w M h => by obtain ⟨y, -, hw, -⟩ := h; exact ⟨_, hw⟩)
    (FnG.src_var (by simp only [refBlock, hA2u]; exact hL.resolveSq)) (hpa _ hcA)
    hA2s ((hA2lv _).trans hlvS) hiS.not_comp (hiS.no_bf _ _) (by rw [hA2u]; exact hiS.access _) hiS.not_vol
    (fun w M h => by obtain ⟨y, -, -, hK⟩ := h; exact (cellAt_of_blocks hcS (hK.old _ (by rw [hn2]; bomega))).readAt) ?_)
  intro z M ⟨y, hy, hz, hK⟩ hokM
  simp only [List.cons.injEq, Val.int.injEq, and_true] at hy; subst hy
  simp only [Val.int.injEq] at hz; subst hz
  -- `int t = (*tbl.f)(a);`
  have hsN : M1.next < M2.next := by rw [hn2]; bomega
  have hMs : M.blocks M1.next = M2.blocks M1.next := hK.old _ hsN
  have hM3 : ∀ b, b < M1.next → (storeMem M M1.next 4 (x * x)).blocks b = M2.blocks b := fun b hb => by
    rw [storeMem_blocks_ne (by bomega), hK.old _ (by bomega)]
  have hok3 : MemOK (storeMem M M1.next 4 (x * x)) :=
    hokM.storeMem (unshared_of_pushed hp2 (Nat.le_refl _) (by simp) hMs) _ _
  have hcT3 : CellAt (storeMem M M1.next 4 (x * x)) (M1.next + 1) 4 4 :=
    cellAt_storeMem_ne (by bomega) (cellAt_of_blocks hcT (hK.old _ (by rw [hn2]; bomega)))
  have hcA3 : cellVal (storeMem M M1.next 4 (x * x)) m.next 4 true 4 = some x :=
    (cellVal_of_blocks (hM3 _ (by rw [hn1]; bomega)) _ _ _).trans hcA
  have htb3 : TblAt (storeMem M M1.next 4 (x * x)) btbl bsq :=
    htb.of_blocks ((hM3 _ (by rw [hn1]; bomega)).trans (hold _ htbl))
  refine exec_nullSeq (exec_initCallG (sqSpec hT) (f := decTbl sb (ls.drop 5)) (bg := bsq)
    ⟨hcallee, args_fit hT hsS h0 h1, hagree, hok3,
      fnBlock_of_blocks hfn ((hM3 _ (by rw [hn1]; bomega)).trans (hold _ hsq)), fun v hv => hpass v hv _⟩
    ⟨x, rfl, h0, h1, hsqB⟩ (fun w M h => by obtain ⟨y, -, hw, -⟩ := h; exact ⟨_, hw⟩)
    (FnG.src_deref (pv_tblF hT (by rw [hA2u]; exact hL.unit) (by rw [hA2u]; exact hL.comps)
      (by rw [hA2u]; exact hL.resolveTbl) htb3 _)) (hpa _ hcA3)
    hA2t ((hA2lv _).trans hlvT) hiT.not_comp (hiT.no_bf _ _) (by rw [hA2u]; exact hiT.access _) hiT.not_vol
    (fun w M h => by
      obtain ⟨y, -, -, hK2⟩ := h
      exact (cellAt_of_blocks hcT3 (hK2.old _ (by
        rw [storeMem_next]; exact Nat.lt_of_lt_of_le (show M1.next + 1 < M2.next by rw [hn2]; bomega) hK.next_le))).readAt) ?_)
  intro z' M' ⟨y, hy, hz, hK'⟩ hokM'
  simp only [List.cons.injEq, Val.int.injEq, and_true] at hy; subst hy
  simp only [Val.int.injEq] at hz; subst hz
  -- `return s + t;`
  have htN : M1.next + 1 < (storeMem M M1.next 4 (x * x)).next := by
    rw [storeMem_next]; exact Nat.lt_of_lt_of_le (show M1.next + 1 < M2.next by rw [hn2]; bomega) hK.next_le
  have hsN3 : M1.next < (storeMem M M1.next 4 (x * x)).next := Nat.lt_of_succ_lt htN
  have hcS5 : cellVal (storeMem M' (M1.next + 1) 4 (x * x)) M1.next 4 true 4 = some (x * x) := by
    rw [cellVal_storeMem_ne (by bomega), cellVal_of_blocks (hK'.old _ hsN3),
      cellVal_storeMem' (cellAt_of_blocks hcS hMs), hiS.wrap (by simp only [Fits, ↓reduceIte]; omega)]
  have hcT5 : cellVal (storeMem M' (M1.next + 1) 4 (x * x)) (M1.next + 1) 4 true 4 = some (x * x) := by
    rw [cellVal_storeMem' (cellAt_of_blocks hcT3 (hK'.old _ htN)),
      hiT.wrap (by simp only [Fits, ↓reduceIte]; omega)]
  have hdS := declVol_of_int (L := L) (A := A2) ((hA2lv _).trans hlvS) hiS
  have hdT := declVol_of_int (L := L) (A := A2) ((hA2lv _).trans hlvT) hiT
  refine exec_nullSeq (exec_ret (pv_arI hT (pv_rdI hT hA2s hdS hcS5 _ _) (pv_rdI hT hA2t hdT hcT5 _ _) rfl rfl
    (intArith_add_signed (by simp only [FitsSigned]; generalize x * x = y at *; omega)) _) ?_)
  -- The frame's blocks die.
  have hl : Pushed M1 (storeMem (storeMem M2 M1.next 4 (x * x)) (M1.next + 1) 4 (x * x)) 2 :=
    (hp2.store (Nat.le_refl _) 4 (x * x)).store (by bomega) 4 (x * x)
  have hKs : Keeps (storeMem (storeMem M2 M1.next 4 (x * x)) (M1.next + 1) 4 (x * x))
      (storeMem M' (M1.next + 1) 4 (x * x)) :=
    ((hK.storeMem hsN 4 (x * x)).trans hK').storeMem (by rw [storeMem_next, hn2]; bomega) 4 (x * x)
  have hKf := Keeps.frame hm.fresh hok1.fresh hp1 hl hKs
  have hok5 : MemOK (storeMem M' (M1.next + 1) 4 (x * x)) :=
    hokM'.storeMem (unshared_of_pushed hp2 (by bomega) (by simp)
      ((hK'.old _ htN).trans ((storeMem_blocks_ne (by bomega)).trans (hK.old _ (by rw [hn2]; bomega))))) _ _
  obtain ⟨pl, hcons⟩ := hok5.minv.consistent
  have hC := Keeps.frame_consistent hok1.fresh hp1 hl hKs hcons
  have hsc : ∀ M'' : Mem, M''.freeAll (Cont.seq [] (.endBlock (List.range' M1.next ["s", "t"].length)
      (.endBlock (List.range' m.next 1) .stop))).scopes =
      (M''.freeAll (List.range' M1.next 2)).freeAll (List.range' m.next 1) := fun M'' => by
    simp only [Cont.scopes, List.append_nil, freeAll_append, List.length_cons, List.length_nil]
  refine hk _ _ A2 _ (by rw [← hA2]; rfl) (by rw [← hA2]; rfl) ?_ ⟨x, rfl, rfl, ?_⟩
  · rw [hsc]; exact hm.keeps hKf ⟨_, hC⟩
  · rw [hsc]; exact hKf
end

/-! ### `sum` and `sum_to` -/

/-- `0 + 1 + ⋯ + k`. -/
def triN : Nat → Int
  | 0 => 0
  | k + 1 => (k + 1 : Nat) + triN k

theorem triN_nonneg : ∀ k, 0 ≤ triN k
  | 0 => by simp [triN]
  | k + 1 => by have := triN_nonneg k; simp only [triN]; omega

theorem triN_le : ∀ k, k ≤ 1000 → triN k ≤ 1000 * k
  | 0, _ => by simp [triN]
  | k + 1, h => by have := triN_le k (by omega); simp only [triN]; omega

/-- **`sum`'s model**: `0` for `n ≤ 0`, else `1 + 2 + ⋯ + n`. -/
def tri (n : Int) : Int := if n ≤ 0 then 0 else triN n.toNat

/-- **Gauss**: `2 * (1 + ⋯ + k) = k * (k + 1)`. -/
theorem two_triN : ∀ k : Nat, 2 * triN k = (k : Int) * (k + 1)
  | 0 => by simp [triN]
  | k + 1 => by
    simp only [triN, Int.mul_add, two_triN k]
    push_cast
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega

/-- **`sum`'s model in closed form**: `2 * tri n = n * (n + 1)` for
`n ≥ 0` (`two_triN`). -/
theorem two_tri {n : Int} (h : 0 ≤ n) : 2 * tri n = n * (n + 1) := by
  unfold tri; split
  · have : n = 0 := by omega
    subst this; rfl
  · rw [two_triN]; congr 1 <;> omega

theorem tri_step {n : Int} (h : 0 < n) : tri n = n + tri (n - 1) := by
  unfold tri
  rw [if_neg (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k : Nat, n = (k + 1 : Nat) := ⟨(n - 1).toNat, by omega⟩
  by_cases hk : k = 0
  · subst hk; simp [triN]
  · rw [if_neg (by omega), show ((k + 1 : Nat) : Int).toNat = k + 1 by omega,
      show (((k + 1 : Nat) : Int) - 1).toNat = k by omega]
    rfl

/-- `sum`'s precondition: one `int` argument `n`, at most 1000, and
`sum`'s block `bsum` the function. -/
def SumPre (u : Nat) (bsum : BlockId) (args : List Val) (m : Mem) : Prop :=
  ∃ n : Int, args = [.int n] ∧ -2 ^ 31 ≤ n ∧ n ≤ 1000 ∧ FnBlock m bsum u "sum"

/-- `sum`'s postcondition: it returns `tri n`, keeping the caller's memory. -/
def SumPost (args : List Val) (m : Mem) (r : Val) (M : Mem) : Prop :=
  ∃ n : Int, args = [.int n] ∧ r = .int (tri n) ∧ Keeps m M

/-- The measure of `sum`'s recursion: `n.toNat` for the single integer
argument `n` (so `0` for `n ≤ 0`), and `0` for any other list. -/
def sumμ : List Val → Nat
  | [.int n] => n.toNat
  | _ => 0

theorem tri_bound {n : Int} (h : n ≤ 1000) : 0 ≤ tri n ∧ tri n ≤ 1000000 := by
  unfold tri; split
  · omega
  · have := triN_le n.toNat (by omega); have := triN_nonneg n.toNat; omega

section
variable {L : Linked} {u bsq bsum btbl : Nat} (hL : ExLink L u bsq bsum btbl)
include hL

theorem sumSpec {E : EnvSpec} : SilentSpec L E u sumD sumB (SumPre u bsum) SumPost := by
  refine SilentSpec.rec (ι := Unit) (u := fun _ => u) (d := fun _ => sumD) (b := fun _ => sumB)
    (Pre := fun _ => SumPre u bsum) (Post := fun _ => SumPost) (fun _ args _ => sumμ args) ?_ ()
  intro _ N ih log Q m stk args hm ⟨⟨x, hx, h0, h1, hfn⟩, hμ⟩ hk
  subst hx
  simp only [sumμ] at hμ
  have hT := hL.target
  have hs : "sum" ∈ fns := by simp [fns]
  have hx1 : x < 2 ^ 31 := by omega
  have hf := args_fit hT hs h0 hx1
  have hc := entry_cell (u := u) hT hs h0 hx1 m
  obtain ⟨ls, hb⟩ := sum_body
  unfold entryState
  rw [hb, body_size hs, sum_names]
  have hok1 : MemOK (pushArgs (L.declTy u) m sumB.params.toList [.int x]) := hm.pushArgs hf
  have hp1 : Pushed m (pushArgs (L.declTy u) m sumB.params.toList [.int x]) 1 := pushArgs_pushed (dt := L.declTy u) hf m
  have hn1 : (pushArgs (L.declTy u) m sumB.params.toList [.int x]).next = m.next + 1 := pushArgs_next hf m
  generalize pushArgs (L.declTy u) m sumB.params.toList [.int x] = M1 at hok1 hp1 hn1 hc
  have hA : (bindFrom (Act.start u sumD sumB) ["n"] m.next).body = bodyOf "sum" := rfl
  obtain ⟨lvN, hlvN, hiN⟩ := lv_int hA (.inr ⟨rfl, .inl rfl⟩)
  obtain ⟨lvR, hlvR, hiR⟩ := lv_int hA (.inr ⟨rfl, .inr rfl⟩)
  rw [← hT] at hiN hiR
  obtain ⟨M2, hal, hp2, hc2, hok2⟩ := allocLocals_memOK (L := L) (xs := ["r"])
    (a := bindFrom (Act.start u sumD sumB) ["n"] m.next)
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy; exact ⟨lvR, 4, 4, hlvR, hiR.obj.local _ _⟩) hok1
  refine exec_block (xs := #["r"]) hal ?_
  have hmn : ∀ b, m.blocks b ≠ none → b < m.next := fun b hb =>
    Nat.lt_of_not_le fun h => hb (hm.fresh b h)
  have hold : ∀ b, b < m.next → M2.blocks b = m.blocks b := fun b hb => by
    rw [hp2.old b (by rw [hn1]; bomega), hp1.old b hb]
  have hsum : bsum < m.next := by obtain ⟨blk, h, -⟩ := hfn; exact hmn _ (by simp [h])
  have hcN : cellVal M2 m.next 4 true 4 = some x := (cellVal_of_blocks (hp2.old _ (by rw [hn1]; bomega)) _ _ _).trans hc
  have hcR : CellAt M2 M1.next 4 4 := by simpa using hc2 0 (by decide) hlvR (hiR.obj.local _ _)
  have hn2 : M2.next = M1.next + 1 := hp2.next
  generalize hA2 : bindFrom (bindFrom (Act.start u sumD sumB) ["n"] m.next) ["r"] M1.next = A2
  have hA2u : A2.unit = u := by rw [← hA2]; rfl
  have hA2n : A2.locals "n" = some m.next := by rw [← hA2]; simp [bindFrom, Act.bind]
  have hA2r : A2.locals "r" = some M1.next := by rw [← hA2]; simp [bindFrom, Act.bind]
  have hA2lv : ∀ y, A2.localVar y = (bindFrom (Act.start u sumD sumB) ["n"] m.next).localVar y := by
    intro y; rw [← hA2]; rfl
  have hdN := declVol_of_int (L := L) (A := A2) ((hA2lv _).trans hlvN) hiN
  have hdR := declVol_of_int (L := L) (A := A2) ((hA2lv _).trans hlvR) hiR
  -- The frame's end, from a memory the frame's stores and calls left.
  have hsc : ∀ (M'' : Mem) (rest : List Stmt), M''.freeAll (Cont.seq rest (.endBlock (List.range' M1.next ["r"].length)
      (.endBlock (List.range' m.next 1) .stop))).scopes =
      (M''.freeAll (List.range' M1.next 1)).freeAll (List.range' m.next 1) := fun M'' _ => by
    simp only [Cont.scopes, List.append_nil, freeAll_append, List.length_cons, List.length_nil]
  have hend : ∀ (Ms M5 : Mem) (rest : List Stmt) (r : Int), Pushed M1 Ms 1 → Keeps Ms M5 → MemOK M5 → r = tri x →
      Exec L E log Q (.ret (.int r) (Cont.seq rest (.endBlock (List.range' M1.next ["r"].length)
        (.endBlock (List.range' m.next 1) .stop))) A2 stk M5) := by
    intro Ms M5 rest r hl hKs hok5 hr
    have hKf := Keeps.frame hm.fresh hok1.fresh hp1 hl hKs
    obtain ⟨pl, hcons⟩ := hok5.minv.consistent
    have hC := Keeps.frame_consistent hok1.fresh hp1 hl hKs hcons
    refine hk _ _ A2 _ (by rw [← hA2]; rfl) (by rw [← hA2]; rfl) ?_ ⟨x, rfl, by rw [hr], ?_⟩
    · rw [hsc]; exact hm.keeps hKf ⟨_, hC⟩
    · rw [hsc]; exact hKf
  -- `if (n <= 0) return 0;`
  refine exec_nullSeq (exec_ite (pv_cmpI (o := .le) (pv_rdI hT hA2n hdN hcN _ _) (pv_cI 0 _) rfl rfl _) ?_ ?_)
  · intro hne
    have hle : x ≤ 0 := by by_cases h : x ≤ 0 <;> simp_all [cmpNum]
    refine exec_ret (pv_cI 0 _) (hend M2 M2 _ 0 hp2 (Keeps.refl hok2.fresh) hok2 ?_)
    simp [tri, hle]
  intro heq
  have hpos : 0 < x := by by_cases h : x ≤ 0 <;> simp_all [cmpNum]
  -- `int r = sum(n - 1);`
  have hsS : "sum" ∈ fns := hs
  have hcallee : Callee L A2.unit u "sum" sumD sumB iFty := by
    rw [hA2u]; exact callee hL hsS (decl_noreturn (.inr rfl) L)
  have hsub : pureVal ⟨L, A2⟩ M2 (arI .sub (rdI "n" ls[7]! ls[8]!) (cI 1 ls[9]!) ls[10]!) = some (x - 1) :=
    pv_arI hT (pv_rdI hT hA2n hdN hcN _ _) (pv_cI 1 _) rfl rfl
      (intArith_sub_signed (by simp only [FitsSigned]; omega)) _
  have hagree : ArgsAgree L A2.unit u sumB sumD iFty #[arI .sub (rdI "n" ls[7]! ls[8]!) (cI 1 ls[9]!) ls[10]!]
      [.int (x - 1)] := by
    show ArgsOK _ _ _ _ _ (sumB.params.toList.map (·.incoming.ty.nonAtomic)) _
    rw [body_incoming hsS, hA2u]; exact .cons (.inl hL.argCompat) .nil
  refine exec_nullSeq (exec_initCallG (ih ()) (f := decG "sum" ls[5]! ls[6]!) (bg := bsum)
    ⟨hcallee, args_fit hT hsS (by omega) (by omega), hagree, hok2, fnBlock_of_blocks hfn (hold _ hsum),
      fun v hv => by simp only [List.mem_singleton] at hv; subst hv; exact (ScalarVal.int _).passable _⟩
    ⟨⟨x - 1, rfl, by omega, by omega, fnBlock_of_blocks hfn (hold _ hsum)⟩, by simp only [sumμ]; omega⟩
    (fun w M h => by obtain ⟨y, -, hw, -⟩ := h; exact ⟨_, hw⟩)
    (FnG.src_var (by simp only [refBlock, hA2u]; exact hL.resolveSum))
    (by simp only [argVals, argVal_of_pureVal hsub])
    hA2r ((hA2lv _).trans hlvR) hiR.not_comp (hiR.no_bf _ _) (by rw [hA2u]; exact hiR.access _) hiR.not_vol
    (fun w M h => by
      obtain ⟨y, -, -, hK⟩ := h
      exact (cellAt_of_blocks hcR (hK.old _ (by rw [hn2]; bomega))).readAt) ?_)
  intro z M ⟨y, hy, hz, hK⟩ hokM
  simp only [List.cons.injEq, Val.int.injEq, and_true] at hy; subst hy
  simp only [Val.int.injEq] at hz; subst hz
  -- `return n + r;`
  have hrN : M1.next < M2.next := by rw [hn2]; bomega
  have hMr : M.blocks M1.next = M2.blocks M1.next := hK.old _ hrN
  have hb3 := tri_bound (n := x - 1) (by omega)
  have hcN3 : cellVal (storeMem M M1.next 4 (tri (x - 1))) m.next 4 true 4 = some x := by
    rw [cellVal_storeMem_ne (by bomega), cellVal_of_blocks (hK.old _ (by rw [hn2, hn1]; bomega))]; exact hcN
  have hcR3 : cellVal (storeMem M M1.next 4 (tri (x - 1))) M1.next 4 true 4 = some (tri (x - 1)) := by
    rw [cellVal_storeMem' (cellAt_of_blocks hcR hMr), hiR.wrap (by simp only [Fits, ↓reduceIte]; omega)]
  have hstep := tri_step hpos
  refine exec_nullSeq (exec_ret (pv_arI hT (pv_rdI hT hA2n hdN hcN3 _ _) (pv_rdI hT hA2r hdR hcR3 _ _) rfl rfl
    (intArith_add_signed (by simp only [FitsSigned]; have := tri_bound (n := x) (by omega); omega)) _) ?_)
  refine hend (storeMem M2 M1.next 4 (tri (x - 1))) _ _ _ (hp2.store (Nat.le_refl _) _ _)
    (hK.storeMem hrN _ _) (hokM.storeMem (unshared_of_pushed hp2 (Nat.le_refl _) (by simp) hMr) _ _) hstep.symm
end

section
variable {L : Linked} {u bsq bsum btbl : Nat} (hL : ExLink L u bsq bsum btbl)
include hL

theorem sumToSpec {E : EnvSpec} : SilentSpec L E u sumToD sumToB (SumPre u bsum) SumPost := by
  intro log Q m stk args hm ⟨x, hx, h0, h1, hfn⟩ hk
  subst hx
  have hT := hL.target
  have hs : "sum_to" ∈ fns := by simp [fns]
  have hsS : "sum" ∈ fns := by simp [fns]
  have hx1 : x < 2 ^ 31 := by omega
  have hf := args_fit hT hs h0 hx1
  have hc := entry_cell (u := u) hT hs h0 hx1 m
  obtain ⟨ls, hb⟩ := sumTo_body
  unfold entryState
  rw [hb, body_size hs, sumTo_names]
  have hok1 : MemOK (pushArgs (L.declTy u) m sumToB.params.toList [.int x]) := hm.pushArgs hf
  have hp1 : Pushed m (pushArgs (L.declTy u) m sumToB.params.toList [.int x]) 1 :=
    pushArgs_pushed (dt := L.declTy u) hf m
  have hn1 : (pushArgs (L.declTy u) m sumToB.params.toList [.int x]).next = m.next + 1 := pushArgs_next hf m
  generalize pushArgs (L.declTy u) m sumToB.params.toList [.int x] = M1 at hok1 hp1 hn1 hc
  have hA : (bindFrom (Act.start u sumToD sumToB) ["n"] m.next).body = bodyOf "sum_to" := rfl
  obtain ⟨lvN, hlvN, hiN⟩ : ∃ lv, (bindFrom (Act.start u sumToD sumToB) ["n"] m.next).localVar "n" = some lv ∧
      IntVar Target.x86_64_linux lv 4 true := by
    unfold Act.localVar; rw [hA]; exact ⟨_, rfl, IntVar.x86 rfl rfl (by simp [x86Ints])⟩
  rw [← hT] at hiN
  generalize hA1 : bindFrom (Act.start u sumToD sumToB) ["n"] m.next = A1 at hlvN
  have hA1u : A1.unit = u := by rw [← hA1]; rfl
  have hA1n : A1.locals "n" = some m.next := by rw [← hA1]; simp [bindFrom, Act.bind]
  have hdN := declVol_of_int (L := L) (A := A1) hlvN hiN
  have hmn : ∀ b, m.blocks b ≠ none → b < m.next := fun b hb =>
    Nat.lt_of_not_le fun h => hb (hm.fresh b h)
  have hsum : bsum < m.next := by obtain ⟨blk, h, -⟩ := hfn; exact hmn _ (by simp [h])
  have hagree : ArgsAgree L A1.unit u sumB sumD iFty #[rdI "n" ls[2]! ls[3]!] [.int x] := by
    show ArgsOK _ _ _ _ _ (sumB.params.toList.map (·.incoming.ty.nonAtomic)) _
    rw [body_incoming hsS, hA1u]; exact .cons (.inl hL.argCompat) .nil
  refine exec_block_nil (exec_nullSeq (exec_retCallG (sumSpec hL) (f := decG "sum" ls[0]! ls[1]!) (bg := bsum)
    ⟨by rw [hA1u]; exact callee hL hsS (decl_noreturn (.inr rfl) L), args_fit hT hsS h0 hx1, hagree, hok1,
      fnBlock_of_blocks hfn (hp1.old _ hsum),
      fun v hv => by simp only [List.mem_singleton] at hv; subst hv; exact (ScalarVal.int _).passable _⟩
    ⟨x, rfl, h0, h1, fnBlock_of_blocks hfn (hp1.old _ hsum)⟩
    (fun w M h => by obtain ⟨y, -, hw, -⟩ := h; exact ⟨_, hw⟩)
    (FnG.src_var (by simp only [refBlock, hA1u]; exact hL.resolveSum))
    (by simp only [argVals, argVal_of_pureVal (pv_rdI hT hA1n hdN hc _ _)]) ?_))
  intro z M ⟨y, hy, hz, hK⟩ hokM
  simp only [List.cons.injEq, Val.int.injEq, and_true] at hy; subst hy
  simp only [Val.int.injEq] at hz; subst hz
  obtain ⟨hK', hok'⟩ := frame_end hm hp1 hK hokM
  refine hk _ _ A1 _ (by rw [← hA1]; rfl) (by rw [← hA1]; rfl) ?_ ⟨_, rfl, rfl, ?_⟩ <;> simpa [Cont.scopes] using ‹_›
end

end VerifiedCC.Logic.VCG.Examples.CallEx
