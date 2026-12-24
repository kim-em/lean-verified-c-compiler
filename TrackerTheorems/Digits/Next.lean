/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Digits.Facts
import TrackerTheorems.Logic.Frame
import TrackerTheorems.Logic.Bits

/-!
# `next_digit` returns the last digit of `pending`

    static char next_digit(void) {
      char c = (char)('0' + (int)(pending % 10));
      pending /= 10;
      return c;
    }

From its entry, with `pending`'s cell (block `bP`) holding `p`, every
execution returns `dg p`, the character of `p`'s last decimal digit
(`'0' + p % 10`), silently, in a memory that keeps the caller's with
`p / 10` stored into `pending` (`ndSpec`). With it, a call of
`next_digit` meets the generic interface for a callee that changes the
caller's memory (`ndCallee`, `CalleeSpecR`).
-/

namespace TrackerTheorems.Digits

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The character of `p`'s last decimal digit, `'0' + p % 10`. -/
abbrev dg (p : Nat) : Int := 48 + ((p % 10 : Nat) : Int)

/-- `next_digit`'s activation. -/
abbrev ndAct (u : Nat) : Act := Act.start u ndDecl ndBody

/-- The activation of `next_digit`'s block: `c` in `b`. -/
abbrev ndBAct (u : Nat) (b : BlockId) : Act := bindFrom (ndAct u) ["c"] b

/-- `next_digit`'s local `c`. -/
def ndLV : LocalVar := ((Act.start 0 ndDecl ndBody).localVar "c").get!

/-- **`pending`'s block `bP` holds `p`**: an `unsigned long` cell, in a
block not shared. -/
def PendCell (bP : BlockId) (m : Mem) (p : Nat) : Prop :=
  cellVal m bP 8 false 8 = some (p : Int) ∧ ∃ blk, m.blocks bP = some blk ∧ blk.shared = false

/-! ### Values -/

theorem intTy_tULong : intTy tULong = true := rfl
theorem intTy_tInt : intTy tInt = true := rfl
theorem intTy_tChar : intTy tChar = true := rfl

section
variable {L : Linked} {u : Nat} {a : Act} {m : Mem}

theorem declVol_global (hu : L.units[u]? = some program) (ha : a.unit = u) {s : String}
    (hs : (program.globals.toList.find? (·.symbol == s)).any (·.type.quals.volatile) = false) :
    declVol ⟨L, a⟩ (.global s none) = false := by
  simp only [declVol]
  show (match L.units[a.unit]? with
    | some P => (P.globals.toList.find? (·.symbol == s)).any (·.type.quals.volatile)
    | none => true) = false
  rw [ha, hu]; exact hs

theorem pv_rdG {s : String} {t : QualType} {b : BlockId} {n : Nat} {sg : Bool} {al : Nat} {x : Int}
    (hu : L.units[u]? = some program) (ha : a.unit = u)
    (hs : (program.globals.toList.find? (·.symbol == s)).any (·.type.quals.volatile) = false)
    (hr : L.resolve u s = some b) (ht : intTy t = true) (hacc : accessOf L.target (L.enums a.unit) t = some (.int n sg, al))
    (hc : cellVal m b n sg al = some x) (l₁ l₂ : SrcPos) : pureVal ⟨L, a⟩ m (rdG s t l₁ l₂) = some x := by
  simp only [pureVal]
  rw [readVal_eq ht (declVol_global hu ha hs) (by simp only [refBlock, ha]; exact hr) hacc, hc]

theorem pv_cUL (hT : L.target = Target.x86_64_linux) (k : Int) (h0 : 0 ≤ k) (h1 : k < 2 ^ 31) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, a⟩ m (cUL k l₁ l₂) = some k := by
  simp only [pureVal, intConvKind, intTy_tInt, Ast.Expr.ty, Bool.and_self, ↓reduceIte, Option.map_some]
  show some (convInt L.target .ulong k) = _
  rw [convInt_ulong hT h0 (by omega)]

theorem pv_digE (hT : L.target = Target.x86_64_linux) {bP : BlockId} (hu : L.units[u]? = some program)
    (ha : a.unit = u) (hr : L.resolve u "pending" = some bP) {p : Nat} (hc : cellVal m bP 8 false 8 = some (p : Int))
    (l : List SrcPos) : pureVal ⟨L, a⟩ m (digE l) = some (dg p) := by
  have hrd := pv_rdG (a := a) hu ha (by rfl) hr rfl (access_ulong hT) hc l[1]! l[2]!
  have h10 := pv_cUL (a := a) (m := m) hT 10 (by decide) (by decide) l[3]! l[4]!
  have hrem : pureVal ⟨L, a⟩ m (.mk (.arith .rem (.unsigned 64) (rdG "pending" tULong l[1]! l[2]!)
      (cUL 10 l[3]! l[4]!) false) tULong .rvalue l[5]!) = some ((p : Int) % 10) := by
    rw [pureVal, hrd, h10]
    simp only [intTy_tULong, arithIntOf, Ast.Expr.ty, Bool.and_self, ↓reduceIte]
    exact intArith_rem_unsigned (by decide)
  have hd : ((p : Int) % 10) = ((p % 10 : Nat) : Int) := by omega
  have hlt : p % 10 < 10 := Nat.mod_lt _ (by decide)
  have hcast : pureVal ⟨L, a⟩ m (.mk (.conv .cast (.mk (.arith .rem (.unsigned 64) (rdG "pending" tULong l[1]! l[2]!)
      (cUL 10 l[3]! l[4]!) false) tULong .rvalue l[5]!) true false []) tInt .rvalue l[6]!) =
      some ((p % 10 : Nat) : Int) := by
    rw [pureVal, hrem]
    · simp only [intConvKind, intTy_tULong, Ast.Expr.ty, Bool.and_self, ↓reduceIte, Option.map_some]
      show some (convInt L.target .int _) = _
      rw [hd, convInt_int hT (by omega) (by omega)]
    all_goals (intros; contradiction)
  have hadd : pureVal ⟨L, a⟩ m (.mk (.arith .add (.signed 32) (cI 48 l[0]!)
      (.mk (.conv .cast (.mk (.arith .rem (.unsigned 64) (rdG "pending" tULong l[1]! l[2]!) (cUL 10 l[3]! l[4]!) false)
      tULong .rvalue l[5]!) true false []) tInt .rvalue l[6]!) false) tInt .rvalue l[7]!) = some (dg p) := by
    rw [pureVal, hcast]
    simp only [intTy_tInt, arithIntOf, Ast.Expr.ty, Bool.and_self, ↓reduceIte, pureVal]
    exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩
  rw [digE, pureVal, hadd]
  · simp only [intConvKind, intTy_tInt, Ast.Expr.ty, Bool.and_self, ↓reduceIte, Option.map_some]
    show some (convInt L.target .char _) = _
    rw [convInt_char hT (by unfold dg; omega) (by unfold dg; omega)]
  all_goals (intros; contradiction)
end

theorem ndB_c (u : Nat) (b : BlockId) : (ndBAct u b).locals "c" = some b := by simp [Act.bind, bindFrom]
theorem ndB_lv (u : Nat) (b : BlockId) : (ndBAct u b).localVar "c" = some ndLV := rfl
theorem ndLV_int {L : Linked} (hT : L.target = Target.x86_64_linux) : IntVar L.target ndLV 1 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

/-! ### The body -/

/-- **`next_digit`'s specification** (module documentation): from its
entry, `pending` holding `p`, a silent segment to its return of `dg p`,
the continuation receiving the activation this call returns in (of
which it may use `a'.fn = ndDecl`) and the continuation `k`, and, once
the scopes are freed, `m` with `p / 10` stored into `pending` kept. -/
def NdSpec (L : Linked) (E : EnvSpec) (u bP : Nat) : Prop :=
  ∀ {Q : State → Prop} (p : Nat), p < 2 ^ 64 → ∀ (m : Mem) (log : List Event) (stk : List Frame), MemOK m →
    PendCell bP m p →
    (∀ (k : Cont) m₂ (a' : Act), a'.fn = ndDecl → Keeps (storeMem m bP 8 ((p / 10 : Nat) : Int)) (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret (.int (dg p)) k a' stk m₂)) →
    Exec L E log Q (.stmt ndBody.body (.endBlock [] .stop) (ndAct u) stk m)

section
variable {L : Linked} {E : EnvSpec} {u bB bL bP bc bn bp : Nat}

theorem ndSpec (hL : DLink L E u bB bL bP bc bn bp) : NdSpec L E u bP := by
  intro Q p hp m log stk hok hpc hk
  have hT := hL.target
  obtain ⟨hcp, blkP, hbP, hshP⟩ := hpc
  have hbP' : bP < m.next := Nat.lt_of_not_le fun h => by rw [hok.fresh bP h] at hbP; cases hbP
  obtain ⟨l, hbody⟩ := ndBody_body
  rw [hbody]
  have hloc : ∀ x ∈ ["c"], ∃ lv n al, (ndAct u).localVar x = some lv ∧
      LocalObj L.target (L.comps (ndAct u).unit) (L.enums (ndAct u).unit) lv n al := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact ⟨_, 1, 1, rfl, (ndLV_int hT).obj.local _ _⟩
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc hok
  refine exec_block hal (exec_nullSeq ?_)
  have hcc : CellAt M₁ m.next 1 1 := by simpa using hc₁ 0 (by decide) rfl ((ndLV_int hT).obj.local _ _)
  have hcp₁ : cellVal M₁ bP 8 false 8 = some (p : Int) := by rw [cellVal_eqB (hp₁.old _ hbP')]; exact hcp
  -- `char c = ...;`
  refine exec_initInt (ndB_c u m.next) (ndB_lv u m.next) (ndLV_int hT) hcc
    (pv_digE hT hL.unit rfl hL.rPend hcp₁ l) (exec_nullSeq ?_)
  have hlt : p % 10 < 10 := Nat.mod_lt _ (by decide)
  obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = storeMem M₁ m.next 1 (dg p) := ⟨_, rfl⟩
  rw [← hM₂]
  have hcp₂ : cellVal M₂ bP 8 false 8 = some (p : Int) := by rw [hM₂, cellVal_storeMem_ne (by bomega)]; exact hcp₁
  -- `pending /= 10;`
  have hcpd : Cpd ⟨L, ndBAct u m.next⟩ M₂ (gv "pending" tULong (l.drop 9)[0]!) (cUL 10 (l.drop 9)[1]! (l.drop 9)[2]!)
      .div (.unsigned 64) tULong .usualArith .assign bP 8 false 8 (p : Int) 10 ((p : Int) / 10) .ulong :=
    ⟨⟨.global "pending" none, tULong, _, rfl, hL.rPend, rfl, declVol_global hL.unit rfl (by rfl), access_ulong hT,
      rfl⟩, hcp₂, pv_cUL hT 10 (by decide) (by decide) _ _, ⟨rfl, rfl⟩,
      ⟨.ulong, false, 64, rfl, rfl, by rw [convInt_ulong hT (by omega) (by omega)]; exact intArith_div_unsigned (by decide)⟩⟩
  refine exec_compoundStmt hcpd (exec_nullSeq ?_)
  have hq : convInt L.target .ulong ((p : Int) / 10) = ((p / 10 : Nat) : Int) := by
    rw [convInt_ulong hT (by omega) (by omega)]; omega
  rw [hq]
  -- `return c;`
  have hcc₂ : cellVal (storeMem M₂ bP 8 ((p / 10 : Nat) : Int)) m.next 1 true 1 = some (dg p) := by
    rw [cellVal_storeMem_ne (show m.next ≠ bP by bomega), hM₂, cellVal_storeMem' hcc, (ndLV_int hT).wrap (by simp only [Fits, ↓reduceIte]; unfold dg; omega)]
  have hret : pureVal ⟨L, ndBAct u m.next⟩ (storeMem M₂ bP 8 ((p / 10 : Nat) : Int)) (rdC l[13]! l[14]!) =
      some (dg p) := by
    simp only [pureVal]
    rw [readVal_eq rfl (by rfl) (show refBlock ⟨L, ndBAct u m.next⟩ (.local "c") = some m.next by
      simp [refBlock, ndB_c]) (access_char hT), hcc₂]
  refine exec_ret hret ?_
  -- The block's scope ends.
  have hsc : ∀ M' : Mem, M'.freeAll (Cont.seq [] (.endBlock (List.range' m.next ["c"].length)
      (.endBlock [] .stop))).scopes = M'.freeAll (List.range' (storeMem m bP 8 ((p / 10 : Nat) : Int)).next 1) :=
    fun M' => by simp [Cont.scopes, storeMem_next]
  have hp' : Pushed (storeMem m bP 8 ((p / 10 : Nat) : Int)) (storeMem M₂ bP 8 ((p / 10 : Nat) : Int)) 1 :=
    by rw [hM₂]; simpa using (hp₁.store (Nat.le_refl _) 1 (dg p)).storeMem hbP' 8 ((p / 10 : Nat) : Int)
  have hfr : VerifiedCC.Logic.Mem.Fresh (storeMem M₂ bP 8 ((p / 10 : Nat) : Int)) := by
    rw [hM₂]; exact fresh_storeMem (fresh_storeMem hok₁.fresh _ _ _) _ _ _
  have hK := Keeps.callN (fresh_storeMem hok.fresh _ _ _) hp' (Keeps.refl hfr)
  obtain ⟨pl, hpl⟩ := hok₁.minv.consistent
  have hC := Keeps.callN_consistent hp' (Keeps.refl hfr) (by rw [hM₂]; exact consistent_storeMem (consistent_storeMem hpl _ _ _) bP 8 _)
  refine hk _ _ _ rfl ?_ ?_
  · rw [hsc]; exact hK
  · rw [hsc]
    exact (hok.storeMem (fun blk h => by rw [hbP] at h; cases h; exact hshP) 8 _).keeps hK ⟨_, hC⟩
end

/-! ### The call -/

/-- **What a call of `next_digit` needs of the memory**: its block `bn`
live, and `pending`'s block `bP` holding `p`. -/
def NdInv (u bn bP p : Nat) (m : Mem) : Prop :=
  (∃ blk, m.blocks bn = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "next_digit") ∧ PendCell bP m p

/-- **The memory a call of `next_digit` returns in**, from `m`: one that
keeps `m` with `p / 10` stored into `pending`. -/
def NdRet (bP p : Nat) (m M : Mem) : Prop := Keeps (storeMem m bP 8 ((p / 10 : Nat) : Int)) M

section
variable {L : Linked} {E : EnvSpec} {u bB bL bP bc bn bp : Nat} {log : List Event} {a : Act}

/-- **A call of `next_digit` returns `dg p`** (`CalleeSpecR`), given
`ndSpec`: from an activation of unit `u`, in a sound memory with
`NdInv`, it returns `dg p` in a memory `NdRet` relates to the caller's. -/
theorem ndCallee (hL : DLink L E u bB bL bP bc bn bp) (ha : a.unit = u) {p : Nat} (hp : p < 2 ^ 64) :
    CalleeSpecR L E log a (NdInv u bn bP p) (NdRet bP p) bn #[] ndFty [] (.int (dg p)) where
  internal hok hI hb := by
    obtain ⟨⟨blk', hb', -, hkd⟩, -⟩ := hI
    rw [hb] at hb'; cases hb'
    exact ⟨u, "next_digit", ndDecl, ndBody, hkd, hL.defNd, ndDecl_variadic, ndBody_hasVolParam, rfl⟩
  step hok hI hp' hargs := by
    cases hargs
    obtain ⟨⟨blk, hblk, hal, hkd⟩, -⟩ := hI
    obtain ⟨e'', hp''⟩ := VerifiedCC.Logic.Plug.any hp' (.hole ([[]] : List Footprint).flatten)
    refine ⟨_, .internal (p := .blk bn 0 .whole) hp'' (by simp [valsOf]) (noConflict_reads (fs := [[]]) (by simp [reads_nil])) rfl hblk hal hkd hL.defNd
      ndDecl_variadic (by rw [ha]; exact hL.compatNd) ?_ (fun v hv => absurd hv (List.not_mem_nil)) ndBody_hasVolParam rfl
      (by rw [ndBody_params]; exact .nil)⟩
    rw [ndBody_params]; exact .nil
  ret hok hI hb hkd hdef hbind hex hk := by
    obtain ⟨⟨blk', hb', -, hkd'⟩, hpc⟩ := hI
    rw [hb] at hb'; cases hb'
    rw [hkd'] at hkd; cases hkd
    rw [hL.defNd] at hdef; cases hdef
    rw [ndBody_params] at hbind
    cases hbind
    refine ndSpec hL p hp _ _ _ hok hpc fun k m₂ a' hfn hk₂ hok₂ => ?_
    have hnr : ¬ L.NoreturnFn a'.fn := by rw [hfn]; exact ndDecl_noreturn L
    exact exec_retInternal (by rw [hfn]; rfl) (by simp [Passable, Val.Indet]) hnr hex fun fp e' hpr => hk _ fp e' hk₂ hok₂ hpr
end

end TrackerTheorems.Digits
