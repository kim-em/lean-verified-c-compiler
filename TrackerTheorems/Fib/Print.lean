/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.PFacts
import TrackerTheorems.Fib.Forms
import TrackerTheorems.Logic.PutcharCall
import TrackerTheorems.Logic.Internal
import TrackerTheorems.Logic.MemOK
import TrackerTheorems.Writes

/-!
# `print_ulong` makes the calls of `putchar` for its argument in decimal

From a call `print_ulong(v)`, every execution of the body makes the
calls of `putchar` for the decimal digits of `v` (each answered as the
contract allows, `Common.Writes`), and returns, or the environment, in
control during a call of `putchar`, idles there for ever or breaks its
contract; on a return, the caller's memory kept but for its
external-definition map, which `KeepsE` sets aside whole (the first call
of `putchar` may bind its definition; `pu_spec`). It is stated in the open
semantics (`Reach`), since the body calls the environment: the
environment, in control during each call of `putchar`, may also idle
there, or break its contract.
-/

namespace TrackerTheorems.Fib

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run LeanCFrontend LeanCFrontend.Ast

/-- `print_ulong`'s context, its parameter in the block `b`. -/
abbrev puCtx (L : Linked) (u : Nat) (b : BlockId) : Ctx := ⟨L, puAct u b⟩

/-! ### Values -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {m : Mem} {v : Nat}

theorem refBlock_v : refBlock (puCtx L u b) (.local "v") = some b := by simp [refBlock, Act.bind]

theorem refBlock_global {s : String} {b' : BlockId} (h : L.resolve u s = some b') :
    refBlock (puCtx L u b) (.global s none) = some b' := h

theorem declVol_v : declVol (puCtx L u b) (.local "v") = false := by rfl

theorem readVal_v (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 8 false 8 = some (v : Int)) :
    readVal (puCtx L u b) m (.local "v") tULong = some (v : Int) := by
  rw [readVal_eq rfl declVol_v refBlock_v (access_ulong hT), hc]

theorem pureVal_c10 (hT : L.target = Target.x86_64_linux) (l₁ l₂ : SrcPos) :
    pureVal (puCtx L u b) m (c10 l₁ l₂) = some 10 := by
  simp only [pureVal, intConvKind, intTy_tInt, Ast.Expr.ty, Bool.and_self, ↓reduceIte, Option.map_some]
  show some (convInt L.target .ulong 10) = _
  rw [convInt_ulong hT (by decide) (by decide)]

theorem pureVal_lvV (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 8 false 8 = some (v : Int))
    (l₁ l₂ : SrcPos) : pureVal (puCtx L u b) m (lvV l₁ l₂) = some (v : Int) := by
  simp only [pureVal]; exact readVal_v hT hc

theorem intTy_tULong : intTy tULong = true := rfl

theorem pureVal_condV (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 8 false 8 = some (v : Int))
    (l : List SrcPos) : pureVal (puCtx L u b) m (condV l) = some (if 10 ≤ v then 1 else 0) := by
  rw [pureVal, pureVal_c10 hT, pureVal_lvV hT hc]
  simp [cmpNum, cmpIsInt, intTy_tULong, Ast.Expr.ty]
  by_cases h : 10 ≤ v <;> simp [h] <;> omega

theorem pureVal_divV (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 8 false 8 = some (v : Int))
    (l : List SrcPos) : pureVal (puCtx L u b) m (divV l) = some ((v / 10 : Nat) : Int) := by
  rw [pureVal, pureVal_c10 hT, pureVal_lvV hT hc]
  simp [intTy_tULong, arithIntOf, Ast.Expr.ty, intArith_div_unsigned]

theorem pureVal_digitV (hT : L.target = Target.x86_64_linux) (hc : cellVal m b 8 false 8 = some (v : Int))
    (l : List SrcPos) : pureVal (puCtx L u b) m (digitV l) = some (48 + ((v % 10 : Nat) : Int)) := by
  have hrem : pureVal (puCtx L u b) m (.mk (.arith .rem (.unsigned 64) (lvV l[1]! l[2]!) (c10 l[3]! l[4]!) false)
      tULong .rvalue l[5]!) = some ((v % 10 : Nat) : Int) := by
    rw [pureVal, pureVal_c10 hT, pureVal_lvV hT hc]
    simp [intTy_tULong, arithIntOf, Ast.Expr.ty, intArith_rem_unsigned]
  have hcast : pureVal (puCtx L u b) m (.mk (.conv .cast (.mk (.arith .rem (.unsigned 64) (lvV l[1]! l[2]!)
      (c10 l[3]! l[4]!) false) tULong .rvalue l[5]!) true false []) tInt .rvalue l[6]!) = some ((v % 10 : Nat) : Int) := by
    rw [pureVal]
    · rw [hrem]
      simp only [intConvKind, intTy_tULong, Ast.Expr.ty, Bool.and_self, ↓reduceIte, Option.map_some]
      show some (convInt L.target .int _) = _
      rw [convInt_int hT (by omega) (by omega)]
    · intro _ _ _ h; cases h
    · intro _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h
  rw [pureVal, hcast]
  simp [intTy_tInt, arithIntOf, Ast.Expr.ty, pureVal]
  exact intArith_add_signed ⟨by omega, by omega⟩
end

/-! ### The link and the memory -/

/-- What the proof of `print_ulong` assumes of the link and the
environment: unit `u` defines `print_ulong`, whose block is `bp`, and
declares `putchar`, the environment's, whose block is `bc`, with its
contract; and some definition of `putchar` agrees with the calls. -/
structure PLink (L : Linked) (E : EnvSpec) (u bp bc : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  defn : L.funDefIn u "print_ulong" = some (puDecl, puBody)
  compat : L.CompatTy u u (.function puDecl.type) (.function puFty)
  argCompat : L.CompatTy u u (.int .ulong) (.int .ulong)
  resolve : L.resolve u "print_ulong" = some bp
  resolvePc : L.resolve u "putchar" = some bc
  contract : E.contract "putchar" = Libc.putchar
  noret : ¬ ∃ d ∈ L.funDecls ⟨none, "putchar"⟩, d.2.noreturn = true
  d₀ : ∃ d, PutDef L E u pcFty d
  /-- Every contract's precondition holds (`Step.callPreUB` never applies). -/
  pre : E.PreTrue

/-- The function blocks of `print_ulong` and `putchar`, alive. -/
def PBlocks (u bp bc : Nat) (m : Mem) : Prop :=
  (∃ blk, m.blocks bp = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "print_ulong") ∧
    ∃ blk, m.blocks bc = some blk ∧ blk.alive = true ∧ blk.kind = .function none "putchar"

theorem PBlocks.keeps {u bp bc : Nat} {m m₂ : Mem} (h : PBlocks u bp bc m) (hk : KeepsE m m₂)
    (hf : VerifiedCC.Logic.Mem.Fresh m) : PBlocks u bp bc m₂ := by
  obtain ⟨⟨blk, hb, ha, hk'⟩, blk', hb', ha', hk''⟩ := h
  exact ⟨⟨blk, hk.blocks_of hf hb, ha, hk'⟩, blk', hk.blocks_of hf hb', ha', hk''⟩

section
variable {L : Linked} {u : Nat} {m : Mem}

theorem pu_entry_blocks_ne (v : Int) {b : BlockId} (hb : b ≠ m.next) : (puEntry L u m v).blocks b = m.blocks b := by
  simp [puEntry, storeMem_blocks_ne hb, alloc_blocks_ne hb]

theorem pu_entry_next (v : Int) : (puEntry L u m v).next = m.next + 1 := by
  simp [puEntry, storeMem_next]

theorem pu_entry_extDefs (v : Int) : (puEntry L u m v).extDefs = m.extDefs := by
  simp only [puEntry, storeMem]; split <;> rfl

theorem pu_entry_block (v : Int) : ∃ blk, (puEntry L u m v).blocks m.next = some blk ∧ blk.alive = true := by
  simp [puEntry, storeMem, Mem.alloc, Mem.update, Mem.setBytes]

theorem PBlocks.entry {bp bc : Nat} (h : PBlocks u bp bc m) (hf : VerifiedCC.Logic.Mem.Fresh m) (v : Int) :
    PBlocks u bp bc (puEntry L u m v) := by
  have hne : ∀ {b blk}, m.blocks b = some blk → b ≠ m.next := fun hb e => by
    rw [e, hf _ (Nat.le_refl _)] at hb; cases hb
  obtain ⟨⟨blk, hb, ha, hk⟩, blk', hb', ha', hk'⟩ := h
  exact ⟨⟨blk, by rw [pu_entry_blocks_ne v (hne hb), hb], ha, hk⟩,
    blk', by rw [pu_entry_blocks_ne v (hne hb'), hb'], ha', hk'⟩

theorem memOK_puEntry (h : MemOK m) (v : Int) : MemOK (puEntry L u m v) := by
  have h₁ := h.alloc (size := 8) (align := puParam.var.align)
    (ty := L.declTy (Act.start u puDecl puBody).unit puParam.var.type) (vr := volRanges L.target (L.comps (Act.start u puDecl puBody).unit) 8 puParam.var.type)
    (kd := localKind puParam.var.type) (o := .unit) (rl := false) (by rw [puParam_align]; decide)
    (by rw [puParam_align]; decide)
  refine h₁.storeMem (fun blk hb => ?_) 8 v
  simp [Mem.alloc, Mem.update] at hb; rw [← hb]

theorem freeAll_extDefs : ∀ (m : Mem) (bs : List BlockId), (m.freeAll bs).extDefs = m.extDefs
  | _, [] => rfl
  | m, b :: bs => by
    simp only [Mem.freeAll]
    split
    · rw [freeAll_extDefs]; rfl
    · exact freeAll_extDefs m bs
end

/-! ### A call of `print_ulong` -/

section
variable {L : Linked} {E : EnvSpec} {u bp bc : Nat} {log : List Event} {a : Act} {m : Mem} {t : QualType}
  {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} {x : Int} {fpa : Footprint} {c : ExprCont} {kk : Cont}
  {stk : List Frame}

/-- The ready call of `print_ulong`. -/
abbrev puReady (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos) (e : Ast.Expr) (bp : BlockId) (x : Int)
    (fpa : Footprint) : RExpr :=
  ready1 (.global "print_ulong" none) t lv pT lf e puFty false tVoid bp x fpa

theorem pu_callsInternal (hL : PLink L E u bp bc) (hb : PBlocks u bp bc m) :
    CallsInternal L m (puReady t lv pT lf e bp x fpa) := by
  intro fn args fty gen ty kids x' e' p vs fps b blk hplug hv hn hb'
  obtain ⟨⟨blk₀, hb₀, -, hk₀⟩, -⟩ := hb
  rcases ready1_plug hplug with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
  simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
  simp [Mem.norm] at hn; subst hn
  rw [hb₀] at hb'; cases hb'
  exact ⟨u, "print_ulong", puDecl, puBody, hk₀, hL.defn, rfl, rfl⟩

/-- **The call of `print_ulong`** enters its body. -/
theorem pu_callStep (hL : PLink L E u bp bc) (hu : a.unit = u) (hok : MemOK m) (hb : PBlocks u bp bc m)
    (he : e.ty.ty = .int .ulong) (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) (hfa : Reads fpa) :
    CallStep L E log (puReady t lv pT lf e bp x fpa) c kk a stk m none
      (.stmt puBody.body (.endBlock [m.next] .stop) (puAct u m.next)
        (.internal (.hole [[], fpa].flatten) c kk a :: stk) (puEntry L u m x)) := by
  obtain ⟨⟨blk, hblk, hal, hkd⟩, -⟩ := hb
  have hok₁ := (hok.alloc (size := 8) (align := puParam.var.align)
    (ty := L.declTy (Act.start u puDecl puBody).unit puParam.var.type) (vr := volRanges L.target (L.comps (Act.start u puDecl puBody).unit) 8 puParam.var.type)
    (kd := localKind puParam.var.type) (o := .unit) (rl := false) (by rw [puParam_align]; decide)
    (by rw [puParam_align]; decide))
  refine .internal .here rfl (noConflict_reads (by simp; exact ⟨reads_nil, hfa⟩)) rfl hblk hal hkd hL.defn rfl
    (hu ▸ hL.compat) ?_ (fun v hv => by simp at hv; subst hv; simp [Passable, Val.Indet]) rfl
    (bindParams_pu hL.target h0 h1 hok₁.minv.consistent)
  rw [hu]
  simp only [List.map, he]
  exact .cons (.inl hL.argCompat) .nil

theorem pu_callStep_inv (hL : PLink L E u bp bc) (hb : PBlocks u bp bc m) (h0 : 0 ≤ x) (h1 : x < 2 ^ 64)
    {s : State} (hs : CallStep L E log (puReady t lv pT lf e bp x fpa) c kk a stk m none s) :
    s = .stmt puBody.body (.endBlock [m.next] .stop) (puAct u m.next)
        (.internal (.hole [[], fpa].flatten) c kk a :: stk) (puEntry L u m x) := by
  obtain ⟨-, fn, args, fty, gen, ty, kids, e', p, vs, fps, b', blk, u', sym, d, body, a', m'', bs, hplug, hv,
    hnorm, hb', hkd, hdef, hbind, rfl⟩ := callStep_internal (pu_callsInternal hL hb) hs
  obtain ⟨⟨blk₀, hb₀, -, hk₀⟩, -⟩ := hb
  rcases ready1_plug hplug with ⟨he, rfl⟩ | ⟨w, fp, he⟩ <;> cases he
  simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
  simp [Mem.norm] at hnorm; subst hnorm
  rw [hb₀] at hb'; cases hb'
  rw [hk₀] at hkd; cases hkd
  rw [hL.defn] at hdef; cases hdef
  obtain ⟨rfl, rfl, rfl⟩ := bindParams_pu_inv hL.target h0 h1 hbind
  rfl
end

/-! ### The body -/

section
variable {L : Linked} {E : EnvSpec} {u bp bc : Nat}

open Common in
/-- **`print_ulong`'s body makes the calls of `putchar` for `v` in
decimal** (module documentation): from its entry for a call in `m`, with
the traces of those calls in progress allowed (`P`), and every state
waiting in a call of `putchar` allowed (`W`), every execution reaches the
return, the calls made (`Writes (digits v)`), `m` kept but for its
external-definition map, which `KeepsE` sets aside whole (no binding in
it, `putchar`'s or another's, is promised kept), or ends allowed. -/
theorem pu_spec (hL : PLink L E u bp bc) {P : List Event → Prop} {W Q : State × List Event → Prop}
    (hW : ∀ c, PutW c → W c) (v : Nat) (hv : v < 2 ^ 64) :
    ∀ (m : Mem) (log : List Event) (stk : List Frame), MemOK m → ExtInv L E u pcFty m → PBlocks u bp bc m →
      (∀ p, WritesPre (digits v) p → P (log ++ p)) →
      (∀ evs m₂, Writes (digits v) evs → KeepsE m m₂ → MemOK m₂ → ExtInv L E u pcFty m₂ →
        Reach (openLTS L E) (fun c => P c.2) W Q (.ret .void .stop (puAct u m.next) stk m₂, log ++ evs)) →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt puBody.body (.endBlock [m.next] .stop) (puAct u m.next) stk (puEntry L u m v), log) := by
  haveI := hL.pre
  induction v using Nat.strongRecOn with
  | _ v ih =>
  intro m log stk hok hext hblk hP hk
  have hT := hL.target
  obtain ⟨d₀, hd₀⟩ := hL.d₀
  obtain ⟨fnT, pT, gnT, gT, l₁, l₂, l₃, a₁, b₁, c₁, d₁, e₁, f₁, hbody⟩ := puBody_body
  rw [hbody]
  have h0 : (0 : Int) ≤ v := by omega
  have h1 : (v : Int) < 2 ^ 64 := by exact_mod_cast hv
  have hc₁ := pu_cell (u := u) (m := m) hT h0 h1
  have hok₁ := memOK_puEntry (L := L) (u := u) hok v
  have hext₁ : ExtInv L E u pcFty (puEntry L u m v) := hext.of_ext (pu_entry_extDefs _)
  have hblk₁ := hblk.entry (L := L) hok.fresh v
  have hP₀ : P log := by simpa using hP [] ⟨[], digits v, [], rfl, .nil, .inl rfl⟩
  have hd10 : (v % 10) < 10 := Nat.mod_lt _ (by decide)
  -- The call of `putchar`, and the end.
  have tail : ∀ pre, digits v = pre ++ [(v % 10).digitChar] → ∀ m' evs₁, Writes pre evs₁ →
      KeepsE (puEntry L u m v) m' → MemOK m' → ExtInv L E u pcFty m' → PBlocks u bp bc m' →
      cellVal m' m.next 8 false 8 = some (v : Int) →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (.expr (call1E (.global "putchar" none) gnT d₁ gT e₁ (digitV l₃) pcFty false tInt .rvalue f₁))
          (.seq [] (.endBlock [] (.endBlock [m.next] .stop))) (puAct u m.next) stk m', log ++ evs₁) := by
    intro pre hpre m' evs₁ hw hk' hok' hext' hblk' hc'
    have hPa : P (log ++ evs₁) := hP _ (hpre ▸ (WritesPre.done hw).append _)
    refine only_exprS.reach hPa ?_
    obtain ⟨-, blkc, hbc, halc, hkc⟩ := hblk'
    refine Exec.reach (exec_call1 notAsm_discard (refBlock_global hL.resolvePc)
      (pureVal_digitV hT hc' l₃) _ .src) hPa ?_
    rintro _ ⟨fpa, hfa, rfl⟩
    refine reach_putchar hW hL.contract hL.noret notAsm_discard hfa ⟨blkc, hbc, halc, hkc⟩ rfl (scalar_int hT)
      (signed_int hT) rfl (by rw [hT]; rfl) (hext'.callOK hd₀ rfl _) hok'.envClosed hok'.sharedResolved hPa ?_ ?_
    · intro sp
      rw [List.append_assoc, ← charArg_digit hd10]
      exact hP _ (hpre ▸ WritesPre.call hw)
    intro sp h t' knr rv ops hx hr
    rw [← charArg_digit hd10] at hr ⊢
    have hw' : Writes (digits v) (evs₁ ++ [.extCall "putchar" [.mk 32 (charArg (v % 10).digitChar)] sp,
        .extRet (some (.mk 32 rv)) ops]) := hpre ▸ hw.append (Writes.single hr)
    have hPb := hP _ (WritesPre.done hw')
    rw [List.append_assoc]
    refine reach_of_rule exec_bodyEnd hPb ?_
    obtain ⟨blkb, hbb, halb⟩ := pu_entry_block (L := L) (u := u) (m := m) v
    have hbb' := hk'.blocks_of hok₁.fresh hbb
    have hk₃ := KeepsE.call (m := m) hok.fresh (hk'.bindExt "putchar" h t' knr)
    refine hk _ _ hw' hk₃ ((hok'.bindExt "putchar" h t' knr).freeAll_one hbb' halb) ?_
    exact (ExtInv.bindExt rfl hx).of_ext (freeAll_extDefs _ _)
  refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  by_cases hge : 10 ≤ v
  · refine reach_of_rule (fun h => exec_ite (pureVal_condV hT hc₁ l₁) (fun _ => h)
      (fun h0 => by simp [hge] at h0)) hP₀ ?_
    refine only_exprS.reach hP₀ ?_
    have hdiv := pureVal_divV (L := L) (u := u) hT hc₁ l₂
    refine Exec.reach (exec_call1 notAsm_discard (refBlock_global hL.resolve)
      hdiv _ .src) hP₀ ?_
    rintro _ ⟨fpa, hfa, rfl⟩
    have hv0 : (0 : Int) ≤ ((v / 10 : Nat) : Int) := by omega
    have hv1 : ((v / 10 : Nat) : Int) < 2 ^ 64 := by omega
    refine reach_ready1_internal notAsm_discard hfa (pu_callsInternal hL hblk₁)
      ⟨_, pu_callStep hL rfl hok₁ hblk₁ rfl hv0 hv1 hfa⟩ hP₀ fun s hs => ?_
    rw [pu_callStep_inv hL hblk₁ hv0 hv1 hs]
    have hdg := digits_ge hge
    refine ih (v / 10) (by omega) (by omega) _ log _ hok₁ hext₁ hblk₁
      (fun p hp => hP p (hdg ▸ hp.append _)) fun evs₁ m₂ hw hk₂ hok₂ hext₂ => ?_
    have hPa : P (log ++ evs₁) := hP _ (hdg ▸ (WritesPre.done hw).append _)
    refine reach_of_rule (fun h => exec_retVoid (puDecl_noreturn L) h) hPa ?_
    refine reach_of_rule exec_nullSeq hPa ?_
    refine tail _ hdg m₂ evs₁ hw hk₂ hok₂ hext₂ (hblk₁.keeps hk₂ hok₁.fresh) ?_
    rw [hk₂.cellVal (by rw [pu_entry_next]; bomega)]; exact hc₁
  · refine reach_of_rule (fun h => exec_ite (pureVal_condV hT hc₁ l₁) (fun h1 => by simp [hge] at h1)
      (fun _ => h)) hP₀ ?_
    refine reach_of_rule exec_nullSeq hP₀ ?_
    have hdg : digits v = [] ++ [(v % 10).digitChar] := by
      rw [digits_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
    simpa using tail [] hdg _ [] .nil (KeepsE.refl hok₁.fresh) hok₁ hext₁ hblk₁ hc₁
end

end TrackerTheorems.Fib
