/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.TInvMem
import VerifiedCC.Proof.Lower.Acts

/-!
# The typing invariant along every C step

`TInv` (`TInv.lean`): the statement, expression and continuations of
every activation of a C state have the typing facts of `Typed`. It is
preserved by every step of the C semantics of units with
`Typed.checkAt fl P vl vo` (`hvv : vl = true → vo = false`) from a state
with the progress invariant at the same flags,
`Progress.SInvAt ⟨fl, vo, vl⟩` (`TInvAt.cstep`): statements start their parts (`Typed.stmt` of each
statement form), continuations hand on theirs (`TypedK`), the value of a
full expression is used as its typed context (`TypedC`) says, redex
steps keep the source parts typed (`TInv.rstep`), calls suspend the
caller with a hole (`plug_TR`) and enter a typed definition
(`tinv_entry`), and returns fill the hole. At `mem := true` (`TInvAt.cstep`,
at `vla := false`) a call returned in memory at statement position starts a full
expression of `MemETAt`, which its steps keep (`MemETAt.cstep`, here,
with the redex lemmas of `TInvMem.lean`), and returns into a caller of `MemETAt` fill its hole
(`memF_cstep_ret`, `memF_cstep_wait`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.Proof.CStep

section
open VerifiedCC.C

variable {L : Linked}

theorem allocLocals_same {a a' : Act} {m m' : Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs) :
    a'.unit = a.unit ∧ a'.fn = a.fn ∧ a'.body = a.body := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ _ _ ih => exact ih

theorem bindParams_same {a a' : Act} {m m' : Mem} {ps vs bs} (h : BindParams L a m ps vs a' m' bs) :
    a'.unit = a.unit ∧ a'.fn = a.fn ∧ a'.body = a.body := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ _ _ _ ih => exact ih
  | consFlt _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | consAgg _ _ _ _ _ _ _ _ ih => exact ih

end

variable {ps : List Program} [Profiles ps] {fl vl vo am mem : Bool}

omit [Profiles ps] in
theorem ActT.congr {a a' : C.Act} {f : Typed.Ctx → QualType → Prop} (h : ActT ps a f)
    (hs : a'.unit = a.unit ∧ a'.fn = a.fn ∧ a'.body = a.body) : ActT ps a' f := by
  obtain ⟨hu, hf, hb⟩ := hs
  obtain ⟨P, hP, h⟩ := h
  refine ⟨P, hu ▸ hP, ?_⟩
  have : actY P a' = actY P a := by simp [actY, hb]
  rw [this, hf]; exact h

omit [Profiles ps] in
theorem ActT.mono {a : C.Act} {f g : Typed.Ctx → QualType → Prop} (h : ActT ps a f) (hfg : ∀ Y ret, f Y ret → g Y ret) :
    ActT ps a g := by
  obtain ⟨P, hP, h⟩ := h; exact ⟨P, hP, hfg _ _ h⟩

theorem typedK_breakOut {am mem : Bool} {Y ret} :
    ∀ {k : C.Cont} {bs k'}, k.breakOut = some (bs, k') → TypedKAt Y ret ⟨fl, vo, vl, am, mem⟩ k → TypedKAt Y ret ⟨fl, vo, vl, am, mem⟩ k'
  | .stop, _, _, h, _ => by cases h
  | .seq _ k, _, _, h, ht => typedK_breakOut (k := k) h ht.2
  | .initRest _ _ _ k, _, _, h, ht | .initSlots _ _ _ k, _, _, h, ht => typedK_breakOut (k := k) h ht.2
  | .endBlock _ k, bs, k', h, ht => by
    simp only [C.Cont.breakOut, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h, he⟩ := h
    cases he
    exact typedK_breakOut (k := k) h ht
  | .loopWhile _ _ k, _, _, h, ht => by cases h; exact ht.2.2.2
  | .loopDo _ _ k, _, _, h, ht | .loopFor _ _ _ _ k, _, _, h, ht => by cases h; exact ht.2
  | .endSwitch k, _, _, h, ht => by cases h; exact ht
  | .stmtExpr _ _ _ _ _ k, bs, k', h, ht => by
    simp only [C.Cont.breakOut, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h, he⟩ := h
    cases he
    exact typedK_breakOut (k := k) h ht.2.2.2.2

theorem typedK_continueAt {am mem : Bool} {Y ret} :
    ∀ {k : C.Cont} {bs k'}, k.continueAt = some (bs, k') → TypedKAt Y ret ⟨fl, vo, vl, am, mem⟩ k → TypedKAt Y ret ⟨fl, vo, vl, am, mem⟩ k'
  | .stop, _, _, h, _ => by cases h
  | .seq _ k, _, _, h, ht => typedK_continueAt (k := k) h ht.2
  | .initRest _ _ _ k, _, _, h, ht | .initSlots _ _ _ k, _, _, h, ht => typedK_continueAt (k := k) h ht.2
  | .endBlock _ k, bs, k', h, ht => by
    simp only [C.Cont.continueAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h, he⟩ := h
    cases he
    exact typedK_continueAt (k := k) h ht
  | .loopWhile .., _, _, h, ht => by cases h; exact ht
  | .loopDo .., _, _, h, ht | .loopFor .., _, _, h, ht => by cases h; exact ht
  | .endSwitch k, _, _, h, ht => typedK_continueAt (k := k) h ht
  | .stmtExpr _ _ _ _ _ k, bs, k', h, ht => by
    simp only [C.Cont.continueAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h, he⟩ := h
    cases he
    exact typedK_continueAt (k := k) h ht.2.2.2.2

omit [Profiles ps] in
theorem typedF_recordEv {am mem : Bool} {stk : List C.Frame} (h : ∀ f ∈ stk, TypedFAt ps ⟨fl, vo, vl, am, mem⟩ f) (ev : C.Event) :
    ∀ f ∈ C.recordEv stk ev, TypedFAt ps ⟨fl, vo, vl, am, mem⟩ f := by
  match stk, h with
  | [], h => exact h
  | .internal e c k a :: stk, h =>
    intro g hg
    simp only [C.recordEv, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact h (.internal e c k a) List.mem_cons_self
    · exact typedF_recordEv (fun f hf => h f (List.mem_cons_of_mem _ hf)) ev g hg
  | .pending f args hist rt e c k a :: stk, h =>
    intro g hg
    simp only [C.recordEv, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact h (.pending f args hist rt e c k a) List.mem_cons_self
    · exact h g (List.mem_cons_of_mem _ hg)
  | .asm .. :: _, h => exact ((h _ (List.mem_cons_self ..)) : False).elim

omit [Profiles ps] in
theorem typedF_foldlRecordEv {am mem : Bool} : ∀ (evs : List C.Event) {stk : List C.Frame}, (∀ f ∈ stk, TypedFAt ps ⟨fl, vo, vl, am, mem⟩ f) →
    ∀ f ∈ evs.foldl C.recordEv stk, TypedFAt ps ⟨fl, vo, vl, am, mem⟩ f
  | [], _, h => h
  | ev :: evs, _, h => typedF_foldlRecordEv evs (typedF_recordEv h ev)

omit [Profiles ps] in
theorem typedF_cons {am mem : Bool} {f : C.Frame} {stk : List C.Frame} (h : TypedFAt ps ⟨fl, vo, vl, am, mem⟩ f) (hs : ∀ g ∈ stk, TypedFAt ps ⟨fl, vo, vl, am, mem⟩ g) :
    ∀ g ∈ f :: stk, TypedFAt ps ⟨fl, vo, vl, am, mem⟩ g := by
  intro g hg
  simp only [List.mem_cons] at hg
  rcases hg with rfl | hg
  · exact h
  · exact hs g hg

omit [Profiles ps] in
/-- Filling a typed expression's hole keeps it typed. -/
theorem ExprT.plug {am mem : Bool} {e e' r r' : C.RExpr} {c k a} (h : ExprTAt ps ⟨fl, vo, vl, am, mem⟩ e c k a) (hp : C.Plug e r r' e')
    (hr : ∀ Y, TRAt Y ⟨fl, vo, vl, am, mem⟩ r') (hn : NotSrc r') : ExprTAt ps ⟨fl, vo, vl, am, mem⟩ e' c k a :=
  h.mono fun _ _ ⟨ht, hc, hk⟩ => ⟨(plug_TR hp ht).2 (hr _) hn, hc.notSrc (plug_notSrc hp hn), hk⟩

omit [Profiles ps] in
/-- `ExprT.plug` for the value of a returning call (`PlugRet`). -/
theorem ExprT.plugRet {am mem : Bool} {e e' r r' : C.RExpr} {c k a} (h : ExprTAt ps ⟨fl, vo, vl, am, mem⟩ e c k a) (hp : C.PlugRet e r r' e')
    (hr : ∀ Y, TRAt Y ⟨fl, vo, vl, am, mem⟩ r') (hn : NotSrc r') : ExprTAt ps ⟨fl, vo, vl, am, mem⟩ e' c k a :=
  h.mono fun _ _ ⟨ht, hc, hk⟩ => ⟨(plugRet_TR hp ht).2 (hr _) hn, hc.notSrc (plugRet_notSrc hp hn), hk⟩

theorem stmt_ite {Y ret} {c : Ast.Expr} {t e : Stmt} (h : Typed.stmt Y ret (.ite c t e) fl vl vo am false mem = true) :
    Typed.expr Y c fl vl vo am = true ∧ Typed.stmt Y ret t fl vl vo am false mem = true ∧ Typed.stmt Y ret e fl vl vo am false mem = true := by
  cases fl <;> simp only [Typed.stmt, Bool.and_eq_true] at h <;> exact ⟨h.1.1.1, h.1.2, h.2⟩

theorem stmt_while {Y ret} {c : Ast.Expr} {b : Stmt} (h : Typed.stmt Y ret (.while c b) fl vl vo am false mem = true) :
    Typed.expr Y c fl vl vo am = true ∧ condTy Y.P.enums fl c vo = true ∧ Typed.stmt Y ret b fl vl vo am false mem = true := by
  cases fl <;> simp only [Typed.stmt, Bool.and_eq_true] at h <;> exact ⟨h.1.1, h.1.2, h.2⟩

/-- `stmt_while`'s converse: a `while` of a typed condition and body is typed. -/
theorem stmt_while_of {Y ret} {c : Ast.Expr} {b : Stmt} (he : Typed.expr Y c fl vl vo am = true) (hc : condTy Y.P.enums fl c vo = true)
    (hb : Typed.stmt Y ret b fl vl vo am false mem = true) : Typed.stmt Y ret (.while c b) fl vl vo am false mem = true := by
  cases fl <;> simp only [condTy] at hc <;> simp [Typed.stmt, he, hc, hb]

theorem stmt_doWhile {Y ret} {c : Ast.Expr} {b : Stmt} (h : Typed.stmt Y ret (.doWhile b c) fl vl vo am false mem = true) :
    Typed.expr Y c fl vl vo am = true ∧ condTy Y.P.enums fl c vo = true ∧ Typed.stmt Y ret b fl vl vo am false mem = true := by
  cases fl <;> simp only [Typed.stmt, Bool.and_eq_true] at h <;> exact ⟨h.1.1, h.1.2, h.2⟩

theorem stmt_for {fi : ForInit} {Y ret} {c st : Option Ast.Expr} {b : Stmt}
    (h : Typed.stmt Y ret (.for c st b fi) fl vl vo am false mem = true) :
    (∀ e, c = some e → Typed.expr Y e fl vl vo am = true ∧ condTy Y.P.enums fl e vo = true) ∧
      (∀ e, st = some e → Typed.expr Y e fl vl vo am = true) ∧ Typed.stmt Y ret b fl vl vo am false mem = true := by
  cases fl <;> simp only [Progress.typed_stmt_for_false, Progress.typed_stmt_for_true, Bool.and_eq_true] at h <;>
    refine ⟨fun e he => ?_, fun e he => ?_, h.2⟩ <;> subst he
  · simpa [condTy] using h.1.1
  · exact h.1.2
  · simpa [condTy] using h.1.1
  · exact h.1.2

/-! ### Jumps into a `switch` body -/

/-- The frames of a path into a typed statement, and its target, typed
as the continuation they make (`TypedK`). -/
def TPath (Y : Typed.Ctx) (ret : QualType) (fl : Bool) (vl : Bool) (vo : Bool) (am : Bool) (mem : Bool) : List C.PathFrame → Stmt → Prop
  | [], t => Typed.stmt Y ret t fl vl vo am false mem = true
  | .seq rest :: fs, t => Typed.stmtList Y ret rest fl vl vo am false mem = true ∧ TPath Y ret fl vl vo am mem fs t
  | .block _ :: fs, t | .endSwitch :: fs, t => TPath Y ret fl vl vo am mem fs t
  | .loopWhile c b :: fs, t =>
      (Typed.expr Y c fl vl vo am = true ∧ condTy Y.P.enums fl c vo = true ∧ Typed.stmt Y ret b fl vl vo am false mem = true) ∧ TPath Y ret fl vl vo am mem fs t
  | .loopDo b c :: fs, t => Typed.stmt Y ret (.doWhile b c) fl vl vo am false mem = true ∧ TPath Y ret fl vl vo am mem fs t
  | .loopFor c st b i :: fs, t => Typed.stmt Y ret (.for c st b i) fl vl vo am false mem = true ∧ TPath Y ret fl vl vo am mem fs t

mutual
theorem seek_tpath {Y : Typed.Ctx} {ret : QualType} : ∀ {J : C.JumpTo} (s : Stmt) {fs : List C.PathFrame} {t : Stmt},
    Typed.stmt Y ret s fl vl vo am false mem = true → C.seek J s = some (fs, t) → TPath Y ret fl vl vo am mem fs t
  | _, .label _ s, _, _, hs, h | _, .case _ _ s, _, _, hs, h | _, .default s, _, _, hs, h => by
    simp only [C.seek] at h
    split at h
    · cases h; exact hs
    · exact seek_tpath s (by simpa [Typed.stmt] using hs) h
  | _, .block xs ⟨ss⟩, _, _, hs, h => by
    simp only [C.seek, C.seekArr, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Typed.stmt, Typed.stmts, Bool.and_eq_true] at hs
    exact (seekList_tpath ss hs.2 h' : TPath Y ret fl vl vo am mem fs' t')
  | J, .ite _ t e, _, _, hs, h => by
    have h' := stmt_ite hs
    simp only [C.seek] at h
    cases ht : C.seek J t with
    | some p => rw [ht] at h; cases h; exact seek_tpath t h'.2.1 ht
    | none => rw [ht] at h; exact seek_tpath e h'.2.2 h
  | _, .while _ b, _, _, hs, h => by
    simp only [C.seek, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨stmt_while hs, (seek_tpath b (stmt_while hs).2.2 h' : TPath Y ret fl vl vo am mem fs' t')⟩
  | _, .doWhile b _, _, _, hs, h => by
    simp only [C.seek, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hs, (seek_tpath b (stmt_doWhile hs).2.2 h' : TPath Y ret fl vl vo am mem fs' t')⟩
  | _, .for _ _ b _, _, _, hs, h => by
    simp only [C.seek, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hs, (seek_tpath b (stmt_for hs).2.2 h' : TPath Y ret fl vl vo am mem fs' t')⟩
  | _, .switch _ b, _, _, hs, h => by
    simp only [C.seek] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨fs', t'⟩, h', he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [Typed.stmt, Bool.and_eq_true] at hs
      exact (seek_tpath b hs.1.2 h' : TPath Y ret fl vl vo am mem fs' t')
    · cases h
  | _, .expr _, _, _, _, h | _, .init _ _, _, _, _, h | _, .goto _, _, _, _, h | _, .break, _, _, _, h
  | _, .continue, _, _, _, h | _, .ret _, _, _, _, h | _, .null, _, _, _, h => by simp [C.seek] at h

theorem seekList_tpath {Y : Typed.Ctx} {ret : QualType} :
    ∀ {J : C.JumpTo} (ss : List Stmt) {fs : List C.PathFrame} {t : Stmt},
    Typed.stmtList Y ret ss fl vl vo am false mem = true → C.seekList J ss = some (fs, t) → TPath Y ret fl vl vo am mem fs t
  | _, [], _, _, _, h => by simp [C.seekList] at h
  | _, s :: ss, _, _, hs, h => by
    simp only [Typed.stmtList, Bool.and_eq_true] at hs
    simp only [C.seekList] at h
    split at h
    · rename_i fs' t' h₁
      cases h
      exact ⟨hs.2, seek_tpath s hs.1 h₁⟩
    · exact seekList_tpath ss hs.2 h
end

theorem selectCase_tpath {Y : Typed.Ctx} {ret : QualType} {n : Int} {body t : Stmt} {fs : List C.PathFrame}
    (hs : Typed.stmt Y ret body fl vl vo am false mem = true) (h : C.selectCase n body = some (fs, t)) : TPath Y ret fl vl vo am mem fs t := by
  unfold C.selectCase at h
  cases hc : C.seek (.case n) body with
  | some p => rw [hc] at h; cases h; exact seek_tpath body hs hc
  | none => rw [hc] at h; exact seek_tpath body hs h

/-- Entering a typed path gives a typed continuation. -/
theorem enter_typed {am mem : Bool} {L : C.Linked} {Y : Typed.Ctx} {ret : QualType} {a a' : C.Act} {m m' : C.Mem} {fs : List C.PathFrame}
    {k k' : C.Cont} (h : C.Enter L a m fs k a' m' k') :
    ∀ {t : Stmt}, TPath Y ret fl vl vo am mem fs t → TypedKAt Y ret ⟨fl, vo, vl, am, mem⟩ k → TypedKAt Y ret ⟨fl, vo, vl, am, mem⟩ k' ∧ Typed.stmt Y ret t fl vl vo am false mem = true := by
  induction h with
  | nil => exact fun hp hk => ⟨hk, hp⟩
  | seq _ ih | loopDo _ ih | loopFor _ ih => exact fun hp hk => ih hp.2 ⟨hp.1, hk⟩
  | loopWhile _ ih => exact fun hp hk => ih hp.2 ⟨hp.1.1, hp.1.2.1, hp.1.2.2, hk⟩
  | endSwitch _ ih | block _ _ ih => exact fun hp hk => ih hp hk

/-- The kept part of a typed path is typed. -/
theorem keptPart_tk {am mem : Bool} {Y : Typed.Ctx} {ret : QualType} {a : C.Act} {keep : List C.BlockId} :
    ∀ {fs : List C.PathFrame} {k : C.Cont} {t : Stmt}, TPath Y ret fl vl vo am mem fs t → TypedKAt Y ret ⟨fl, vo, vl, am, mem⟩ k →
      TypedKAt Y ret ⟨fl, vo, vl, am, mem⟩ (C.keptPart a keep fs k).1 ∧ TPath Y ret fl vl vo am mem (C.keptPart a keep fs k).2 t
  | [], _, _, hp, hk => ⟨hk, hp⟩
  | .seq rest :: fs, k, _, hp, hk => keptPart_tk (fs := fs) (k := .seq rest k) hp.2 ⟨hp.1, hk⟩
  | .loopWhile c b :: fs, k, _, hp, hk =>
    keptPart_tk (fs := fs) (k := .loopWhile c b k) hp.2 ⟨hp.1.1, hp.1.2.1, hp.1.2.2, hk⟩
  | .loopDo b c :: fs, k, _, hp, hk => keptPart_tk (fs := fs) (k := .loopDo b c k) hp.2 ⟨hp.1, hk⟩
  | .loopFor c st b i :: fs, k, _, hp, hk => keptPart_tk (fs := fs) (k := .loopFor c st b i k) hp.2 ⟨hp.1, hk⟩
  | .endSwitch :: fs, k, _, hp, hk => keptPart_tk (fs := fs) (k := .endSwitch k) hp hk
  | .block xs :: fs, k, _, hp, hk => by
    simp only [C.keptPart]
    cases C.keptOf a keep xs with
    | none => exact ⟨hk, hp⟩
    | some bs => exact keptPart_tk (fs := fs) (k := .endBlock bs k) hp hk

/-- The outermost frame of a typed continuation is typed. -/
theorem TypedK.base {am mem : Bool} {Y : Typed.Ctx} {ret : QualType} (k : C.Cont) : TypedKAt Y ret ⟨fl, vo, vl, am, mem⟩ k → TypedKAt Y ret ⟨fl, vo, vl, am, mem⟩ k.base := by
  induction k with
  | stop => exact id
  | seq _ k ih => exact fun h => ih h.2
  | loopWhile _ _ k ih => exact fun h => ih h.2.2.2
  | loopDo _ _ k ih | loopFor _ _ _ _ k ih | initRest _ _ _ k ih | initSlots _ _ _ k ih => exact fun h => ih h.2
  | endSwitch k ih => exact ih
  | stmtExpr _ _ _ _ _ k ih => exact fun h => ih h.2.2.2.2
  | endBlock _ k ih =>
    cases k with
    | stop => exact fun _ => trivial
    | _ => exact fun h => ih h

omit [Profiles ps] in
theorem ActT.and {a : C.Act} {f g : Typed.Ctx → QualType → Prop} (hf : ActT ps a f) (hg : ActT ps a g) :
    ActT ps a fun Y ret => f Y ret ∧ g Y ret := by
  obtain ⟨P, hP, h₁⟩ := hf
  obtain ⟨P', hP', h₂⟩ := hg
  rw [hP] at hP'; cases hP'
  exact ⟨P, hP, h₁, h₂⟩

theorem enter_same {L : C.Linked} {a a' : C.Act} {m m' : C.Mem} {fs : List C.PathFrame} {k k' : C.Cont}
    (h : C.Enter L a m fs k a' m' k') : a'.unit = a.unit ∧ a'.fn = a.fn ∧ a'.body = a.body := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | seq _ ih | loopWhile _ ih | loopDo _ ih | loopFor _ ih | endSwitch _ ih => exact ih
  | block hal _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := allocLocals_same hal
    exact ⟨ih.1.trans h₁, ih.2.1.trans h₂, ih.2.2.trans h₃⟩

/-- A typed store with a store rule (`C.InitStoreOK`), whose value may be
evaluated out of list order (`C.Step.initEarly`): its value is typed (no
store of the slice is to a bit-field). -/
theorem typed_storeOK {P : Program} {a : C.Act} {ty : QualType} {path : Array SubobjectStep} {e : Ast.Expr}
    (hP : ps[a.unit]? = some P) (hst : Typed.initStep (actY P a) ty (.store path e) fl vl vo am = true)
    (hok : C.InitStoreOK (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) ty path) : Typed.expr (actY P a) e fl vl vo am = true := by
  have hT' : (actY P a).T = Target.x86_64_linux := rfl
  have hP' : (actY P a).P = P := rfl
  rcases hok with ⟨off, sty, hsub⟩ | ⟨off, bf, hbf⟩
  · cases fl <;> cases vl <;> simp only [Typed.initStep] at hst
    all_goals
      rw [hT', hP'] at hst
      rw [comps_of_unit hP, enums_of_unit hP] at hsub
      simp only [srcL] at hsub
      rw [hsub] at hst
      simp only [Bool.and_eq_true] at hst
      exact hst.1.1.1.2
  · cases fl <;> cases vl <;> simp only [Typed.initStep] at hst
    all_goals
      rw [hT', hP'] at hst
      rw [comps_of_unit hP, enums_of_unit hP] at hbf
      simp only [srcL] at hbf
      rw [Progress.bfSubobject_subobject hbf] at hst
      cases hst

theorem typed_null {Y : Typed.Ctx} {ret : QualType} {fl vl : Bool} : Typed.stmt Y ret .null fl vl vo am false mem = true := by
  rw [Typed.stmt]

/-- `TInvAt` without its states of a statement expression at statement
position (`SETAt`): what `TInvAt.cstep₀` proves the steps keep from the
states other than those (`SESpecial`). -/
def TInvAt₀ (ps : List Program) (F : Progress.Flags) : C.State → Prop
  | .stmt s k a stk _ => ActT ps a (fun Y ret => Typed.stmt Y ret s F.fl F.va F.vo F.am false F.mem = true ∧ TypedKAt Y ret F k) ∧
      ∀ f ∈ stk, TypedFAt ps F f
  | .expr e c k a stk _ => ExprTAt ps F e c k a ∧ ∀ f ∈ stk, TypedFAt ps F f
  | .ret _ _ _ stk _ | .wait stk _ => ∀ f ∈ stk, TypedFAt ps F f
  | .wrong | .envWrong | .halted | .trapped | .refused => True
  | .emit _ s => TInvAt₀ ps F s

theorem TInvAt₀.up {F : Progress.Flags} : ∀ {s : C.State}, TInvAt₀ ps F s → TInvAt ps F s
  | .stmt .., h | .ret .., h | .wait .., h | .wrong, h | .envWrong, h | .halted, h | .trapped, h | .refused, h => h
  | .expr .., h => by rcases F with ⟨fl, vo, vl, am, _ | _⟩ <;> exact ⟨.inl h.1, h.2⟩
  | .emit _ s, h => TInvAt₀.up (s := s) h

omit [Profiles ps] in
theorem typedF_internal {e c k a} (h : ExprTAt ps ⟨fl, vo, vl, am, mem⟩ e c k a) : TypedFAt ps ⟨fl, vo, vl, am, mem⟩ (.internal e c k a) := by
  cases mem
  · exact h
  · exact .inl h

omit [Profiles ps] in
theorem typedF_pending {f args hist rt e c k a} (h : ExprTAt ps ⟨fl, vo, vl, am, mem⟩ e c k a) :
    TypedFAt ps ⟨fl, vo, vl, am, mem⟩ (.pending f args hist rt e c k a) := by
  cases mem
  · exact h
  · exact .inl h

/-- The states `TInvAt.cstep₀` steps from: an expression statement whose
expression `Typed.expr` accepts (not only `Typed.memStmt`), and a return
or wait to a caller of `ExprTAt`. It is trivial on every other state
shape. -/
def RegularAt (ps : List Program) (F : Progress.Flags) : C.State → Prop
  | .stmt (.expr E) _ a _ _ => ActT ps a fun Y _ => Typed.expr Y E F.fl F.va F.vo F.am = true
  | .ret _ _ _ (.internal e c k a :: _) _ | .wait (.pending _ _ _ _ e c k a :: _) _ => ExprTAt ps F e c k a
  | _ => True

/-- The statement states where a statement expression at statement
position starts or ends. -/
def SESpecial : C.State → Prop
  | .stmt (.expr E) _ _ _ _ => (Stmt.voidStmtExpr? (.expr E)).isSome
  | .stmt .null (.stmtExpr ..) _ _ _ => True
  | _ => False


/-- A function type `Typed.funTypeOk` admits returns no structure or
union (at either flag and either `vol`). -/
theorem funTypeOk_notComp {es : Array EnumInfo} {f : FunType} {fl vo : Bool} (hf : Typed.funTypeOk es f fl vo = true) :
    ∀ c, f.ret.ty ≠ .composite c := by
  intro c hc
  have h1 := sliceAt_comp (es := es) (vo := vo) hc
  have hs : ∀ v : Bool, (match v with | false => Slice.QualType.slice? es f.ret | true => Slice.QualType.sliceV? es f.ret) =
      Slice.QualType.sliceAt? es v f.ret := by intro v; cases v <;> rfl
  have h2 : Slice.QualType.flt? f.ret = none := by
    revert hc; generalize f.ret = q; obtain ⟨t, q, a⟩ := q
    intro hc; simp only [QualType.ty] at hc; subst hc; rfl
  have h3 : Slice.isVoidTy f.ret = false := by
    revert hc; generalize f.ret = q; obtain ⟨t, q, a⟩ := q
    intro hc; simp only [QualType.ty] at hc; subst hc; rfl
  have h1' := hs vo ▸ h1
  cases fl <;> cases vo <;> simp_all [Typed.funTypeOk, Typed.sigTyOk]

/-- Nor one `Typed.funTypeOkV` admits, at `vla := true` (`Progress.funTypeV_ret`). -/
theorem funTypeOkV_notComp {es : Array EnumInfo} {f : FunType} {fl : Bool} (hf : Typed.funTypeOkV es f fl = true) :
    ∀ c, f.ret.ty ≠ .composite c := by
  intro c hc
  have h1 := sliceAt_comp (es := es) (vo := false) hc
  have h2 : Slice.QualType.flt? f.ret = none := by
    revert hc; generalize f.ret = q; obtain ⟨t, q, a⟩ := q
    intro hc; simp only [QualType.ty] at hc; subst hc; rfl
  have h3 : Slice.isVoidTy f.ret = false := by
    revert hc; generalize f.ret = q; obtain ⟨t, q, a⟩ := q
    intro hc; simp only [QualType.ty] at hc; subst hc; rfl
  rcases Progress.funTypeV_ret hf with h | h | h <;> simp_all

/-- The operand of a typed `return e;` has typing facts (`SrcTAt`): a
value's (`Typed.expr`), or, returning `x` of a result returned in memory
(`Typed.retMem`), those of the right operand of a structure assignment
(`AggSrcT`). -/
theorem srcT_of_typedRet {am mem : Bool} {Y : Typed.Ctx} {ret : QualType} {e : Ast.Expr} {fl vl vo : Bool}
    (h : Typed.stmt Y ret (.ret (some e)) fl vl vo am false mem = true) : SrcTAt Y ⟨fl, vo, vl, am, mem⟩ e := by
  have hm : Typed.retMem Y ret e = true → SrcTAt Y ⟨fl, vo, vl, am, mem⟩ e := by
    intro hm
    unfold Typed.retMem at hm
    split at hm
    · rename_i x xt _ _ cf fe rp t _ _
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨k, hk⟩ := C.comp_of_retInMem hm.1.1.1.1
      refine .inr (.inr (.inr (.inl ⟨_, cf, fe, rp, t, _, _, k, rfl, hm.2.trans hk, ?_⟩)))
      simp only [Typed.lvalue]
      exact Option.isSome_of_any hm.1.1.1.2
    · cases hm
  cases fl <;> cases vo <;> simp only [Typed.stmt, Bool.or_eq_true, Bool.and_eq_true] at h <;>
    rcases h with h | h
  all_goals first | exact .inl h.1.1 | exact hm h

/-- The progress invariant's expression is good (`Progress.GR`) when the
typing invariant's is typed. -/
theorem gr_of_typed {am mem : Bool} {L : C.Linked} {fl' vo' va' am' mem' : Bool} {P : Program} {a : C.Act} {B : List String} {Y : Typed.Ctx} {e : C.RExpr} {c : C.ExprCont}
    (h : Progress.GR L a e ∨ Progress.SEAt ⟨fl', vo', va', am', mem'⟩ P a B e c) (ht : TRAt Y ⟨fl, vo, vl, am, mem⟩ e) : Progress.GR L a e := by
  rcases h with h | ⟨-, E, body, hp, hv, -⟩
  · exact h
  · exact (not_TR_sePre hp hv ht).elim
/-- An atomic operation's result is a value. -/
theorem atomicStep_val {X : C.Ctx} {r r' : C.RExpr} {m m' : C.Mem} {acc : C.AtomicAcc} (h : C.AtomicStep X r m acc r' m') :
    ∃ v fp, r' = C.RExpr.val v fp := by
  cases h <;> exact ⟨_, _, rfl⟩

/-- So is a volatile atomic access's. -/
theorem atomicVolStep_val {L : C.Linked} {a : C.Act} {r r' : C.RExpr} {m m' : C.Mem} {ev : C.Event}
    (h : C.AtomicVolStep L a r m ev r' m') : ∃ v fp, r' = C.RExpr.val v fp := by
  cases h <;> exact atomicStep_val ‹_›


/-- The typing facts of a redex in a context (`TRAt.of_plug`). -/
theorem trAt_redex {Y : Typed.Ctx} {F : Progress.Flags} {e r r' e' : C.RExpr} (hp : C.Plug e r r' e') (h : TRAt Y F e) :
    TRAt Y F r := by
  induction hp with
  | here => exact h
  | kid hi _ ih => cases h with | op _ hk => exact ih (hk _ (List.mem_of_getElem? hi))
  | seqd _ ih => cases h with | seqd _ hr => exact ih hr
  | pend _ ih => cases h with | pend _ hr => exact ih hr

/-- A call of a typed runtime expression returns no structure or union:
`Typed.expr` types a call through `Typed.funTypeOk`; a call returned in
memory is typed only as a statement (`Typed.memStmt`), which `TRAt`
does not cover. -/
theorem trAt_call_notComp {Y : Typed.Ctx} {F : Progress.Flags} {e r' e' : C.RExpr} {fn args fty gen ty kids}
    (ht : TRAt Y F e) (hp : C.Plug e (.op (.call fn args fty gen) ty kids) r' e') :
    ∀ c, fty.ret.ty ≠ .composite c := by
  have hr : TRAt Y F (.op (.call fn args fty gen) ty kids) := trAt_redex hp ht
  obtain ⟨fl, vo, vl, am, mem⟩ := F
  cases hr with
  | op hs _ =>
    obtain ⟨c', l', h | h | h | ⟨_, _, _, _, _, _, _, _, heq, -⟩ | ⟨⟨⟩, -⟩⟩ := hs
    · cases vl
      · have hft : Typed.funTypeOk Y.P.enums (Frontend.Slice.callType fty args) fl vo = true := by
          cases fl <;> simp only [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node',
            Bool.and_eq_true, and_assoc] at h <;> exact h.2.1
        exact Frontend.Slice.callType_ret fty args ▸ funTypeOk_notComp hft
      · have hft : Typed.funTypeOkV Y.P.enums (Frontend.Slice.callType fty args) fl = true := by
          cases fl <;> simp only [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node',
            Bool.and_eq_true, and_assoc] at h <;> exact h.2.1
        exact Frontend.Slice.callType_ret fty args ▸ funTypeOkV_notComp hft
    · cases fl <;> simp [Typed.lvalue] at h
    · simp [Typed.callee] at h
    · cases heq

/-- A call of the full expression of a state of the typing invariant
returns no structure or union (`trAt_call_notComp`; a statement
expression's pre- and post-statements make no call). -/
theorem tinv_call_notComp {ps : List Program} {e c k a stk m} {r' e' : C.RExpr} {fn args fty gen ty kids}
    (ht : TInvAt ps ⟨fl, vo, vl, am, false⟩ (.expr e c k a stk m)) (hp : C.Plug e (.op (.call fn args fty gen) ty kids) r' e') :
    ∀ c, fty.ret.ty ≠ .composite c := by
  rcases ht.1 with ⟨P, -, ht, -, -⟩ | ⟨-, P, -, -, ⟨E, body, hpre, -, -⟩ | hpost⟩
  · exact trAt_call_notComp ht hp
  · exact absurd rfl (sePre_pos hpre hp).not_call
  · exact absurd rfl (sePost_pos hpost hp).not_call

/-- No state of the typing invariant calls a function internally whose
result is returned in memory (`CallStep.internalMem`): the call returns
no structure or union (`tinv_call_notComp`), and neither, by the
compatibility of the types, does the definition it enters. -/
theorem no_internalMem {ps : List Program} {L : C.Linked} {e c k a stk m fn args fty gen ty kids r' e' u}
    {d : FunctionDecl}
    (ht : TInvAt ps ⟨fl, vo, vl, am, false⟩ (.expr e c k a stk m))
    (hp : C.Plug e (.op (.call fn args fty gen) ty kids) r' e')
    (hc : L.CompatTy u a.unit (.function d.type) (.function fty))
    (hr : C.retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = true) : False := by
  rw [C.retInMem_of_notComp (Progress.compat_ret_notComp hc (tinv_call_notComp ht hp))] at hr; cases hr

/-- Nor a call out whose result is returned in memory
(`CallStep.externalMem`, `CallStep.placeMemRefused`). -/
theorem no_externalMem {ps : List Program} {T : Target} {cs es} {e c k a stk m fn args fty gen ty kids r' e'}
    (ht : TInvAt ps ⟨fl, vo, vl, am, false⟩ (.expr e c k a stk m))
    (hp : C.Plug e (.op (.call fn args fty gen) ty kids) r' e')
    (hr : C.retInMem T cs es fty.ret.ty = true) : False := by
  rw [C.retInMem_of_notComp (tinv_call_notComp ht hp)] at hr; cases hr

/-- No state of the typing invariant has temporaries (`TypedCAt`): a call
returned in memory is outside the slice. -/
theorem tinv_no_tmps {ps : List Program} {e bs c k a stk m}
    (ht : TInvAt ps ⟨fl, vo, vl, am, false⟩ (.expr e (.tmps bs c) k a stk m)) : False := by
  rcases ht.1 with ⟨_, -, -, hc, -⟩ | ⟨h, -⟩
  · exact hc
  · cases h


theorem TInvAt.cstep₀ {F : Progress.Flags} (hT : ∀ P ∈ ps, Typed.checkAt F.fl P F.va F.vo F.am false F.mem = true) {E : C.EnvSpec}
    {log : List C.Event} {s s' : C.State} {l}
    (h : C.Step (srcL ps) E log s l s') (hsi : Progress.SInvAt F (srcL ps) s) (hs : TInvAt₀ ps F s)
    (hn : ¬ SESpecial s) (hx : RegularAt ps F s) (hvv : F.va = true → F.vo = false ∧ F.am = false := by simp) :
    TInvAt₀ ps F s' := by
  obtain ⟨fl, vo, vl, am, mem⟩ := F
  dsimp only at hT hvv
  cases h with
  | nullSeq =>
    exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => by
      simp only [TypedKAt, Typed.stmtList, Bool.and_eq_true] at h; exact ⟨h.1.1, h.1.2, h.2⟩, hs.2⟩
  | nullSeqEnd => exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => ⟨h₁, h.2⟩, hs.2⟩
  | nullEnd => exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => ⟨h₁, h⟩, hs.2⟩
  | nullWhile => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨stmt_while_of h.1 h.2.1 h.2.2.1, h.2.2.2⟩, hs.2⟩
  | nullDo => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨.src (.inl (stmt_doWhile h.1).1), h.1, h.2⟩, hs.2⟩
  | nullForStep => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨.src (.inl ((stmt_for h.1).2.1 _ rfl)), h.1, h.2⟩, hs.2⟩
  | nullFor => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨h.1, h.2⟩, hs.2⟩
  | nullStop => exact hs.2
  | @exprS e =>
    simp only [RegularAt] at hx
    exact ⟨(hs.1.and hx).mono fun _ _ ⟨⟨_, h⟩, hx⟩ => ⟨.src (.inl hx), trivial, h⟩, hs.2⟩
  | @block xs body _ _ _ _ _ _ _ hal =>
    refine ⟨ActT.congr (hs.1.mono fun _ _ ⟨h₁, h⟩ => ⟨typed_null, ?_, h⟩) (allocLocals_same hal), hs.2⟩
    cases body
    simp only [Typed.stmt, Typed.stmts, Bool.and_eq_true] at h₁; exact h₁.2
  | blockUB => trivial
  | trap => trivial
  -- The VLA statements are typed at `vla := true` only; there the
  -- storage statements are excluded by the progress invariant's guard
  -- (`Progress.Stmt.hasVlaStore`).
  | vlaAllocS | vlaFreeS | vlaExitS =>
    obtain ⟨-, -, P, B, -, hg, -⟩ := hsi
    cases vl <;> simp [Progress.GoodSAt, Typed.stmt, Progress.Stmt.hasVlaStore] at hg
  | vlaBoundS =>
    cases vl
    · obtain ⟨-, -, P, B, -, hg, -⟩ := hsi
      simp [Progress.GoodSAt, Typed.stmt] at hg
    · obtain ⟨⟨P, hP, h₁, h⟩, hf⟩ := hs
      simp only [Typed.stmt, Bool.and_eq_true] at h₁
      exact ⟨⟨P, hP, .src (.inl h₁.1.2), rfl, h⟩, hf⟩
  | vmDeclS | vmStaticS =>
    cases vl
    · obtain ⟨-, -, P, B, -, hg, -⟩ := hsi
      simp [Progress.GoodSAt, Typed.stmt] at hg
    · exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨typed_null, h⟩, hs.2⟩
  | vlaBoundV =>
    cases vl
    · obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hsi
      exact hc.elim (fun h => absurd h.1 (by simp)) (fun h => nomatch h.1)
    · obtain ⟨⟨P, hP, -, -, h⟩, hf⟩ := hs
      exact ⟨⟨P, hP, typed_null, h⟩, hf⟩
  | vlaAllocV =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hsi
    exact hc.elim (fun h => h.elim) (fun h => nomatch h.1)
  | vlaBoundUB | vlaAllocUB | allocaUB => trivial
  | alloca _ hb _ hp =>
    obtain ⟨-, -, P, B, -, he, -⟩ := hsi
    have ht₀ := hs.1
    obtain ⟨_, _, ht₀, -⟩ := ht₀
    replace he := gr_of_typed he ht₀
    exact (Progress.not_GR_alloca hb (Progress.plugRet_GR hp he).1).elim
  | @initS x steps _ a _ _ _ lv _ hlv =>
    obtain ⟨⟨P, hP, h₁, h⟩, hf⟩ := hs
    refine ⟨⟨P, hP, typed_null, ?_, h⟩, hf⟩
    have hv : (actY P a).varTy x = some lv.type := by
      unfold C.Act.localVar at hlv
      simp only [Typed.Ctx.varTy, actY, hlv, Option.map_some]
    simp only [Typed.stmt, hv, List.all_eq_true] at h₁
    exact fun st hst => h₁ st (List.mem_append_right _ hst)
  | @initAgg x steps _ a _ _ _ lv _ _ _ hlv =>
    obtain ⟨⟨P, hP, h₁, h⟩, hf⟩ := hs
    refine ⟨⟨P, hP, typed_null, ?_, h⟩, hf⟩
    have hv : (actY P a).varTy x = some lv.type := by
      unfold C.Act.localVar at hlv
      simp only [Typed.Ctx.varTy, actY, hlv, Option.map_some]
    simp only [Typed.stmt, hv, List.all_eq_true] at h₁
    exact fun st hst => h₁ st (List.mem_append_right _ hst)
  | initNil => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨typed_null, h.2⟩, hs.2⟩
  | @initStore b ty path e rest k a stk m off sty hsub =>
    obtain ⟨⟨P, hP, h₁, h⟩, hf⟩ := hs
    refine ⟨⟨P, hP, .src (.inl ?_), trivial, fun st hst => h.1 st (List.mem_cons_of_mem _ hst), h.2⟩, hf⟩
    have := h.1 _ (List.mem_cons_self ..)
    cases fl <;> cases vl <;> simp only [Typed.initStep] at this
    all_goals
      have hT' : (actY P a).T = Target.x86_64_linux := rfl
      have hP' : (actY P a).P = P := rfl
      rw [hT', hP'] at this
      rw [comps_of_unit hP, enums_of_unit hP] at hsub
      simp only [srcL] at hsub
      rw [hsub] at this
      simp only [Bool.and_eq_true] at this
      exact this.1.1.1.2
  | @initStoreBF b ty path e rest k a stk m off bf hbf =>
    -- No store step of the slice is to a bit-field (`Typed.initStep`).
    obtain ⟨⟨P, hP, h₁, h⟩, hf⟩ := hs
    have := h.1 _ (List.mem_cons_self ..)
    cases fl <;> cases vl <;> simp only [Typed.initStep] at this
    all_goals
      have hT' : (actY P a).T = Target.x86_64_linux := rfl
      have hP' : (actY P a).P = P := rfl
      rw [hT', hP'] at this
      rw [comps_of_unit hP, enums_of_unit hP] at hbf
      simp only [srcL] at hbf
      rw [Progress.bfSubobject_subobject hbf] at this
      cases this
  | initZeroBF =>
    exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨typed_null, fun st hst => h.1 st (List.mem_cons_of_mem _ hst), h.2⟩, hs.2⟩
  | initZero =>
    exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨typed_null, fun st hst => h.1 st (List.mem_cons_of_mem _ hst), h.2⟩, hs.2⟩
  | initZeroVol =>
    exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨typed_null, fun st hst => h.1 st (List.mem_cons_of_mem _ hst), h.2⟩,
      typedF_recordEv hs.2 _⟩
  | @initZeroSplit b ty path rest k a stk m off sty q n hsub _ hv =>
    -- No zero step of the slice has a volatile part (`Typed.initStep`).
    obtain ⟨⟨P, hP, h₁, h⟩, hf⟩ := hs
    have := h.1 _ (List.mem_cons_self ..)
    cases fl <;> cases vl <;> simp only [Typed.initStep] at this
    all_goals
      have hT' : (actY P a).T = Target.x86_64_linux := rfl
      have hP' : (actY P a).P = P := rfl
      rw [hT', hP'] at this
      rw [comps_of_unit hP, enums_of_unit hP] at hsub
      simp only [srcL] at hsub
      rw [hsub] at this
      rcases hv with hv | hv
      · simp [hv] at this
      · rw [comps_of_unit hP] at hv
        try simp only [srcL] at hv
        simp [hv] at this
  | initString =>
    exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨typed_null, fun st hst => h.1 st (List.mem_cons_of_mem _ hst), h.2⟩, hs.2⟩
  -- The order of an initialiser list's values (issue #688).
  | @initEarly b ty s₀ s₁ rest pre path e post k a stk m heq hok _ =>
    obtain ⟨⟨P, hP, -, h⟩, hf⟩ := hs
    have hrest : ∀ st ∈ pre ++ .store path e :: post, Typed.initStep (actY P a) ty st fl vl vo am = true := fun st hst =>
      h.1 st (heq ▸ hst)
    have hst := hrest _ (List.mem_append_right _ (List.mem_cons_self ..))
    refine ⟨⟨P, hP, .src (.inl (typed_storeOK hP hst hok)), ⟨fun sl hsl => ?_, hst⟩, h.2⟩, hf⟩
    rcases List.mem_append.1 hsl with hsl | hsl
    · obtain ⟨st, hst', rfl⟩ := List.mem_map.1 hsl
      exact hrest st (List.mem_append_left _ hst')
    · obtain ⟨st, hst', rfl⟩ := List.mem_map.1 hsl
      exact hrest st (List.mem_append_right _ (List.mem_cons_of_mem _ hst'))
  | @initSlotsEarly b ty sl₀ sl₁ rest pre path e post k a stk m heq hok _ =>
    obtain ⟨⟨P, hP, -, h⟩, hf⟩ := hs
    have hrest : ∀ sl ∈ pre ++ .step (.store path e) :: post, Typed.initStep (actY P a) ty (slotStep sl) fl vl vo am = true :=
      fun sl hsl => h.1 sl (heq ▸ hsl)
    have hst : Typed.initStep (actY P a) ty (.store path e) fl vl vo am = true :=
      hrest _ (List.mem_append_right _ (List.mem_cons_self ..))
    refine ⟨⟨P, hP, .src (.inl (typed_storeOK hP hst hok)), ⟨fun sl hsl => ?_, hst⟩, h.2⟩, hf⟩
    rcases List.mem_append.1 hsl with hsl | hsl
    · exact hrest sl (List.mem_append_left _ hsl)
    · exact hrest sl (List.mem_append_right _ (List.mem_cons_of_mem _ hsl))
  | initHoldV =>
    obtain ⟨⟨P, hP, -, ⟨hsl, hst⟩, hk⟩, hf⟩ := hs
    refine ⟨⟨P, hP, typed_null, fun sl h => ?_, hk⟩, hf⟩
    rcases List.mem_append.1 h with h | h
    · exact hsl sl (List.mem_append_left _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact hst
      · exact hsl sl (List.mem_append_right _ h)
  | initSlotsStep =>
    obtain ⟨⟨P, hP, -, h⟩, hf⟩ := hs
    refine ⟨⟨P, hP, typed_null, ⟨fun st hst => ?_, fun sl hsl => h.1 sl (List.mem_cons_of_mem _ hsl), h.2⟩⟩, hf⟩
    rw [List.mem_singleton] at hst
    subst hst
    exact h.1 _ (List.mem_cons_self ..)
  | initSlotsHeld =>
    obtain ⟨⟨P, hP, -, h⟩, hf⟩ := hs
    exact ⟨⟨P, hP, .val, trivial, fun sl hsl => h.1 sl (List.mem_cons_of_mem _ hsl), h.2⟩, hf⟩
  | initSlotsHeldBF =>
    obtain ⟨⟨P, hP, -, h⟩, hf⟩ := hs
    exact ⟨⟨P, hP, .val, trivial, fun sl hsl => h.1 sl (List.mem_cons_of_mem _ hsl), h.2⟩, hf⟩
  | @initSlotsSplit b ty path rest k a stk m off sty q n hsub _ hv =>
    obtain ⟨⟨P, hP, h₁, h⟩, hf⟩ := hs
    have := h.1 _ (List.mem_cons_self ..)
    simp only [slotStep] at this
    cases fl <;> cases vl <;> simp only [Typed.initStep] at this
    all_goals
      have hT' : (actY P a).T = Target.x86_64_linux := rfl
      have hP' : (actY P a).P = P := rfl
      rw [hT', hP'] at this
      rw [comps_of_unit hP, enums_of_unit hP] at hsub
      simp only [srcL] at hsub
      rw [hsub] at this
      rcases hv with hv | hv
      · simp [hv] at this
      · rw [comps_of_unit hP] at hv
        try simp only [srcL] at hv
        simp [hv] at this
  | initSlotsNil => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨typed_null, h.2⟩, hs.2⟩
  | iteS =>
    exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => have h' := stmt_ite h₁; ⟨.src (.inl h'.1), ⟨h'.2.1, h'.2.2⟩, h⟩, hs.2⟩
  | whileS =>
    exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => have h' := stmt_while h₁; ⟨.src (.inl h'.1), h', h⟩, hs.2⟩
  | doS => exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => ⟨(stmt_doWhile h₁).2.2, h₁, h⟩, hs.2⟩
  | forS => exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => ⟨.src (.inl ((stmt_for h₁).1 _ rfl).1), h₁, h⟩, hs.2⟩
  | forNone => exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => ⟨(stmt_for h₁).2.2, h₁, h⟩, hs.2⟩
  | breakS hb => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨typed_null, typedK_breakOut hb h⟩, hs.2⟩
  | continueS hb => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨typed_null, typedK_continueAt hb h⟩, hs.2⟩
  | switchS =>
    exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => by
      simp only [Typed.stmt, Bool.and_eq_true] at h₁
      exact ⟨.src (.inl h₁.1.1.1), h₁.1.2, h⟩, hs.2⟩
  | caseS | defaultS => exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => ⟨by simpa [Typed.stmt] using h₁, h⟩, hs.2⟩
  | labelS => exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => ⟨by simpa [Typed.stmt] using h₁, h⟩, hs.2⟩
  | @gotoLeave l k a stk m fs t k₁ rest hseek hkp _ =>
    obtain ⟨sym, hd⟩ := hsi.2.1.defn
    have hb := (tinv_entryIf (F := ⟨fl, vo, vl, am, mem⟩) hT hd rfl rfl rfl [] hvv).mono fun _ _ h => h.1
    exact ⟨(hs.1.and hb).mono fun _ _ ⟨⟨_, hk⟩, hbt⟩ => by
      have := keptPart_tk (a := a) (keep := k.scopes) (seek_tpath _ hbt hseek) (TypedK.base _ hk)
      rw [hkp] at this
      exact ⟨by rw [Typed.stmt], this.1⟩, hs.2⟩
  | @gotoS l k a stk m fs t k₁ rest a' m' k' hseek hkp _ hen =>
    obtain ⟨sym, hd⟩ := hsi.2.1.defn
    have hb := (tinv_entryIf (F := ⟨fl, vo, vl, am, mem⟩) hT hd rfl rfl rfl [] hvv).mono fun _ _ h => h.1
    exact ⟨ActT.congr ((hs.1.and hb).mono fun _ _ ⟨⟨_, hk⟩, hbt⟩ => by
      have := keptPart_tk (a := a) (keep := k.scopes) (seek_tpath _ hbt hseek) (TypedK.base _ hk)
      rw [hkp] at this
      exact (enter_typed hen this.2 this.1).symm) (enter_same hen), hs.2⟩
  | gotoUB | switchEnterUB | switchUB => trivial
  | gotoInLeave hf _ _ | gotoInS hf _ _ _ =>
    obtain ⟨-, -, P, B, -, -, hk⟩ := hsi
    replace hk := Progress.goodK_of hk (by rintro ⟨-, h⟩; cases h)
    rw [Progress.goodK_seekIn hk] at hf; cases hf
  | gotoInUB | stmtExprUB => trivial
  | stmtExprS _ hp _ =>
    obtain ⟨P, hP, ht, -⟩ := hs.1
    cases (plug_TR hp ht).1 with
    | src h => exact (not_srcT_stmtExpr h).elim
  | stmtExprEnd | stmtExprVoid => exact (hn trivial).elim
  | stmtExprVal | stmtExprLoc =>
    obtain ⟨_, _, P, B, _, _, _, _, hc, _⟩ := hsi
    exact hc.elim (fun h => h.elim) (fun h => nomatch h.1)
  | nullSwitch => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨typed_null, h⟩, hs.2⟩
  | initIndet | pragmaS => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨typed_null, h⟩, hs.2⟩
  | retNoreturnUB | initNullptrUB | extRetNoreturnUB => trivial
  | switchSkip => exact ⟨hs.1.mono fun _ _ ⟨_, _, h⟩ => ⟨typed_null, h⟩, hs.2⟩
  | switchV hsel hen =>
    exact ⟨ActT.congr (hs.1.mono fun _ _ ⟨_, hc, h⟩ => (enter_typed hen (selectCase_tpath hc hsel) h).symm)
      (enter_same hen), hs.2⟩
  | retNone => exact hs.2
  | retSome =>
    obtain ⟨P, hP, h₁, h⟩ := hs.1
    exact ⟨⟨P, hP, .src (srcT_of_typedRet h₁), fun _ he => by cases he; exact h₁, h⟩, hs.2⟩
  | exprStep _ hp hr =>
    obtain ⟨⟨P, hP, ht, hc, hk⟩, hf⟩ := hs
    exact ⟨⟨P, hP, RStepA.tr ⟨_, _, hp, hr⟩ ht, hc.notSrc (RStepA.notSrc ⟨_, _, hp, hr⟩ ht), hk⟩, hf⟩
  | @vol _ _ r' _ _ _ _ _ _ _ _ _ hp hv =>
    -- A volatile access leaves a value: typed, as every value is.
    have hval : ∃ v fp, r' = C.RExpr.val v fp := by cases hv <;> exact ⟨_, _, rfl⟩
    obtain ⟨v, fp, hv'⟩ := hval
    subst hv'
    obtain ⟨⟨P, hP, hr, hc, hk⟩, hf⟩ := hs
    exact ⟨⟨P, hP, (plug_TR hp hr).2 .val (fun _ h => by cases h), hc.notSrc (plug_notSrc hp (fun _ h => by cases h)), hk⟩,
      typedF_recordEv hf _⟩
  | volUB => trivial
  | @volRMW _ _ r' _ _ _ _ _ _ _ evs _ _ hp hv =>
    -- A volatile read-modify-write leaves a value: typed, as every value is.
    have hval : ∃ v fp, r' = C.RExpr.val v fp := by cases hv <;> exact ⟨_, _, rfl⟩
    obtain ⟨v, fp, hv'⟩ := hval
    subst hv'
    obtain ⟨⟨P, hP, hr, hc, hk⟩, hf⟩ := hs
    exact ⟨⟨P, hP, (plug_TR hp.plug hr).2 .val (fun _ h => by cases h),
      hc.notSrc (plug_notSrc hp.plug (fun _ h => by cases h)), hk⟩, typedF_foldlRecordEv evs hf⟩
  | volRMWUB | volRMWReadConflictUB | asmVolRMWConflictUB | asmVolRMWConflictTmpsUB => trivial
  | @atomic _ _ r' _ _ _ _ _ _ _ _ _ hp _ ha =>
    -- An atomic operation leaves a value (`atomicStep_val`): typed, as every value is.
    obtain ⟨v, fp, rfl⟩ := atomicStep_val ha
    obtain ⟨⟨P, hP, hr, hc, hk⟩, hf⟩ := hs
    exact ⟨⟨P, hP, (plugRet_TR hp hr).2 .val (fun _ h => by cases h), hc.notSrc (plugRet_notSrc hp (fun _ h => by cases h)), hk⟩,
      hf⟩
  | @atomicVol _ _ r' _ _ _ _ _ _ _ _ _ hp hv =>
    -- So does a volatile one, which records its event.
    obtain ⟨v, fp, rfl⟩ := atomicVolStep_val hv
    obtain ⟨⟨P, hP, hr, hc, hk⟩, hf⟩ := hs
    exact ⟨⟨P, hP, (plugRet_TR hp hr).2 .val (fun _ h => by cases h), hc.notSrc (plugRet_notSrc hp (fun _ h => by cases h)), hk⟩,
      typedF_recordEv hf _⟩
  | atomicUB | atomicVolUB | atomicHitUB | atomicUBSome => trivial
  | exprUB | exprUBSome | exprConflictUB | callUB | callPreUB | callPreCompUB => trivial
  | call _ hc =>
    cases hc with
    | placeRefused | placeMemRefused => trivial
    | internalVol hp _ _ _ _ _ _ hdef _ _ _ _ hv _ hb =>
      -- A function with volatile parameters is entered by `volEntry` (`tinv_volEntry`).
      refine ⟨ActT.congr (tinv_volEntry (F := ⟨fl, vo, vl, am, mem⟩) hT hdef hv rfl rfl rfl _ hvv) (bindParams_same hb), typedF_cons ?_ hs.2⟩
      exact typedF_internal <| ExprT.plug hs.1 hp (hr := fun _ => .hole) (fun _ h => nomatch h)
    | internalVa hp _ _ _ _ _ _ hdef _ _ _ _ _ hb =>
      have hsame := bindParams_same hb
      refine ⟨ActT.congr (tinv_entryIf (F := ⟨fl, vo, vl, am, mem⟩) hT hdef rfl rfl rfl _ hvv) hsame, typedF_cons ?_ hs.2⟩
      exact typedF_internal <| ExprT.plug hs.1 hp (hr := fun _ => .hole) (fun _ h => nomatch h)
    | internal hp _ _ _ _ _ _ hdef _ _ _ _ _ _ hb =>
      have hsame := bindParams_same hb
      refine ⟨ActT.congr (tinv_entry (F := ⟨fl, vo, vl, am, mem⟩) hT hdef rfl rfl rfl _ hvv) hsame, typedF_cons ?_ hs.2⟩
      exact typedF_internal <| ExprT.plug hs.1 hp (hr := fun _ => .hole) (fun _ h => nomatch h)
    -- The slice admits no internal call returned in memory.
    | internalMem hp _ _ _ _ _ _ _ _ hcmp _ _ _ hr | internalMemVol hp _ _ _ _ _ _ _ _ hcmp _ _ _ hr =>
      obtain ⟨_, _, ht₀, -⟩ := hs.1
      rw [C.retInMem_of_notComp (Progress.compat_ret_notComp hcmp (trAt_call_notComp ht₀ hp))] at hr; cases hr
    | external hp =>
      exact typedF_cons (typedF_pending (ExprT.plug hs.1 hp (hr := fun _ => .hole) (fun _ h => nomatch h))) hs.2
    -- Nor a call out returned in memory.
    | externalMem hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
      obtain ⟨_, _, ht₀, -⟩ := hs.1
      rw [C.retInMem_of_notComp (trAt_call_notComp ht₀ hp)] at hr; cases hr
  | discardV | discardL => exact ⟨hs.1.mono fun _ _ ⟨_, _, h⟩ => ⟨typed_null, h⟩, hs.2⟩
  | @iteV v fp t e =>
    exact ⟨hs.1.mono fun _ _ ⟨_, hc, h⟩ => ⟨by split <;> first | exact hc.1 | exact hc.2, h⟩, hs.2⟩
  | whileV =>
    split
    · exact ⟨hs.1.mono fun _ _ ⟨_, hc, h⟩ => ⟨hc.2.2, hc.1, hc.2.1, hc.2.2, h⟩, hs.2⟩
    · exact ⟨hs.1.mono fun _ _ ⟨_, _, h⟩ => ⟨typed_null, h⟩, hs.2⟩
  | doV =>
    split
    · exact ⟨hs.1.mono fun _ _ ⟨_, hc, h⟩ => ⟨hc, h⟩, hs.2⟩
    · exact ⟨hs.1.mono fun _ _ ⟨_, _, h⟩ => ⟨typed_null, h⟩, hs.2⟩
  | forV =>
    split
    · exact ⟨hs.1.mono fun _ _ ⟨_, hc, h⟩ => ⟨(stmt_for hc).2.2, hc, h⟩, hs.2⟩
    · exact ⟨hs.1.mono fun _ _ ⟨_, _, h⟩ => ⟨typed_null, h⟩, hs.2⟩
  | forStepV => exact ⟨hs.1.mono fun _ _ ⟨_, hc, h⟩ => ⟨hc, h⟩, hs.2⟩
  | condUB | retMissingUB | initUB | initVolUB | initVolCplxUB => trivial
  | retV => exact hs.2
  | initV => exact ⟨hs.1.mono fun _ _ ⟨_, _, h⟩ => ⟨typed_null, h⟩, hs.2⟩
  | initNullptr => exact ⟨hs.1.mono fun _ _ ⟨_, _, h⟩ => ⟨typed_null, h⟩, hs.2⟩
  | initBFV => exact ⟨hs.1.mono fun _ _ ⟨_, _, h⟩ => ⟨typed_null, h⟩, hs.2⟩
  | initBFIndet => exact ⟨hs.1.mono fun _ _ ⟨_, _, h⟩ => ⟨typed_null, h⟩, hs.2⟩
  | initBFUB => trivial
  | initVol => exact ⟨hs.1.mono fun _ _ ⟨_, _, h⟩ => ⟨typed_null, h⟩, typedF_recordEv hs.2 _⟩
  | initAggV => exact ⟨hs.1.mono fun _ _ ⟨_, _, h⟩ => ⟨typed_null, h⟩, hs.2⟩
  | initAggUB | exprAggUB => trivial
  | retInternal _ _ hp =>
    exact ⟨ExprT.plugRet (show ExprTAt .. from hx) hp (hr := fun _ => .val) (fun _ h => nomatch h),
      fun f hf => hs f (List.mem_cons_of_mem _ hf)⟩
  | retInternalMem | retInternalMemMissing =>
    exact ⟨ExprT.plugRet (show ExprTAt .. from hx) ‹C.PlugRet _ _ _ _› (hr := fun _ => .val)
        (fun _ h => nomatch h),
      fun f hf => hs f (List.mem_cons_of_mem _ hf)⟩
  -- No slice state has temporaries (`TypedCAt`).
  | tmpsEnd =>
    obtain ⟨_, -, -, hc, -⟩ := hs.1
    exact hc.elim
  | retIndetUB | retOutUB | retOutShareUB | retOutRefused | retOutMemRefused | retOutMemMissingRefused
    | retOutMemShareUB | retOutMemMissingShareUB | retOutMemGone => trivial
  | retOut | retOutMem | retOutMemMissing => exact typedF_recordEv hs _
  | extRet _ _ _ hp =>
    exact ⟨ActT.congr (ExprT.plugRet (show ExprTAt .. from hx) hp (hr := fun _ => .val)
        (fun _ h => nomatch h)) ⟨rfl, rfl, rfl⟩,
      fun f hf => hs f (List.mem_cons_of_mem _ hf)⟩
  | callInVol _ ht _ _ _ hv hb =>
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    exact ⟨ActT.congr (tinv_volEntry (F := ⟨fl, vo, vl, am, mem⟩) hT hdef hv rfl rfl rfl _ hvv) (bindParams_same hb), typedF_recordEv hs _⟩
  | callIn _ ht _ _ _ _ hb =>
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    exact ⟨ActT.congr (tinv_entry (F := ⟨fl, vo, vl, am, mem⟩) hT hdef rfl rfl rfl _ hvv) (bindParams_same hb), typedF_recordEv hs _⟩
  | callInUB | exit | abort | envBad => trivial
  | emitCons | emitNil => exact hs
  | envIdle => exact hs
  | initZeroVolUB | initZeroBFUB | envPlaceUB => trivial
  -- Inline assembly: the units the invariant holds of have no `asm` (`Typed`).
  | asmS | asmS0 => simp [Progress.SInvAt, Progress.GoodSAt, Typed.stmt] at hsi
  | asmNext | asmEnter => simp [Progress.SInvAt, Progress.GoodCAt, Progress.RetMemAt] at hsi
  | asmRet | asmStep => exact ((hs _ (List.mem_cons_self ..)) : False).elim
  | asmIdle => exact hs
  | asmConflictUB | asmConflictTmpsUB | asmUB | asmVolUB | asmS0UB | asmPlaceUB | asmS0PlaceUB | asmStoreUB | asmRetVolUB | asmBad | asmTrap => trivial
  | @envStep f args hist rt e c k a stk m ops m₁ =>
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hs (.pending f args hist rt e c k a) List.mem_cons_self
    · exact hs g (List.mem_cons_of_mem _ hg)

omit [Profiles ps] in
/-- At `mem := false`, the expressions of the typing invariant's
expression statements are accepted by `Typed.expr`
(`typed_stmt_expr_noMem`), and its callers are of `ExprTAt`. -/
theorem regular_false {s : C.State} (hs : TInvAt₀ ps ⟨fl, vo, vl, am, false⟩ s) (hn : ¬ SESpecial s) : RegularAt ps ⟨fl, vo, vl, am, false⟩ s := by
  cases s with
  | stmt st k a stk m =>
    cases st with
    | expr E =>
      have hv : Stmt.voidStmtExpr? (.expr E) = none := by simpa [SESpecial] using hn
      exact hs.1.mono fun _ _ ⟨h₁, _⟩ => typed_stmt_expr_noMem hv h₁
    | _ => trivial
  | ret _ _ _ stk _ | wait stk _ =>
    cases stk with
    | nil => trivial
    | cons f _ => cases f <;> first | exact hs _ List.mem_cons_self | trivial
  | _ => trivial

/-- **Every C step keeps the typing invariant at `mem := false`**, for
units with `Typed.checkAt fl P vl vo am`
(`hvv : vl = true → vo = false ∧ am = false`), from a state with
`Progress.SInvAt ⟨fl, vo, vl, am, false⟩`. A statement
expression at statement position (`Frontend.Stmt.voidStmtExpr?`) starts
(`Step.exprS`) a full expression of `SETAt`, whose steps (`sePre_step`,
`sePost_step`) are to the statements, typed by the view's statement
(`Progress.typed_stmt_expr_some`), or to the `.void` value; and the end
of the statements (`seEnd_step`) is to the `.void` value or to a state
of `SETAt`. -/
theorem TInvAt.cstep_noMem (hT : ∀ P ∈ ps, Typed.checkAt fl P vl vo am = true) {E : C.EnvSpec}
    {log : List C.Event} {s s' : C.State} {l}
    (h : C.Step (srcL ps) E log s l s') (hsi : Progress.SInvAt ⟨fl, vo, vl, am, false⟩ (srcL ps) s)
    (hs : TInvAt ps ⟨fl, vo, vl, am, false⟩ s) (hvv : vl = true → vo = false ∧ am = false := by simp) :
    TInvAt ps ⟨fl, vo, vl, am, false⟩ s' := by
  cases s with
  | expr e c k a stk m =>
    obtain ⟨hE | ⟨rfl, P, hP, hk, hse⟩, hf⟩ := hs
    · exact (TInvAt.cstep₀ hT h hsi ⟨hE, hf⟩ (by simp [SESpecial]) trivial hvv).up
    · rcases hse with ⟨E₀, body, hp, hv, ht⟩ | hp
      · rcases Progress.sePre_step hp hv h with rfl | ⟨-, e₂, rfl, hp₂⟩ | ⟨-, e', rfl, hh⟩
        · trivial
        · exact ⟨.inr ⟨rfl, P, hP, hk, .inl ⟨E₀, body, hp₂, hv, ht⟩⟩, hf⟩
        · refine ⟨⟨P, hP, ?_, ?_, rfl, rfl, rfl, hh, hk⟩, hf⟩
          · simp [Typed.stmt]
          · rw [Progress.typed_stmt_expr_some hv, Bool.and_eq_true] at ht
            obtain ⟨ss⟩ := body
            simpa [Typed.stmts] using ht.2
      · rcases sePost_step hp h with rfl | ⟨-, fp, rfl⟩
        · trivial
        · exact ⟨.inl ⟨P, hP, .val, trivial, hk⟩, hf⟩
  | stmt st k a stk m =>
    by_cases hsp : SESpecial (.stmt st k a stk m)
    · cases st with
      | expr E₀ =>
        obtain ⟨body, hv⟩ := Option.isSome_iff_exists.1 (by simpa [SESpecial] using hsp)
        obtain ⟨-, rfl⟩ := exprStmt_step h
        obtain ⟨⟨P, hP, ht, hk⟩, hf⟩ := hs
        exact ⟨.inr ⟨rfl, P, hP, hk, .inl ⟨E₀, body, .src, hv, ht⟩⟩, hf⟩
      | null =>
        cases k with
        | stmtExpr bs v body e c k =>
          obtain ⟨⟨P, hP, -, rfl, rfl, rfl, hh, hk⟩, hf⟩ := hs
          obtain ⟨-, e', he' | hp, rfl⟩ := seEnd_step hh h
          · subst he'; exact ⟨.inl ⟨P, hP, .val, trivial, hk⟩, hf⟩
          · exact ⟨.inr ⟨rfl, P, hP, hk, .inr hp⟩, hf⟩
        | _ => simp [SESpecial] at hsp
      | _ => simp [SESpecial] at hsp
    · exact (TInvAt.cstep₀ hT h hsi hs hsp (regular_false (ps := ps) (fl := fl) (vl := vl) (vo := vo) (am := am) hs hsp) hvv).up
  | emit evs s₀ =>
    cases h with
    | emitCons => exact hs
    | emitNil => exact hs
  | ret | wait | wrong | envWrong | halted | trapped | refused =>
    exact (TInvAt.cstep₀ hT h hsi hs (by simp [SESpecial]) (regular_false (ps := ps) (fl := fl) (vl := vl) (vo := vo) (am := am) hs (by simp [SESpecial])) hvv).up


/-! ### Calls returned in memory at statement position (`mem := true`) -/

section MemSteps
open VerifiedCC.C

omit [Profiles ps] in
/-- The progress invariant's expression is good (`Progress.GR`) when it is
of `MemRAt` (`memR_not_sePre`). -/
theorem gr_of_memR {L : C.Linked} {F : Progress.Flags} {P : Program} {a : C.Act} {B : List String} {Y : Typed.Ctx}
    {e : C.RExpr} {c : C.ExprCont} (h : Progress.GR L a e ∨ Progress.SEAt F P a B e c) (ht : MemRAt Y fl vo am e) :
    Progress.GR L a e := by
  rcases h with h | ⟨-, E, body, hp, hv, -⟩
  · exact h
  · exact (memR_not_sePre hp hv ht).elim

/-- **The steps of a full expression of `MemETAt`**: its redex steps keep
it (`memR_plugRed`), a call suspends it with a hole (`memR_plug_done`),
a call returned in memory under its result's temporary (`memC_addTmp`,
`typedK_addBase`), the end of the temporaries keeps it
(`typedK_dropBase`), and its discarded value goes on to the typed
continuation. -/
theorem MemETAt.cstep (hT : ∀ P ∈ ps, Typed.checkAt fl P false vo am false true = true) {E : C.EnvSpec} {log : List C.Event}
    {e c k a stk m s' l} (h : C.Step (srcL ps) E log (.expr e c k a stk m) l s')
    (hsi : Progress.SInvAt ⟨fl, vo, false, am, true⟩ (srcL ps) (.expr e c k a stk m)) (hm : MemETAt ps fl vo am e c k a)
    (hf : ∀ f ∈ stk, TypedFAt ps ⟨fl, vo, false, am, true⟩ f) : TInvAt ps ⟨fl, vo, false, am, true⟩ s' := by
  obtain ⟨hc, P, hP, hk, he⟩ := hm
  have hn : ∀ {fp}, NotSrc (.hole fp) := fun _ h => nomatch h
  have hvn : ∀ {v fp}, NotSrc (.val v fp) := fun _ h => nomatch h
  have hgr : Progress.GR (srcL ps) a e := by
    obtain ⟨-, -, P', B, -, he', -⟩ := hsi
    exact gr_of_memR he' he
  -- The frame of a call suspended in the expression.
  have hfr : ∀ {fn args fty gen ty kids e' fps c' k'}, C.Plug e (.op (.call fn args fty gen) ty kids) (.hole fps) e' →
      (c' = .discard ∨ ∃ bs, c' = .tmps bs .discard) → TypedKAt (actY P a) a.fn.type.ret ⟨fl, vo, false, am, true⟩ k' →
      MemETAt ps fl vo am e' c' k' a := fun hp hc' hk' => ⟨hc', P, hP, hk', memR_plug_done hp he .hole hn⟩
  cases h with
  | exprStep _ hp hr => exact ⟨.inr (.inr ⟨hc, P, hP, hk, memR_plugRed hp hr he⟩), hf⟩
  | @vol _ _ r' _ _ _ _ _ _ _ _ _ hp hv =>
    have hval : ∃ v fp, r' = C.RExpr.val v fp := by cases hv <;> exact ⟨_, _, rfl⟩
    obtain ⟨v, fp, rfl⟩ := hval
    exact ⟨.inr (.inr ⟨hc, P, hP, hk, memR_plug_done hp he .val hvn⟩), typedF_recordEv hf _⟩
  | @volRMW _ _ r' _ _ _ _ _ _ _ evs _ _ hp hv =>
    have hval : ∃ v fp, r' = C.RExpr.val v fp := by cases hv <;> exact ⟨_, _, rfl⟩
    obtain ⟨v, fp, rfl⟩ := hval
    exact ⟨.inr (.inr ⟨hc, P, hP, hk, memR_plug_done hp.plug he .val hvn⟩), typedF_foldlRecordEv evs hf⟩
  | @atomic _ _ r' _ _ _ _ _ _ _ _ _ hp _ ha =>
    obtain ⟨v, fp, rfl⟩ := atomicStep_val ha
    exact ⟨.inr (.inr ⟨hc, P, hP, hk, memR_plugRet_done hp he .val hvn⟩), hf⟩
  | @atomicVol _ _ r' _ _ _ _ _ _ _ _ _ hp hv =>
    obtain ⟨v, fp, rfl⟩ := atomicVolStep_val hv
    exact ⟨.inr (.inr ⟨hc, P, hP, hk, memR_plugRet_done hp he .val hvn⟩), typedF_recordEv hf _⟩
  | alloca _ hb _ hp => exact (Progress.not_GR_alloca hb (Progress.plugRet_GR hp hgr).1).elim
  | stmtExprS _ hp _ =>
    rcases memR_plug hp he with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · cases h₁ with
      | src h => exact (not_srcT_stmtExpr h).elim
    · cases h₁ with
      | tr ht _ => cases ht with
        | src h => exact (not_srcT_stmtExpr h).elim
  | call _ hcs =>
    cases hcs with
    | placeRefused | placeMemRefused => trivial
    | internalVol hp _ _ _ _ _ _ hdef _ _ _ _ hv _ hb =>
      exact ⟨ActT.congr (tinv_volEntry hT hdef hv rfl rfl rfl _) (bindParams_same hb), typedF_cons (.inr (hfr hp hc hk)) hf⟩
    | internalVa hp _ _ _ _ _ _ hdef _ _ _ _ _ hb =>
      have hsame := bindParams_same hb
      exact ⟨ActT.congr (tinv_entryIf hT hdef rfl rfl rfl _) hsame, typedF_cons (.inr (hfr hp hc hk)) hf⟩
    | internal hp _ _ _ _ _ _ hdef _ _ _ _ _ _ hb =>
      exact ⟨ActT.congr (tinv_entry hT hdef rfl rfl rfl _) (bindParams_same hb), typedF_cons (.inr (hfr hp hc hk)) hf⟩
    | internalMem hp _ _ _ _ _ _ hdef _ _ _ _ _ _ _ _ _ _ hb =>
      exact ⟨ActT.congr (tinv_entry hT hdef rfl rfl rfl _) (bindParams_same hb),
        typedF_cons (.inr (hfr hp (memC_addTmp hc) (typedK_addBase _ hk))) hf⟩
    | internalMemVol hp _ _ _ _ _ _ hdef _ _ _ _ hv _ _ _ _ _ hb =>
      exact ⟨ActT.congr (tinv_volEntry hT hdef hv rfl rfl rfl _) (bindParams_same hb),
        typedF_cons (.inr (hfr hp (memC_addTmp hc) (typedK_addBase _ hk))) hf⟩
    | external hp => exact typedF_cons (.inr (hfr hp hc hk)) hf
    | externalMem hp =>
      exact typedF_cons (.inr ⟨memC_addTmp hc, P, hP, typedK_addBase _ hk, memR_plug_done hp he .hole hn⟩) hf
  | discardV | discardL => exact ⟨⟨P, hP, typed_null, hk⟩, hf⟩
  | tmpsEnd =>
    rcases hc with h | ⟨_, h⟩ <;> cases h
    exact ⟨.inr (.inr ⟨.inl rfl, P, hP, typedK_dropBase _ hk, he⟩), hf⟩
  | _ =>
    first
      | trivial
      | (rcases hc with h | ⟨_, h⟩ <;> cases h)

/-- A return into a caller of `MemETAt` fills its hole with the value
(`memR_plugRet_done`). -/
theorem memF_cstep_ret {E : C.EnvSpec} {log : List C.Event} {v k a e c k' a' stk m s' l}
    (h : C.Step (srcL ps) E log (.ret v k a (.internal e c k' a' :: stk) m) l s') (hm : MemETAt ps fl vo am e c k' a')
    (hf : ∀ f ∈ stk, TypedFAt ps ⟨fl, vo, false, am, true⟩ f) : TInvAt ps ⟨fl, vo, false, am, true⟩ s' := by
  obtain ⟨hc, P, hP, hk, he⟩ := hm
  have hvn : ∀ {v fp}, NotSrc (.val v fp) := fun _ h => nomatch h
  cases h with
  | retInternal _ _ hp => exact ⟨.inr (.inr ⟨hc, P, hP, hk, memR_plugRet_done hp he .val hvn⟩), hf⟩
  | retInternalMem | retInternalMemMissing =>
    exact ⟨.inr (.inr ⟨hc, P, hP, hk, memR_plugRet_done ‹C.PlugRet _ _ _ _› he .val hvn⟩), hf⟩
  | retOut hne | retOutMem hne | retOutMemMissing hne | retOutMemGone hne => exact absurd rfl (hne _ _ _ _ _)
  | _ => trivial

/-- The steps from a state waiting on the environment whose innermost
pending caller is of `MemETAt`: the return fills its hole, and a call
in or a step of the environment keeps the callers. -/
theorem memF_cstep_wait (hT : ∀ P ∈ ps, Typed.checkAt fl P false vo am false true = true) {E : C.EnvSpec}
    {log : List C.Event} {f args hist rt e c k a stk m s' l}
    (h : C.Step (srcL ps) E log (.wait (.pending f args hist rt e c k a :: stk) m) l s')
    (hm : MemETAt ps fl vo am e c k a) (hf : ∀ f ∈ stk, TypedFAt ps ⟨fl, vo, false, am, true⟩ f) : TInvAt ps ⟨fl, vo, false, am, true⟩ s' := by
  have hall := typedF_cons (ps := ps) (fl := fl) (vo := vo) (mem := true) (f := .pending f args hist rt e c k a) (Or.inr hm) hf
  obtain ⟨hc, P, hP, hk, he⟩ := hm
  have hvn : ∀ {v fp}, NotSrc (.val v fp) := fun _ h => nomatch h
  cases h with
  | extRet _ _ _ hp =>
    exact ⟨.inr (.inr ⟨hc, ActT.congr (a := a) ⟨P, hP, hk, memR_plugRet_done hp he .val hvn⟩ ⟨rfl, rfl, rfl⟩⟩), hf⟩
  | callInVol _ ht _ _ _ hv hb =>
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    exact ⟨ActT.congr (tinv_volEntry hT hdef hv rfl rfl rfl _) (bindParams_same hb), typedF_recordEv hall _⟩
  | callIn _ ht _ _ _ _ hb =>
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    exact ⟨ActT.congr (tinv_entry hT hdef rfl rfl rfl _) (bindParams_same hb), typedF_recordEv hall _⟩
  | envStep =>
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact .inr ⟨hc, P, hP, hk, he⟩
    · exact hf g hg
  | _ =>
    first
      | trivial
      | exact hall
      | exact typedF_recordEv hall _

end MemSteps

/-- **Every C step keeps the typing invariant at `mem`**, for units with
`Typed.checkAt` at `mem`, from a state with `Progress.SInvAt` at `mem`.
At `mem := false` it is `TInvAt.cstep_noMem`. At `mem := true` an expression
statement of `Typed.memStmt` (whose expression `Typed.expr` does not
accept, so not `RegularAt`) starts a full
expression of `MemETAt` (`memR_of_memStmt`), whose steps keep it
(`MemETAt.cstep`), and a return to a caller of `MemETAt` fills its hole
(`memF_cstep_ret`, `memF_cstep_wait`); every other step is
`TInvAt.cstep₀`'s, or a statement expression's, as at `false`. At
`vla := true` the units are checked at `vol := false`, `atom := false`
and the bodies at `mem := false`:
`hvv : F.va = true → F.vo = false ∧ F.am = false` and
`hvm : F.va = true → F.mem = false`, so the `mem := true` branch is the
`vla := false` case. -/
theorem TInvAt.cstep {F : Progress.Flags} (hT : ∀ P ∈ ps, Typed.checkAt F.fl P F.va F.vo F.am false F.mem = true)
    {E : C.EnvSpec} {log : List C.Event} {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s')
    (hsi : Progress.SInvAt F (srcL ps) s) (hs : TInvAt ps F s)
    (hvv : F.va = true → F.vo = false ∧ F.am = false := by simp) (hvm : F.va = true → F.mem = false := by simp) :
    TInvAt ps F s' := by
  obtain ⟨fl, vo, vl, am, mem⟩ := F
  dsimp only at hT hvv hvm
  cases mem
  · exact TInvAt.cstep_noMem hT h hsi hs hvv
  obtain rfl : vl = false := by cases vl <;> simp_all
  cases s with
  | expr e c k a stk m =>
    obtain ⟨hE | ⟨rfl, P, hP, hk, hse⟩ | hM, hf⟩ := hs
    · exact (TInvAt.cstep₀ hT h hsi ⟨hE, hf⟩ (by simp [SESpecial]) trivial).up
    · rcases hse with ⟨E₀, body, hp, hv, ht⟩ | hp
      · rcases Progress.sePre_step hp hv h with rfl | ⟨-, e₂, rfl, hp₂⟩ | ⟨-, e', rfl, hh⟩
        · trivial
        · exact ⟨.inr (.inl ⟨rfl, P, hP, hk, .inl ⟨E₀, body, hp₂, hv, ht⟩⟩), hf⟩
        · refine ⟨⟨P, hP, ?_, ?_, rfl, rfl, rfl, hh, hk⟩, hf⟩
          · simp [Typed.stmt]
          · rw [Progress.typed_stmt_expr_some hv, Bool.and_eq_true] at ht
            obtain ⟨ss⟩ := body
            simpa [Typed.stmts] using ht.2
      · rcases sePost_step hp h with rfl | ⟨-, fp, rfl⟩
        · trivial
        · exact ⟨.inl ⟨P, hP, .val, trivial, hk⟩, hf⟩
    · exact MemETAt.cstep hT h hsi hM hf
  | stmt st k a stk m =>
    by_cases hsp : SESpecial (.stmt st k a stk m)
    · cases st with
      | expr E₀ =>
        obtain ⟨body, hv⟩ := Option.isSome_iff_exists.1 (by simpa [SESpecial] using hsp)
        obtain ⟨-, rfl⟩ := exprStmt_step h
        obtain ⟨⟨P, hP, ht, hk⟩, hf⟩ := hs
        exact ⟨.inr (.inl ⟨rfl, P, hP, hk, .inl ⟨E₀, body, .src, hv, ht⟩⟩), hf⟩
      | null =>
        cases k with
        | stmtExpr bs v body e c k =>
          obtain ⟨⟨P, hP, -, rfl, rfl, rfl, hh, hk⟩, hf⟩ := hs
          obtain ⟨-, e', he' | hp, rfl⟩ := seEnd_step hh h
          · subst he'; exact ⟨.inl ⟨P, hP, .val, trivial, hk⟩, hf⟩
          · exact ⟨.inr (.inl ⟨rfl, P, hP, hk, .inr hp⟩), hf⟩
        | _ => simp [SESpecial] at hsp
      | _ => simp [SESpecial] at hsp
    · by_cases hx : RegularAt ps ⟨fl, vo, false, am, true⟩ (.stmt st k a stk m)
      · exact (TInvAt.cstep₀ hT h hsi hs hsp hx).up
      · cases st with
        | expr E₀ =>
          have hv : Stmt.voidStmtExpr? (.expr E₀) = none := by simpa [SESpecial] using hsp
          obtain ⟨-, rfl⟩ := exprStmt_step h
          obtain ⟨⟨P, hP, ht, hk⟩, hf⟩ := hs
          rcases Progress.typed_stmt_expr_none hv ht with hx' | ⟨-, hms⟩
          · exact (hx ⟨P, hP, hx'⟩).elim
          · exact ⟨.inr (.inr ⟨.inl rfl, P, hP, hk, memR_of_memStmt hms⟩), hf⟩
        | _ => exact (hx trivial).elim
  | emit evs s₀ =>
    cases h with
    | emitCons => exact hs
    | emitNil => exact hs
  | ret v k a stk m =>
    match stk, hs, h with
    | .internal e c k' a' :: stk, hs, h =>
      rcases hs _ List.mem_cons_self with hE | hM
      · exact (TInvAt.cstep₀ hT h hsi hs (by simp [SESpecial]) hE).up
      · exact memF_cstep_ret h hM fun g hg => hs g (List.mem_cons_of_mem _ hg)
    | [], hs, h | .pending .. :: _, hs, h | .asm .. :: _, hs, h =>
      exact (TInvAt.cstep₀ hT h hsi hs (by simp [SESpecial]) trivial).up
  | wait stk m =>
    match stk, hs, h with
    | .pending f args hist rt e c k a :: stk, hs, h =>
      rcases hs _ List.mem_cons_self with hE | hM
      · exact (TInvAt.cstep₀ hT h hsi hs (by simp [SESpecial]) hE).up
      · exact memF_cstep_wait hT h hM fun g hg => hs g (List.mem_cons_of_mem _ hg)
    | [], hs, h | .internal .. :: _, hs, h | .asm .. :: _, hs, h =>
      exact (TInvAt.cstep₀ hT h hsi hs (by simp [SESpecial]) trivial).up
  | wrong | envWrong | halted | trapped | refused => exact (TInvAt.cstep₀ hT h hsi hs (by simp [SESpecial]) trivial).up

end VerifiedCC.Proof.Lower
