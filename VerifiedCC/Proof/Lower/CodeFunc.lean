/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CodeStmt
import VerifiedCC.Proof.Lower.EntryMark
import VerifiedCC.Proof.Lower.SwitchSeek
import VerifiedCC.Proof.Lower.Syms

/-!
# The lowering of a function definition, inverted

`func_inv`: the lowered function's body is the lowering of the
statement the definition is entered at (`LowEntryAt`, from temporary 0)
in the function's context `funcCtx`: its body (`LowS`), or, with a
volatile parameter, `C.volEntry`'s, with its parameter reads marked
`entry` reads. Its signature is that of the function type. Its slots
are the definition's objects, parameters then locals, in that order
(`funcVars`: one slot per object, so a function with one parameter and
one local has two); its parameter list is the parameters' slots alone,
in parameter order, one entry per parameter.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-- The objects of a function: its parameters, then its locals. -/
def funcVars (body : FunctionBody) : List LocalVar := body.params.toList.map (·.var) ++ body.locals.toList

/-- The context `func` lowers a function's body in. -/
def funcCtx (T : Target) (P : Program) (body : FunctionBody) : SCtx :=
  { E := { T, P := P.view, slotOf := fun x => (funcVars body).findIdx? (·.name == x),
           lab := fun x => (labs body.body).idxOf? (some x) }, vars := funcVars body }

/-! ### The statement a definition runs on entry -/

/-- **The lowering of the statement a definition runs on entry**
(`Lower.entryStmt`, of `Lower.entrySrc`): for a function with no volatile
parameter, the lowering of its body (`LowSAt`); for one with a volatile
parameter, the lowering of `C.volEntry`'s block, its first statements,
the volatile parameters' initialisations, with their reads marked
`entry` reads (`markInits`). -/
def LowEntryAt (fl : Bool) (X : SCtx) (body : FunctionBody) (n : Nat) (S : Lc.Stmt) (n' : Nat) : Prop :=
  (C.hasVolParam body = false ∧ LowSAt fl X body.body n S n') ∨
  (C.hasVolParam body = true ∧ ∃ S₀, LowSAt fl X (C.volEntry body) n S₀ n' ∧ S = markInits (entryInits body).length S₀)

theorem LowEntryAt.noVol {fl : Bool} {X : SCtx} {body : FunctionBody} {n : Nat} {S : Lc.Stmt} {n' : Nat}
    (h : LowEntryAt fl X body n S n') (hv : C.hasVolParam body = false) : LowSAt fl X body.body n S n' := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · rw [hv] at h; cases h

theorem markEntry_setPaths (B : Lc.Stmt) : ∀ s, setPaths B (markEntry s) = markEntry (setPaths B s)
  | .seq a b => by simp only [markEntry, setPaths, markEntry_setPaths B a, markEntry_setPaths B b]
  | .instr i => by cases i <;> rfl
  | .goto _ _ | .label _ _ | .case _ _ _ _ | .dflt _ _ | .block _ | .loop _ | .scope _ _ | .switch _ _
  | .ite _ _ _ | .skip | .exit _ | .ret _ | .trap | .dynExit _ _ | .dynAlloc _ _ _ | .dynFree _ | .alloca _ _ | .callMem .. | .endFull => rfl

theorem markSeq_setPaths (B : Lc.Stmt) : ∀ k s, setPaths B (markSeq k s) = markSeq k (setPaths B s)
  | 0, _ => rfl
  | k + 1, .seq a b => by simp only [markSeq, setPaths, markEntry_setPaths, markSeq_setPaths B k b]
  | _ + 1, .instr i => by simp only [markSeq, markEntry_setPaths]; rfl
  | _ + 1, .goto _ _ | _ + 1, .label _ _ | _ + 1, .case _ _ _ _ | _ + 1, .dflt _ _ | _ + 1, .block _
  | _ + 1, .loop _ | _ + 1, .scope _ _ | _ + 1, .switch _ _ | _ + 1, .ite _ _ _ | _ + 1, .skip
  | _ + 1, .exit _ | _ + 1, .ret _ | _ + 1, .trap | _ + 1, .dynExit _ _ | _ + 1, .dynAlloc _ _ _
  | _ + 1, .dynFree _ | _ + 1, .alloca _ _ | _ + 1, .callMem .. | _ + 1, .endFull => by simp only [markSeq, markEntry_setPaths]; rfl

theorem markInits_setPaths (B : Lc.Stmt) (k : Nat) : ∀ s, setPaths B (markInits k s) = markInits k (setPaths B s)
  | .scope ss t => by simp only [markInits, setPaths, markSeq_setPaths]
  | .seq _ _ | .instr _ | .goto _ _ | .label _ _ | .case _ _ _ _ | .dflt _ _ | .block _ | .loop _ | .switch _ _
  | .ite _ _ _ | .skip | .exit _ | .ret _ | .trap | .dynExit _ _ | .dynAlloc _ _ _ | .dynFree _ | .alloca _ _ | .callMem .. | .endFull => rfl

theorem LowEntryAt.setPaths {fl : Bool} {X : SCtx} {body : FunctionBody} {n : Nat} {S : Lc.Stmt} {n' : Nat} (B : Lc.Stmt)
    (h : LowEntryAt fl X body n S n') : LowEntryAt fl X body n (setPaths B S) n' := by
  rcases h with ⟨hv, h⟩ | ⟨hv, S₀, h, rfl⟩
  · exact .inl ⟨hv, lowS_setPaths B h⟩
  · exact .inr ⟨hv, _, lowS_setPaths B h, markInits_setPaths B _ S₀⟩

/-- **The entry statement's lowering, inverted** (`stmt_inv`). -/
theorem entryStmt_inv {fl : Bool} {X : SCtx} {body : FunctionBody} {s : LState} {S : Lc.Stmt} {s' : LState}
    (h : (entryStmt X body fl).run s = .ok (S, s')) : LowEntryAt fl X.noLb body s.next S s'.next := by
  unfold entryStmt at h
  cases hv : C.hasVolParam body
  · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
    exact .inl ⟨hv, (stmt_inv _ _ _ _ _ h).1⟩
  · simp only [hv, ↓reduceIte, StateT.run_bind] at h
    cases hr : (stmt X (C.volEntry body) fl).run s with
    | error e => rw [hr] at h; cases h
    | ok p =>
      rw [hr] at h; cases h
      exact .inr ⟨hv, _, (stmt_inv _ _ _ _ _ hr).1, rfl⟩

/-! #### Labels and jump paths of the entry statement -/

/-- The scopes of the path to a jump's target, if it has one. -/
abbrev seekScopes (J : Lc.JumpTo) (S : Lc.Stmt) : Option (List (List SlotId)) :=
  (Lc.seek J S).map fun q => Lc.PathFrame.scopes q.1

theorem mem_pathScopes {ss : List SlotId} : ∀ {fs : List Lc.PathFrame},
    Lc.PathFrame.scope ss ∈ fs ↔ ss ∈ Lc.PathFrame.scopes fs
  | [] => by simp [Lc.PathFrame.scopes]
  | .scope ss' :: fs => by simp [Lc.PathFrame.scopes, mem_pathScopes (fs := fs)]
  | .seq _ :: fs | .block :: fs | .loop _ :: fs => by simp [Lc.PathFrame.scopes, mem_pathScopes (fs := fs)]

theorem seekScopes_markEntry (J : Lc.JumpTo) : ∀ s, seekScopes J (markEntry s) = seekScopes J s
  | .seq a b => by
    have ha := seekScopes_markEntry J a
    have hb := seekScopes_markEntry J b
    simp only [seekScopes, markEntry, Lc.seek] at ha hb ⊢
    cases h1 : Lc.seek J (markEntry a) <;> cases h2 : Lc.seek J a <;>
      simp_all [Lc.PathFrame.scopes]
  | .instr i => by cases i <;> rfl
  | .goto _ _ | .label _ _ | .case _ _ _ _ | .dflt _ _ | .block _ | .loop _ | .scope _ _ | .switch _ _
  | .ite _ _ _ | .skip | .exit _ | .ret _ | .trap | .dynExit _ _ | .dynAlloc _ _ _ | .dynFree _ | .alloca _ _ | .callMem .. | .endFull => rfl

theorem seekScopes_markSeq (J : Lc.JumpTo) : ∀ k s, seekScopes J (markSeq k s) = seekScopes J s
  | 0, _ => rfl
  | k + 1, .seq a b => by
    have ha := seekScopes_markEntry J a
    have hb := seekScopes_markSeq J k b
    simp only [seekScopes, markSeq, Lc.seek] at ha hb ⊢
    cases h1 : Lc.seek J (markEntry a) <;> cases h2 : Lc.seek J a <;>
      simp_all [Lc.PathFrame.scopes]
  | _ + 1, .instr _ | _ + 1, .goto _ _ | _ + 1, .label _ _ | _ + 1, .case _ _ _ _ | _ + 1, .dflt _ _
  | _ + 1, .block _ | _ + 1, .loop _ | _ + 1, .scope _ _ | _ + 1, .switch _ _ | _ + 1, .ite _ _ _ | _ + 1, .skip
  | _ + 1, .exit _ | _ + 1, .ret _ | _ + 1, .trap | _ + 1, .dynExit _ _ | _ + 1, .dynAlloc _ _ _
  | _ + 1, .dynFree _ | _ + 1, .alloca _ _ | _ + 1, .callMem .. | _ + 1, .endFull => seekScopes_markEntry J _

theorem seekScopes_markInits (J : Lc.JumpTo) (k : Nat) : ∀ s, seekScopes J (markInits k s) = seekScopes J s
  | .scope ss t => by
    have ht := seekScopes_markSeq J k t
    simp only [seekScopes, markInits, Lc.seek] at ht ⊢
    cases h1 : Lc.seek J (markSeq k t) <;> cases h2 : Lc.seek J t <;>
      simp_all [Lc.PathFrame.scopes]
  | .seq _ _ | .instr _ | .goto _ _ | .label _ _ | .case _ _ _ _ | .dflt _ _ | .block _ | .loop _ | .switch _ _
  | .ite _ _ _ | .skip | .exit _ | .ret _ | .trap | .dynExit _ _ | .dynAlloc _ _ _ | .dynFree _ | .alloca _ _ | .callMem .. | .endFull => rfl

/-- The entry statement's lowering is the lowering of a statement with
the definition's labels (the body, or `C.volEntry`), up to the jump
paths' scopes. -/
theorem LowEntryAt.seekS {fl : Bool} {X : SCtx} {body : FunctionBody} {n : Nat} {S : Lc.Stmt} {n' : Nat}
    (h : LowEntryAt fl X body n S n') :
    ∃ s S₀, LowSAt fl X s n S₀ n' ∧ labs s = labs body.body ∧ ∀ J, seekScopes J S = seekScopes J S₀ := by
  rcases h with ⟨-, h⟩ | ⟨-, S₀, h, rfl⟩
  · exact ⟨_, _, h, rfl, fun _ => rfl⟩
  · exact ⟨_, _, h, labs_volEntry body, fun J => seekScopes_markInits J _ S₀⟩

theorem liftOpt_ok {α : Type} {msg : String} {o : Option α} {a : α} (h : liftOpt msg o = .ok a) : o = some a := by
  cases o <;> cases h; rfl

/-- What `funcMem` produced: the function's own slots and parameters,
`resTemp` as the temp entry parameter (`Lc.Func.resParam`), the
signature of `entryType`, no variadic record, and the entry statement
(`Lower.entryStmt`) lowered from temporary 1. -/
theorem funcMem_inv {T : Target} {P : Program} {fl : Bool} {f : FunctionDecl} {b : FunctionBody} {fn : Lc.Func}
    (h : Lower.funcMem T P.view f b fl = .ok fn) :
    ∃ slots params sig bd, ((funcVars b).zipIdx.mapM fun (v, i) => do
        let size ← Lower.liftOpt s!"the object '{v.name}' has a type of no size" (C.objSize T P.composites P.enums v.type.ty)
        pure ({ id := i, size, align := C.localAlign T P.composites P.enums v, regLike := C.regLikeIn b v,
                   type := v.type } : SlotDecl)) = .ok slots ∧
      (b.params.toList.zipIdx.mapM fun (p, i) => do
        let t ← Lower.liftOpt s!"the parameter '{p.var.name}' has a type outside the lowering's"
          (Lower.styOf? P.view.enums T p.var.type.ty fl)
        pure (i, t)) = .ok params ∧
      Lower.sigOf? P.view.enums T (Lower.entryType T P.view f b) fl = some sig ∧ f.type.variadic = false ∧
      fn.name = Lower.refOf f.symbol f.linkage ∧ fn.sig = sig ∧ fn.slots = slots ∧
      fn.tables = { target := T, comps := P.composites, enums := P.enums } ∧
      fn.params = params ∧ fn.resParam = some ⟨.ptr, Lower.resTemp⟩ ∧ fn.va = none ∧ fn.dyns = [] ∧
      fn.body = Lower.setPaths bd bd ∧
      Lower.runFrom 1 (Lower.entryStmt (funcCtx T P b) b fl) = .ok bd := by
  unfold Lower.funcMem at h
  obtain ⟨slots, hs, h⟩ := bind_ok h
  obtain ⟨params, hp, h⟩ := bind_ok h
  obtain ⟨sig, hsig, h⟩ := bind_ok h
  split at h
  · cases h
  rename_i hv
  obtain ⟨bd, hbd, h⟩ := bind_ok h
  cases h
  exact ⟨slots, params, sig, bd, hs, hp, liftOpt_ok hsig, by simpa using hv, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, hbd⟩

/-- **Functions**: what `func` produced for a definition whose result is
not returned in memory (`funcScalar`; `funcMem_inv` for the others). -/
theorem func_inv {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = false) :
    fn.name = refOf f.symbol f.linkage ∧ sigOf? P.enums T (Frontend.Slice.defType f body) fl = some fn.sig ∧
      (funcVars body).zipIdx.mapM (fun (v, i) => do
        let size ← liftOpt s!"the object '{v.name}' has a type of no size" (C.objSize T P.composites P.enums v.type.ty)
        pure ({ id := i, size, align := C.localAlign T P.composites P.enums v, regLike := C.regLikeIn body v, type := v.type } : SlotDecl)) = .ok fn.slots ∧
      body.params.toList.zipIdx.mapM (fun (p, i) => do
        let t ← liftOpt s!"the parameter '{p.var.name}' has a type outside the lowering's" (styOf? P.view.enums T p.var.type.ty fl)
        pure (i, t)) = .ok fn.params ∧
      ∃ n, LowEntryAt fl (funcCtx T P body) body 0 fn.body n := by
  rw [func_eq_scalar hm] at h; unfold funcScalar at h
  obtain ⟨slots, hs, h⟩ := bind_ok h
  obtain ⟨params, hp, h⟩ := bind_ok h
  obtain ⟨sig, hsig, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨b, hb, h⟩ := bind_ok h
  cases h
  have hsig' := liftOpt_ok hsig
  refine ⟨rfl, hsig', hs, hp, ?_⟩
  unfold run at hb
  cases hr : (entryStmt (funcCtx T P body) body fl).run {} with
  | error e => rw [funcCtx] at hr; simp only [funcVars] at hr; rw [hr] at hb; cases hb
  | ok p =>
    have hr' := hr
    rw [funcCtx] at hr; simp only [funcVars] at hr; rw [hr] at hb; cases hb
    exact ⟨_, (entryStmt_inv hr').setPaths _⟩

/-- **The body of a lowering by `funcMem`**: the entry statement lowered
from temporary 1, described by `LowEntryAt`. -/
theorem funcMem_body {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = true) :
    ∃ n, LowEntryAt fl (funcCtx T P body) body 1 fn.body n := by
  rw [func_eq_mem hm] at h
  obtain ⟨-, -, -, bd, -, -, -, -, -, -, -, -, -, -, -, -, hb, hr⟩ := funcMem_inv h
  rw [hb]
  unfold runFrom at hr
  cases hr' : (entryStmt (funcCtx T P body) body fl).run { next := 1 } with
  | error e => rw [hr'] at hr; cases hr
  | ok p =>
    rw [hr'] at hr; cases hr
    exact ⟨_, (entryStmt_inv hr').setPaths _⟩

/-- **The lowered body's jump targets**, of either lowering: those of
the source body's lowering (from temporary 0 by `funcScalar`, from 1 by
`funcMem`), for a definition with no volatile parameter. -/
theorem func_body_seek {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) (hv : C.hasVolParam body = false) :
    ∃ n₀ S n, LowSAt fl (funcCtx T P body) body.body n₀ S n ∧ ∀ J, Lc.seek J fn.body = Lc.seek J S := by
  cases hm : C.retInMem T P.composites P.enums f.type.ret.ty
  · obtain ⟨-, -, -, -, n, hS⟩ := func_inv h hm
    exact ⟨0, fn.body, n, hS.noVol hv, fun _ => rfl⟩
  · obtain ⟨n, hS⟩ := funcMem_body h hm
    exact ⟨1, fn.body, n, hS.noVol hv, fun _ => rfl⟩

/-- **The lowered body's jump paths' scopes**, of either lowering, with
or without volatile parameters (`func_body_seek`, `LowEntryAt.seekS`). -/
theorem func_body_seekS {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) :
    ∃ s n₀ S n, LowSAt fl (funcCtx T P body) s n₀ S n ∧ labs s = labs body.body ∧
      ∀ J, seekScopes J fn.body = seekScopes J S := by
  cases hm : C.retInMem T P.composites P.enums f.type.ret.ty
  · obtain ⟨-, -, -, -, n, hS⟩ := func_inv h hm
    obtain ⟨s, S₀, hS₀, hl, hk⟩ := hS.seekS
    exact ⟨s, 0, S₀, n, hS₀, hl, hk⟩
  · obtain ⟨n, hS⟩ := funcMem_body h hm
    obtain ⟨s, S₀, hS₀, hl, hk⟩ := hS.seekS
    exact ⟨s, 1, S₀, n, hS₀, hl, hk⟩

/-- A lowered function's slots: the declarations of the function's own
objects, in order. -/
theorem func_slots {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) :
    (funcVars body).zipIdx.mapM (fun (v, i) => do
        let size ← liftOpt s!"the object '{v.name}' has a type of no size" (C.objSize T P.composites P.enums v.type.ty)
        pure ({ id := i, size, align := C.localAlign T P.composites P.enums v, regLike := C.regLikeIn body v, type := v.type } : SlotDecl)) = .ok fn.slots := by
  cases hm : C.retInMem T P.composites P.enums f.type.ret.ty
  · exact (func_inv h hm).2.2.1
  · rw [func_eq_mem hm] at h
    obtain ⟨slots, -, -, -, hs, -, -, -, -, -, hsl, -⟩ := funcMem_inv h
    rw [hsl]; exact hs

/-- A lowered function's variadic record is `Lower.vaOf`'s. -/
theorem func_va {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) : vaOf f body = .ok fn.va := by
  cases hm : C.retInMem T P.composites P.enums f.type.ret.ty
  · rw [func_eq_scalar hm] at h; unfold funcScalar at h
    obtain ⟨slots, -, h⟩ := bind_ok h
    obtain ⟨params, -, h⟩ := bind_ok h
    obtain ⟨sig, -, h⟩ := bind_ok h
    obtain ⟨va, hva, h⟩ := bind_ok h
    obtain ⟨b, -, h⟩ := bind_ok h
    cases h; exact hva
  · rw [func_eq_mem hm] at h
    obtain ⟨-, -, -, -, -, -, -, hv, -, -, -, -, -, -, hva, -⟩ := funcMem_inv h
    rw [hva]; unfold vaOf; simp [hv]; rfl

/-- A definition's lowering records no variadic entry exactly when it
is not variadic (`Lower.vaOf`). -/
theorem vaOf_none_iff {f : FunctionDecl} {body : FunctionBody} : vaOf f body = .ok none ↔ f.type.variadic = false := by
  unfold vaOf
  cases hv : f.type.variadic
  · simp; rfl
  · simp only [↓reduceIte, reduceCtorEq, iff_false]
    split <;> simp [pure, Except.pure]

/-- A lowered function records no variadic entry exactly when its
definition is not variadic. -/
theorem func_va_none {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) : fn.va = none ↔ f.type.variadic = false := by
  rw [← vaOf_none_iff, func_va h]
  constructor
  · intro h'; rw [h']
  · intro h'; injection h'

/-- A lowered function has no dynamic slot (milestone 9: the lowering
makes no dynamic form yet). -/
theorem func_dyns {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) : fn.dyns = [] := by
  cases hm : C.retInMem T P.composites P.enums f.type.ret.ty
  · rw [func_eq_scalar hm] at h; unfold funcScalar at h
    obtain ⟨slots, -, h⟩ := bind_ok h
    obtain ⟨params, -, h⟩ := bind_ok h
    obtain ⟨sig, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨b, -, h⟩ := bind_ok h
    cases h; rfl
  · rw [func_eq_mem hm] at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := funcMem_inv h
    exact hd

/-- A function lowered by `funcScalar` has no temp entry parameter. -/
theorem func_resParam {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = false) :
    fn.resParam = none := by
  rw [func_eq_scalar hm] at h; unfold funcScalar at h
  obtain ⟨slots, -, h⟩ := bind_ok h
  obtain ⟨params, -, h⟩ := bind_ok h
  obtain ⟨sig, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨b, -, h⟩ := bind_ok h
  cases h; rfl

/-- A function lowered by `funcScalar` records no result in memory
(`Lc.Func.resBytes`). -/
theorem func_resBytes {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = false) :
    fn.resBytes = none := by
  rw [func_eq_scalar hm] at h; unfold funcScalar at h
  obtain ⟨slots, -, h⟩ := bind_ok h
  obtain ⟨params, -, h⟩ := bind_ok h
  obtain ⟨sig, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨b, -, h⟩ := bind_ok h
  cases h; rfl

/-- A function lowered by `funcMem` records its result's size
(`Lc.Func.resBytes`), whose bytes a return to the environment exposes
(`Cfg.RetExpose`). -/
theorem funcMem_resBytes {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = true) :
    fn.resBytes = C.objSize T P.composites P.enums f.type.ret.ty := by
  rw [func_eq_mem hm] at h
  unfold Lower.funcMem at h
  obtain ⟨slots, -, h⟩ := bind_ok h
  obtain ⟨params, -, h⟩ := bind_ok h
  obtain ⟨sig, -, h⟩ := bind_ok h
  split at h
  · cases h
  obtain ⟨bd, -, h⟩ := bind_ok h
  cases h; rfl

/-- A function lowered by `funcMem` receives the result object's address
in `resTemp`, its temp entry parameter. -/
theorem funcMem_resParam {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = true) :
    fn.resParam = some ⟨.ptr, resTemp⟩ := by
  rw [func_eq_mem hm] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hr, -⟩ := funcMem_inv h
  exact hr

/-- A lowered function's slot parameters: the source parameters', in
order, by either lowering. -/
theorem func_params {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) :
    body.params.toList.zipIdx.mapM (fun (p, i) => do
        let t ← liftOpt s!"the parameter '{p.var.name}' has a type outside the lowering's" (styOf? P.enums T p.var.type.ty fl)
        pure (i, t)) = .ok fn.params := by
  cases hm : C.retInMem T P.composites P.enums f.type.ret.ty
  · exact (func_inv h hm).2.2.2.1
  · rw [func_eq_mem hm] at h
    obtain ⟨-, params, -, -, -, hp, -, -, -, -, -, -, hps, -⟩ := funcMem_inv h
    rw [hps]; exact hp

/-- A lowered function's object tables are its unit's. -/
theorem func_tables {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) : fn.tables = { target := T, comps := P.composites, enums := P.enums } := by
  cases hm : C.retInMem T P.composites P.enums f.type.ret.ty
  · rw [func_eq_scalar hm] at h; unfold funcScalar at h
    obtain ⟨slots, hs, h⟩ := bind_ok h
    obtain ⟨params, hp, h⟩ := bind_ok h
    obtain ⟨sig, hsig, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨b, hb, h⟩ := bind_ok h
    cases h
    rfl
  · rw [func_eq_mem hm] at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ht, -⟩ := funcMem_inv h
    exact ht

end VerifiedCC.Proof.Lower
