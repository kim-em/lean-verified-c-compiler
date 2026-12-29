/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.ResInv
import VerifiedCC.Proof.CStep.Snap
import VerifiedCC.Frontend.TypedFacts
import VerifiedCC.Proof.CStep.LocalShape

/-!
# A state satisfying the invariant is not stuck

`SInvAt.progress`: a state of units of the first slice (`UnitsAt ⟨fl, vo, va, am, mem⟩`)
that satisfies the progress invariant (`SInvAt ⟨fl, vo, va, am, mem⟩`), the jump
invariant (`JInv`), the result invariant (`RInv`) and, at `va`, the
locals' shape (`StateShape`), is final, undefined behaviour, an
environment violation, a fault or a trap (`__builtin_trap()`), or has a
step, by its form: statements, expressions (`expr_step`) and their
values (a bound's store, `vlaBound_init`), returns, and the
environment's turn.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep VerifiedCC.Sem

variable {L : Linked} {E : EnvSpec} {fl : Bool} {vo : Bool} {va : Bool} {am : Bool}
variable {mem : Bool} {bf : Bool}

/-! ### The bound store of a VLA declarator -/

theorem eq_of_nodup_name : ∀ {l : List LocalVar}, (l.map (·.name)).Nodup → ∀ {u v : LocalVar}, u ∈ l → v ∈ l →
    u.name = v.name → u = v
  | [], _, _, _, hu, _, _ => nomatch hu
  | w :: l, hnd, u, v, hu, hv, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hu with rfl | hu' <;> rcases List.mem_cons.1 hv with rfl | hv'
    · rfl
    · exact absurd (he ▸ List.mem_map_of_mem (f := (·.name)) hv') hnd.1
    · exact absurd (he.symm ▸ List.mem_map_of_mem (f := (·.name)) hu') hnd.1
    · exact eq_of_nodup_name hnd.2 hu' hv' he

/-- At `vla := true` the names of an activation's declarations are
distinct (`Typed.func`). -/
theorem decls_nodup {fl vo : Bool} (hU : UnitsAt ⟨fl, vo, true, am, mem⟩ L bf) {a : Act} {m : Mem} {P : Program}
    (hact : ActOK L a m) (hP : L.units[a.unit]? = some P) : ((Act.decls a).map (·.name)).Nodup := by
  obtain ⟨sym, hdef⟩ := hact.defn
  have hPm : P ∈ L.units := List.mem_of_getElem? hP
  obtain ⟨hd, hbd⟩ := funDefIn_mem hP hdef
  have ht := hU.typed P hPm
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at ht
  exact (func_factsV (checkAt_func ht.2 hd hbd)).1

/-- An integer access at x86-64: its chunk has the size of the type, and
encodes every integer. -/
theorem accessOf_int_x86 {es : Array EnumInfo} {cs} {q : QualType} {kb : IntKind} {c : Chunk} {al : Nat}
    (hq : q.ty = .int kb) (h : accessOf Target.x86_64_linux es q = some (c, al)) :
    objSize Target.x86_64_linux cs es q.ty = some c.size ∧ ∀ v, ∃ bs, Mem.encode c (.int v) = some bs := by
  have hc : chunkOf Target.x86_64_linux es (.int kb) = some c := by
    unfold accessOf at h; rw [hq] at h; split at h
    · next c' al' h1 _ => cases h; exact h1
    · cases h
  rw [hq]
  cases kb <;> simp only [chunkOf, Option.some.injEq, reduceCtorEq] at hc <;> subst hc <;>
    exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩

/-- **The bound store of a VLA declarator succeeds** (`Step.vlaBoundV`):
the bound object `x` of the activation, in scope (`B`), is a live
object (`ScopesOK`, `StateShape`) of the size of its integer type
(`ActOK`), at the alignment of its access (`Typed.boundObjOk`). -/
theorem vlaBound_init {fl vo : Bool} (hU : UnitsAt ⟨fl, vo, true, am, mem⟩ L bf) {a : Act} {m : Mem} {P : Program}
    {B : List String} {k : Cont} {stk : List Frame} {x : String} {b : BlockId} {lv : LocalVar} {kb : IntKind}
    {c : Chunk} {al : Nat} (hm : MemOKAt ⟨fl, vo, true, am, mem⟩ L m k.scopes stk bf) (hact : ActOK L a m)
    (hsh : ActShape a m) (hP : L.units[a.unit]? = some P) (hk : GoodKAt ⟨fl, vo, true, am, mem⟩ P a B k bf) (hxB : x ∈ B)
    (hxb : a.locals x = some b) (hlv : a.localVar x = some lv) (hkb : lv.type.ty = .int kb)
    (hca : accessOf L.target (L.enums a.unit) lv.type = some (c, al)) (hal : lv.align = al) (v : Int) :
    ∃ m', m.Initialise c al (.blk b 0 .whole) (.int v) b 0 m' := by
  have hT := hU.target
  rw [hT] at hca
  obtain ⟨hsz, hen⟩ := accessOf_int_x86 (cs := L.comps a.unit) hkb hca
  obtain ⟨b', hb'k, hb'⟩ := hk.bound x hxB
  rw [hxb] at hb'; cases hb'
  obtain ⟨blk, hblk, halive, -⟩ := hm.2.1.2 b (List.mem_append_left _ hb'k)
  obtain ⟨lv₁, blk₁, hlv₁, hblk₁, hsz₁⟩ := hact.bound x b hxb
  rw [hlv] at hlv₁; cases hlv₁
  rw [hblk] at hblk₁; cases hblk₁
  obtain ⟨-, blk₂, hblk₂, hobj, lv₀, hlv₀, hn₀, hal₀⟩ := hsh x b hxb
  rw [hblk] at hblk₂; cases hblk₂
  obtain ⟨hlvm, hlvn⟩ := localVar_decl hlv
  have he : lv₀ = lv := eq_of_nodup_name (decls_nodup hU hact hP) hlv₀ hlvm (hn₀.trans hlvn.symm)
  subst he
  have hbal : blk.align = al := (hal₀ (by rw [hkb])).trans hal
  rw [hT] at hsz₁
  rw [hsz] at hsz₁
  have hs := Option.some.inj hsz₁
  obtain ⟨bs, hbs⟩ := hen v
  refine ⟨_, .mk (blk := blk) (.blk hblk halive hobj (by omega) fun pl hpl => ?_) hblk hbs⟩
  have := (hpl.1.1 b blk hblk).1
  simpa [Ptr.loc, Mem.locOf, hbal] using this

/-- A subobject lies inside its object (`Typed.fits`). -/
theorem fits_bound {X : Typed.Ctx} {ty sty : QualType} {off N : Nat} (h : Typed.fits X ty off sty = true)
    (hN : C.objSize X.T X.P.composites X.P.enums ty.ty = some N) :
    ∃ n, C.objSize X.T X.P.composites X.P.enums sty.ty = some n ∧ off + n ≤ N := by
  unfold Typed.fits at h
  split at h
  · rename_i n N' hn hN'
    rw [hN] at hN'; cases hN'
    exact ⟨n, hn, by simpa using h⟩
  · cases h

/-- A subobject whose non-atomic view (`Typed.atomView`) is no structure
or union is none (an `_Atomic` type is none either). -/
theorem atomView_notComp {c : Bool} {q : QualType} (h : ∀ c', (Typed.atomView c q).ty ≠ .composite c') :
    ∀ c', q.ty ≠ .composite c' := by
  intro c' hc
  obtain ⟨t, qs, w⟩ := q
  simp only [QualType.ty] at hc; subst hc
  cases c <;> exact h c' rfl

/-- A store step of an initialisation (`Typed.initStep`'s `.store`), at
any flags, is into a subobject that is no structure or union: a slice
type at the flag `vo`, or a floating one, or at `vla := true` a variably
modified view or a floating one. -/
theorem store_notComp {X : Typed.Ctx} {ty : QualType} {path : Array SubobjectStep} {e : Ast.Expr}
    (h : Typed.initStep X ty (.store path e) fl va vo am bf = true) :
    ∃ off sty, C.subobject X.T X.P.composites X.P.enums ty path.toList = some (off, sty) ∧
      ∀ c, sty.ty ≠ .composite c := by
  cases fl <;> cases va <;> simp only [Typed.initStep] at h <;> split at h <;> (try cases h) <;>
    rename_i off sty hsub <;> refine ⟨off, sty, hsub, ?_⟩ <;>
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  · exact atomView_notComp (sliceAt_notComp h.1.1.1.1)
  · exact (paramV_facts h.1.1.1.1).1
  · exact atomView_notComp (sliceAtFlt_notComp h.1.1.1.1)
  · exact (paramV_facts (fl := true) (by simpa using h.1.1.1.1)).1

/-- **Progress** of a state satisfying the invariant. -/
theorem SInvAt.progress (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {log : List Event} {s : State} (hs : SInvAt ⟨fl, vo, va, am, mem⟩ L s bf) (hj : JInv s)
    (hr : RInv L s) (hsh : va = true → StateShape s) :
    (openLTS L E).final (s, log) ∨ (openLTS L E).ub (s, log) ∨ (openLTS L E).envBad (s, log) ∨
      (openLTS L E).trap (s, log) ∨ (openLTS L E).fault (s, log) ∨ ∃ l s', Step L E log s l s' := by
  cases s with
  | wrong => exact .inr (.inl trivial)
  | envWrong => exact .inr (.inr (.inl trivial))
  | halted => exact .inl trivial
  | trapped => exact .inr (.inr (.inr (.inl trivial)))
  | refused => exact .inr (.inr (.inr (.inr (.inl trivial))))
  | emit evs s => cases evs <;> exact .inr (.inr (.inr (.inr (.inr ⟨_, _, by first | exact .emitNil | exact .emitCons⟩))))
  | wait stk m =>
    refine .inr (.inr (.inr (.inr (.inr ?_))))
    by_cases hc : ContractOK L E log m stk (.exit 0 [])
    · exact ⟨_, _, .exit hc .nil⟩
    · exact ⟨_, _, .envBad (ev := .exit 0 []) (.inr ⟨m, .nil, hc⟩)⟩
  | ret v k a stk m =>
    refine .inr (.inr (.inr (.inr (.inr ?_))))
    by_cases hi : ∃ e c k' a' stk', stk = .internal e c k' a' :: stk'
    · obtain ⟨e, c, k', a', stk', rfl⟩ := hi
      rcases hr.1 with hd | ⟨b, hd, hbt, hT⟩
      · by_cases hp : Passable m v
        · have hrm := SInvAt.ret_notMem hs hd
          obtain ⟨⟨-, -, hfr⟩, -⟩ := hs
          obtain ⟨-, -, -, -, -, h1, -⟩ := hfr _ (List.mem_cons_self ..)
          obtain ⟨fp, hpl⟩ := hole_plug e (by omega)
          obtain ⟨e₀, hpe₀⟩ := hpl (.val v fp.settleCall)
          obtain ⟨e', hpe⟩ := hpe₀.plugRet
          -- An activation above an internal frame with no result object (`RInv`) returns
          -- a result not in memory (`SInvAt.ret_notMem`).
          exact ⟨_, _, .retInternal hrm hp hpe⟩
        · exact ⟨_, _, .retIndetUB hp⟩
      · -- A result returned in memory, into the caller's temporary (`RInv`, `TmpBlk`):
        -- stored there (`Step.retInternalMem`), or missing (`Step.retInternalMemMissing`).
        obtain ⟨⟨-, hsc, hfr⟩, hret⟩ := hs
        rcases hret with ⟨-, -, hnone⟩ | ⟨-, hrm, hl, n, al, hn, hal, hv⟩
        · rw [hd] at hnone; cases hnone
        obtain ⟨-, _, _, -, -, h1, -, -, -, hkt⟩ := hfr _ (List.mem_cons_self ..)
        obtain ⟨fp, hpl⟩ := hole_plug e (by omega)
        rcases hv with rfl | ⟨bs, rfl, hlen⟩
        · obtain ⟨e₀, hpe₀⟩ := hpl (.val .void fp.settleCall)
          obtain ⟨e', hpe⟩ := hpe₀.plugRet
          exact ⟨_, _, .retInternalMemMissing hrm hd hpe⟩
        · obtain ⟨bs', hps⟩ := padStore_exists hl bs
          obtain ⟨-, blk, hblk, hkd, hty, hsz, hal'⟩ := hT
          have hsn : blk.size = n := Option.some.inj (hsz.symm.trans hn)
          have han : blk.align = al := Option.some.inj (hal'.symm.trans hal)
          -- The temporary is among the caller's scopes, so alive (`ScopesOK`).
          obtain ⟨_, -, -, hks, -⟩ := GoodKTAt.scopes hkt
          have hbk : b ∈ k'.scopes := by rw [hks]; exact List.mem_append_right _ hbt
          obtain ⟨blk₁, hb₁, hal₁, -⟩ := hsc.2 b (List.mem_append_right _
            (by rw [stkScopes_cons]; exact List.mem_append_left _ hbk))
          rw [hblk] at hb₁; cases hb₁
          have hres : Mem.Resolve m (m.norm (.blk b 0 .whole)) n al b 0 :=
            .blk hblk hal₁ (by simp [Block.isObject, hkd]) (by omega) fun pl hpl => by
              simpa [Mem.locOf, han] using ((hpl.1.1 b _ hblk).1)
          have hwr : blk.WritableBytes 0 n :=
            ⟨by simp [Block.isWritable, hkd], fun j k _ _ _ hc => by simp [Block.ConstAt, hty] at hc⟩
          have hst := Mem.StoreAgg.mk (m := m) (n := n) (al := al) (p := .blk b 0 .whole) (bs := bs') hres hblk hwr
            (by rw [hps.2.1, hlen])
          obtain ⟨e₀, hpe₀⟩ := hpl (.val (.agg bs') fp.settleCall)
          obtain ⟨e', hpe⟩ := hpe₀.plugRet
          exact ⟨_, _, .retInternalMem hrm hd rfl hn hal hps hst hpe⟩
    · have hne : ∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk' := fun e c k' a' stk' h =>
        hi ⟨e, c, k', a', stk', h⟩
      rcases hs.2 with ⟨hna, hnc, hn⟩ | ⟨hsm, -, hl, n, al, hn, hal, hv⟩
      · by_cases hfull : ∃ m₁ r m₃ m₄, ToAbiRet L (L.comps a.unit) (L.enums a.unit) m a.fn.type.ret.ty.nonAtomic v m₁ r ∧
            (m₁.freeAll k.scopes).ExposeClosure [v] m₃ ∧ m₃.RevealShared m₄
        · obtain ⟨m₁, r, m₃, m₄, hto, hcl, hrs⟩ := hfull
          obtain ⟨hm₁, -⟩ := MemOKAt.pres hs.1 (toAbiRet_pres hto)
          obtain ⟨hm₂, -⟩ := MemOKAt.freeAll (bs := k.scopes) (cur := []) (by simpa using hm₁)
          exact ⟨_, _, .retOut hne hn hto hcl hrs (VerifiedCC.Proof.CStep.snapOK_snapOf
            ((exposeClosure_pres hcl).trans (revealShared_pres hrs) hm₂.1).1)⟩
        by_cases hsh : ∃ f m₁ r m₃, ToAbiRet L (L.comps a.unit) (L.enums a.unit) (m.withAddrs f) a.fn.type.ret.ty.nonAtomic v m₁ r ∧
            (m₁.freeAll k.scopes).ExposeClosure [v] m₃
        · obtain ⟨f, m₁, r, m₃, hto, hcl⟩ := hsh
          exact ⟨_, _, .retOutRefused hne hn hto hcl hfull⟩
        by_cases hr : ∃ f m₁ r, ToAbiRet L (L.comps a.unit) (L.enums a.unit) (m.withAddrs f) a.fn.type.ret.ty.nonAtomic v m₁ r
        · exact ⟨_, _, .retOutShareUB hne hn hna hr hsh⟩
        · exact ⟨_, _, .retOutUB hne hn (.inl hna) (fun t ht c hc => by
            simp at ht; subst ht; exact absurd hc (hnc c)) hr⟩
      · -- The result is returned in memory (`Step.retOutMem` and its
        -- fallbacks).
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hsm
        rcases hv with rfl | ⟨bs, rfl, hlen⟩
        · by_cases hfull : ∃ m₃ m₄, (m.freeAll k.scopes).ExposeClosure [] m₃ ∧ m₃.RevealShared m₄
          · obtain ⟨m₃, m₄, hcl, hrs⟩ := hfull
            obtain ⟨hm₂, -⟩ := MemOKAt.freeAll (bs := k.scopes) (cur := []) (by simpa using hs.1)
            exact ⟨_, _, .retOutMemMissing (w := 0) hne hp hcl hrs
              (VerifiedCC.Proof.CStep.snapOK_snapOf ((exposeClosure_pres hcl).trans (revealShared_pres hrs) hm₂.1).1)⟩
          by_cases hsh : ∃ f m₃, ((m.withAddrs f).freeAll k.scopes).ExposeClosure [] m₃
          · obtain ⟨f, m₃, hcl⟩ := hsh
            exact ⟨_, _, .retOutMemMissingRefused hne hp hcl hfull⟩
          · exact ⟨_, _, .retOutMemMissingShareUB hne hp hsh⟩
        · by_cases hw : ∃ b off blk, Mem.Resolve m (m.norm p) n al b off ∧ m.blocks b = some blk ∧
              blk.WritableBytes off n
          · obtain ⟨b, off, blk, hres, hblk, hwr⟩ := hw
            obtain ⟨bs', hps⟩ := padStore_exists hl bs
            have hst := Mem.StoreAgg.mk (m := m) (n := n) (al := al) (p := p) (bs := bs') hres hblk hwr
              (by rw [hps.2.1, hlen])
            by_cases hfull : ∃ m₁' m₂ r m₃ m₄, ((m.commit p true).update b (Mem.setBytes blk off bs')).ExposeFrags bs' m₁' ∧
                ToAbi L.target (L.comps a.unit) (L.enums a.unit) m₁' (.pointer a.fn.type.ret) (.ptr p) m₂ r ∧
                (m₂.freeAll k.scopes).ExposeClosure [.agg bs] m₃ ∧ m₃.RevealShared m₄
            · obtain ⟨m₁', m₂, r, m₃, m₄, hef, hto, hcl, hrs⟩ := hfull
              obtain ⟨hm₁, -⟩ := MemOKAt.pres hs.1 (((storeAgg_pres hst).trans (exposeFrags_pres hef)).trans
                (toAbi_pres hto))
              obtain ⟨hm₂, -⟩ := MemOKAt.freeAll (bs := k.scopes) (cur := []) (by simpa using hm₁)
              exact ⟨_, _, .retOutMem hne hp rfl hn hal hps hst hef hto hcl hrs
                (VerifiedCC.Proof.CStep.snapOK_snapOf ((exposeClosure_pres hcl).trans (revealShared_pres hrs) hm₂.1).1)⟩
            by_cases hsh : ∃ f m₁' m₂ r m₃, (((m.commit p true).update b (Mem.setBytes blk off bs')).withAddrs f).ExposeFrags bs' m₁' ∧
                ToAbi L.target (L.comps a.unit) (L.enums a.unit) m₁' (.pointer a.fn.type.ret) (.ptr p) m₂ r ∧
                (m₂.freeAll k.scopes).ExposeClosure [.agg bs] m₃
            · obtain ⟨f, m₁', m₂, r, m₃, hef, hto, hcl⟩ := hsh
              exact ⟨_, _, .retOutMemRefused hne hp rfl hn hal hps hst hef hto hcl hfull⟩
            · exact ⟨_, _, .retOutMemShareUB hne hp rfl hn hal hps hst hsh⟩
          · exact ⟨_, _, .retOutMemGone hne hp (by simp) hn hal hw⟩
  | expr e c k a stk m =>
    refine .inr (.inr (.inr (.inr (.inr ?_))))
    obtain ⟨hm, hact, P, B, hP, he, hh, hnb, hl, hc, hk⟩ := hs
    replace hc : GoodCAt ⟨fl, vo, va, am, mem⟩ L P a B c bf ∨ c = .ret := hc.imp_right (·.1)
    rcases he with he | ⟨rfl, E₀, body, hpre, hv, -⟩
    rotate_left
    · exact sePre_progress hpre hv
    cases hd : e.done with
    | none => exact expr_step E (fun h hv => def_retNotCompNA hU h (.inr hv)) (fun h hv => def_vaFixed hU h hv)
                (fun h hv => def_vaShape hU h hv)
                (by rw [hU.target]; rfl) (units_paramsNotComp hU) (units_paramsNotEnum hU)
                (units_paramsNotAtomicCplx hU) he hh hd hnb
    | some fp₀ =>
      cases e with
      | val v fp =>
        cases c with
        | discard => exact ⟨_, _, .discardV⟩
        | ite t e' =>
          cases ht : truth m v with
          | some b => exact ⟨_, _, .iteV ht⟩
          | none => exact ⟨_, _, .condUB (.inl ⟨_, _, rfl⟩) ht⟩
        | whileCond c' b' =>
          cases ht : truth m v with
          | some b => exact ⟨_, _, .whileV ht⟩
          | none => exact ⟨_, _, .condUB (.inr (.inl ⟨_, _, rfl⟩)) ht⟩
        | doCond b' c' =>
          cases ht : truth m v with
          | some b => exact ⟨_, _, .doV ht⟩
          | none => exact ⟨_, _, .condUB (.inr (.inr (.inl ⟨_, _, rfl⟩))) ht⟩
        | forCond x y z i =>
          cases ht : truth m v with
          | some b => exact ⟨_, _, .forV ht⟩
          | none => exact ⟨_, _, .condUB (.inr (.inr (.inr ⟨_, _, _, _, rfl⟩))) ht⟩
        | forStep => exact ⟨_, _, .forStepV⟩
        | switchCond body =>
          by_cases hv : ∃ n, v = .int n
          · obtain ⟨n, rfl⟩ := hv
            cases hsel : selectCase n body with
            | none => exact ⟨_, _, .switchSkip hsel⟩
            | some p =>
              obtain ⟨fs, t⟩ := p
              by_cases hen : ∃ a' m' k', Enter L a m fs (.endSwitch k) a' m' k'
              · obtain ⟨a', m', k', hen⟩ := hen
                exact ⟨_, _, .switchV hsel hen⟩
              · exact ⟨_, _, .switchEnterUB hsel (pathGood_sized hact (selectCase_good (hc.resolve_right (by simp)) hsel)) hen⟩
          · exact ⟨_, _, .switchUB fun n h => hv ⟨n, h⟩⟩
        | ret =>
          by_cases hv : v = .void
          · subst hv
            cases hvd : isVoid a.fn.type.ret.ty
            · exact ⟨_, _, .retMissingUB hvd⟩
            · exact ⟨_, _, .retV fun _ => hvd⟩
          · exact ⟨_, _, .retV fun h => absurd h hv⟩
        | init b off ty =>
          replace hc := hc.resolve_right (by simp)
          obtain ⟨⟨c', al⟩, hca⟩ := Option.isSome_iff_exists.1 (show (accessOf L.target (L.enums a.unit) ty).isSome = true from hc.1)
          cases hvol : ty.quals.volatile
          · by_cases hst : ∃ m', m.Initialise c' al (.blk b off .whole) v b off m'
            · obtain ⟨m', hst⟩ := hst
              exact ⟨_, _, .initV hca hvol hst⟩
            · exact ⟨_, _, .initUB hca hst⟩
          · -- A volatile object's initialisation (`vol := true`).
            have hcx : ¬ IsCplx L.target ty.ty := by
              cases vo
              · have h2 : ty.quals.volatile = false := hc.2.1
                rw [hvol] at h2; cases h2
              · exact hc.2.1 hvol
            by_cases hst : ∃ m₁ base m₂ m₃ av, m.Initialise c' al (.blk b off .whole) v b off m₁ ∧ m₁.Reveal b m₂ base ∧
                VolAbi L.target (L.enums a.unit) m₂ ty.ty.nonAtomic v m₃ av
            · obtain ⟨m₁, base, m₂, m₃, av, h₁, h₂, h₃⟩ := hst
              exact ⟨_, _, .initVol hca hvol h₁ h₂ h₃⟩
            · exact ⟨_, _, .initVolUB hca hvol hcx hst⟩
        | stmtVal => exact (hc.resolve_right (by simp)).elim
        | asmOp => exact (hc.resolve_right (by simp)).elim
        | initBF _ _ _ _ => exact (hc.resolve_right (by simp)).elim
        | vlaBound b ty =>
          obtain ⟨hva, ⟨kb, hkb⟩, x, lv, hxB, hxb, hlv, rfl, hal⟩ := hc.resolve_right (by simp)
          subst hva
          obtain ⟨⟨c', al⟩, hca⟩ := Option.isSome_iff_exists.1 (Option.isSome_of_any hal)
          rw [hca] at hal; simp only [Option.any_some, beq_iff_eq] at hal
          by_cases hv : ∃ n, v = .int n ∧ 0 < n ∧ InRange L.target kb n
          · obtain ⟨n, rfl, hpos, hin⟩ := hv
            obtain ⟨m', hst⟩ := vlaBound_init hU hm hact (hsh rfl).1 hP hk hxB hxb hlv hkb hca hal
              (convInt L.target kb n)
            exact ⟨_, _, .vlaBoundV hpos hkb hin hca hst⟩
          · refine ⟨_, _, .vlaBoundUB hkb fun n hn => ?_⟩
            subst hn
            by_cases h1 : 0 < n
            · exact .inr fun h2 => hv ⟨n, rfl, h1, h2⟩
            · exact .inl (by omega)
        | vlaAlloc => exact (hc.resolve_right (by simp)).elim
        | initHold => exact ⟨_, _, .initHoldV⟩
        | tmps => exact ⟨_, _, .tmpsEnd (by simp [RExpr.done])⟩
      | loc p fp =>
        cases c with
        | discard => exact ⟨_, _, .discardL⟩
        | tmps => exact ⟨_, _, .tmpsEnd (by simp [RExpr.done])⟩
        | _ => exact False.elim (hl.resolve_left fun h => by cases h)
      | _ => simp [RExpr.done] at hd
  | stmt st k a stk m =>
    refine .inr (.inr (.inr (.inr (.inr ?_))))
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    rcases hk with hk | ⟨rfl, rfl⟩
    rotate_left
    · exact ⟨_, _, .nullStop⟩
    cases st with
    | expr e => exact ⟨_, _, .exprS⟩
    | init x steps =>
      obtain ⟨hx, ty, hty, -⟩ := hg.init
      obtain ⟨lv, hlv, -⟩ := varTy_localVar hty
      obtain ⟨b, hbm, hb⟩ := hk.bound x hx
      cases hc : holdsComp lv.type.ty
      · exact ⟨_, _, .initS hb hlv (.inl hc)⟩
      · obtain ⟨lv', blk, hlv', hblk, hsz⟩ := hact.bound x b hb
        rw [hlv] at hlv'; cases hlv'
        obtain ⟨blk', hblk', hal, -⟩ := hm.2.1.2 b (List.mem_append_left _ hbm)
        rw [hblk] at hblk'; cases hblk'
        cases hw : wholeInit steps
        · exact ⟨_, _, .initAgg hb hlv hc hw hsz hblk hal (Nat.le_refl _)⟩
        · exact ⟨_, _, .initS hb hlv (.inr hw)⟩
    | block xs body =>
      by_cases hal : ∃ a' m' bs, AllocLocals L a m xs.toList a' m' bs
      · obtain ⟨a', m', bs, hal⟩ := hal
        exact ⟨_, _, .block hal⟩
      · refine ⟨_, _, .blockUB (fun x hx => ?_) hal⟩
        obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 (hg.block.2.1 x hx)
        obtain ⟨lv, hlv, -⟩ := varTy_localVar hty
        exact ⟨lv, hlv, hact.sizes lv (localVar_mem hlv)⟩
    | ite c t e => exact ⟨_, _, .iteS⟩
    | «while» c body => exact ⟨_, _, .whileS⟩
    | doWhile body c => exact ⟨_, _, .doS⟩
    | «for» cond step body i =>
      cases cond with
      | some c => exact ⟨_, _, .forS⟩
      | none => exact ⟨_, _, .forNone⟩
    -- The VLA statements (`vla := true`): a bound's object is a local of
    -- the function (`Typed.stmt`, in scope by `scS`); the storage
    -- statements are not in the units (`Stmt.hasVlaStore`).
    | vlaBound bnd e =>
      cases va
      · exact absurd (vlaFree_typed hg.1) (by simp [Typed.stmt])
      · have ht := vlaFree_typed hg.1
        simp only [Typed.stmt, Bool.and_eq_true] at ht
        obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 (Option.isSome_of_any ht.1.1)
        have hlv : a.localVar bnd = some ty := by unfold Act.localVar; exact hty
        have hx : bnd ∈ B := by
          have h := hg.2.1; simp only [scS, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
        obtain ⟨b, -, hb⟩ := hk.bound bnd hx
        exact ⟨_, _, .vlaBoundS hb hlv⟩
    | vlaAlloc =>
      cases va
      · exact absurd (vlaFree_typed hg.1) (by simp [Typed.stmt])
      · exact absurd (vlaFree_store hg.1 rfl) (by simp [Stmt.hasVlaStore])
    | vlaFree =>
      cases va
      · exact absurd (vlaFree_typed hg.1) (by simp [Typed.stmt])
      · exact absurd (vlaFree_store hg.1 rfl) (by simp [Stmt.hasVlaStore])
    | vlaExit =>
      cases va
      · exact absurd (vlaFree_typed hg.1) (by simp [Typed.stmt])
      · exact absurd (vlaFree_store hg.1 rfl) (by simp [Stmt.hasVlaStore])
    | vmDecl => exact ⟨_, _, .vmDeclS⟩
    | vmStatic => exact ⟨_, _, .vmStaticS⟩
    | asm => exact absurd (vlaFree_typed hg.1) (by cases va <;> simp [Typed.stmt])
    | pragma => exact absurd (vlaFree_typed hg.1) (by cases va <;> simp [Typed.stmt])
    | computedGoto => exact absurd (vlaFree_typed hg.1) (by cases va <;> simp [Typed.stmt])
    | ret e =>
      cases e with
      | some e => exact ⟨_, _, .retSome⟩
      | none => exact ⟨_, _, .retNone⟩
    | null =>
      cases k with
      | stop => exact ⟨_, _, .nullStop⟩
      | seq rest k =>
        cases rest with
        | nil => exact ⟨_, _, .nullSeqEnd⟩
        | cons s rest => exact ⟨_, _, .nullSeq⟩
      | endBlock => exact ⟨_, _, .nullEnd⟩
      | loopWhile => exact ⟨_, _, .nullWhile⟩
      | loopDo => exact ⟨_, _, .nullDo⟩
      | endSwitch => exact ⟨_, _, .nullSwitch⟩
      | stmtExpr bs v body e c k =>
        obtain ⟨rfl, rfl, rfl, hse, -, -⟩ := hk
        exact seHole_progress hse
      | loopFor cond step body i k =>
        cases step with
        | some e => exact ⟨_, _, .nullForStep⟩
        | none => exact ⟨_, _, .nullFor⟩
      | initRest b ty steps k =>
        cases steps with
        | nil => exact ⟨_, _, .initNil⟩
        | cons st rest =>
          obtain ⟨hsteps, ⟨x, lv, hx, hb, hlv, hty⟩, hk'⟩ := hk
          obtain ⟨h₁, -⟩ := hsteps st (List.mem_cons_self ..)
          cases st with
          | store path e =>
            obtain ⟨off, sty, hsub, -⟩ := store_notComp (vlaFree_typed h₁)
            exact ⟨_, _, .initStore (by rw [hU.target, comps_of_unit hP, enums_of_unit hP]; exact hsub)⟩
          | zero path =>
            replace h₁ := vlaFree_typed h₁
            simp only [Typed.initStep] at h₁
            split at h₁
            · rename_i off sty hsub
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at h₁
              obtain ⟨⟨h₁, hnv⟩, hva⟩ := h₁
              have hinh : inheritsVol (L.comps a.unit) ty path.toList sty = false := by
                rw [comps_of_unit hP]; simp [inheritsVol, show volAbove P.composites ty path.toList = false from hva]
              replace hsub : subobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, sty) := by
                rw [hU.target, comps_of_unit hP, enums_of_unit hP]; exact hsub
              obtain ⟨lv', blk, hlv', hblk, hsz⟩ := hact.bound x b hb
              rw [hlv] at hlv'
              cases hlv'
              rw [hty, hU.target, comps_of_unit hP, enums_of_unit hP] at hsz
              obtain ⟨n, hn, hle⟩ := fits_bound (X := ctxOf P a) h₁ hsz
              replace hn : objSize L.target (L.comps a.unit) (L.enums a.unit) sty.ty = some n := by
                rw [hU.target, comps_of_unit hP, enums_of_unit hP]; exact hn
              obtain ⟨b', hb'm, hb'⟩ := GoodKAt.bound hk' x hx
              rw [hb] at hb'
              cases hb'
              obtain ⟨blk', hblk', hal, -⟩ := hm.2.1.2 b (List.mem_append_left _ hb'm)
              rw [hblk] at hblk'
              cases hblk'
              exact ⟨_, _, .initZero hsub hnv (.inl hinh) hn hblk hal hle⟩
            · cases h₁
          | string path units count =>
            obtain ⟨off, sty, ek, qs, al, n, hsub, hsty, -, hnv, hva, hc, hn, hf⟩ := Typed.strStep_facts (vlaFree_typed h₁)
            replace hsub : subobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, sty) := by
              rw [hU.target, comps_of_unit hP, enums_of_unit hP]; exact hsub
            replace hva : volAbove (L.comps a.unit) ty path.toList = false := by
              rw [comps_of_unit hP]; exact hva
            obtain ⟨lv', blk, hlv', hblk, hsz⟩ := hact.bound x b hb
            rw [hlv] at hlv'
            cases hlv'
            rw [hty, hU.target, comps_of_unit hP, enums_of_unit hP] at hsz
            obtain ⟨sz, hsz', hle⟩ := fits_bound (X := ctxOf P a) hf hsz
            rw [hsty] at hsz'
            simp only [objSize, scalarSize, Option.map_some, Option.some.injEq] at hsz'
            obtain ⟨b', hb'm, hb'⟩ := GoodKAt.bound hk' x hx
            rw [hb] at hb'
            cases hb'
            obtain ⟨blk', hblk', hal, -⟩ := hm.2.1.2 b (List.mem_append_left _ hb'm)
            rw [hblk] at hblk'
            cases hblk'
            exact ⟨_, _, .initString (q := .mk (.int ek) qs al) hsub hsty rfl hnv hva hc hn hblk hal
              (by rw [hU.target]; simp only [unitSize]; rw [← hsz'] at hle; simpa [ctxOf, hU.target] using hle)⟩
      | initSlots b ty slots k =>
        cases slots with
        | nil => exact ⟨_, _, .initSlotsNil⟩
        | cons sl rest =>
          cases sl with
          | step st => exact ⟨_, _, .initSlotsStep⟩
          | held path e v fp =>
            obtain ⟨hsl, -, -⟩ := hk
            obtain ⟨h₁, -⟩ := hsl _ (List.mem_cons_self ..)
            obtain ⟨off, sty, hsub, -⟩ := store_notComp (vlaFree_typed h₁)
            exact ⟨_, _, .initSlotsHeld (by rw [hU.target, comps_of_unit hP, enums_of_unit hP]; exact hsub)⟩
    | «break» =>
      obtain ⟨bs, k', h⟩ := inBrk_breakOut (k := k) (by simpa [Typed.jumps] using hj.1)
      exact ⟨_, _, .breakS h⟩
    | «continue» =>
      obtain ⟨bs, k', h⟩ := inLoop_continueAt (k := k) (by simpa [Typed.jumps] using hj.1)
      exact ⟨_, _, .continueS h⟩
    | switch e body => exact ⟨_, _, .switchS⟩
    | case lo hi s => exact ⟨_, _, .caseS⟩
    | default s => exact ⟨_, _, .defaultS⟩
    | label l s => exact ⟨_, _, .labelS⟩
    | goto l =>
      obtain ⟨⟨fs, t⟩, hseek⟩ := Option.isSome_iff_exists.1 (seek_label (entryS a.body) (by rw [labelNames_entryS]; exact hg.goto_label))
      cases hkp : keptPart a k.scopes fs k.base with
      | mk k₁ rest =>
      by_cases hleave : ∃ b ∈ k.scopes, b ∉ k₁.scopes
      · exact ⟨_, _, .gotoLeave hseek hkp hleave⟩
      · have hall : ∀ b ∈ k.scopes, b ∈ k₁.scopes := fun b hb =>
          Classical.byContradiction fun h => hleave ⟨b, hb, h⟩
        by_cases hen : ∃ a' m' k', Enter L a m rest k₁ a' m' k'
        · obtain ⟨a', m', k', hen⟩ := hen
          exact ⟨_, _, .gotoS hseek hkp hall hen⟩
        · exact ⟨_, _, .gotoUB hseek hkp hall (goto_sized hU hm hact hP hk hseek hkp) hen⟩

end VerifiedCC.Proof.Progress
