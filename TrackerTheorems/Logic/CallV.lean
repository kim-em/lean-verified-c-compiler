/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Call1
import TrackerTheorems.Logic.OutCall
import TrackerTheorems.Logic.Internal

/-!
# A call of the environment with one argument of any value

`f(e)` ready to be made with the argument's value `x` of any kind
(`readyV`: a pointer, for the string the stdio functions are passed),
generalising `ready1`'s integer. Its steps are its call steps
(`step_readyV`), where the preconditions of its call hold (`PreOK`,
in place of `EnvSpec.PreTrue`). A call of a function of the
environment (`CallStep.external`) is its event `extCall`, and then the
environment waits in the call, in the memory after the argument was
passed (`ToAbiList`), what it reaches shared (`Mem.ExposeClosure`) and
the shared bytes' fragments resolved (`Mem.RevealShared`); where no
such preparation exists (`ExtPrep`), the call is refused
(`CallStep.placeRefused`)
(`callStep_readyV`). From there every execution reaches the call's
continuation given for each such outcome (`reach_readyV`); a
derivation of the wait itself is `reach_outWait`'s for an output call.

The premise `hex` is one legal outcome of the call: its definition, the
arguments' ABI values and the sharing of what they reach. For a pointer
argument whose block has no address yet, passing it places the block
(`Mem.PtrToInt`), so `hex` includes the exposure premise of
docs/design/TRACKER-THEOREMS.md section 3.5. Its resolution of the
shared bytes' fragments (`Mem.RevealShared`) is a preparation of the
call (`ExtPrep`), so it also excludes the refusal.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.Sem TrackerTheorems.Run LeanCFrontend LeanCFrontend.Ast

/-- The call ready to be made: `f`'s block `bf`, the argument's value `x`. -/
abbrev readyV (r : VarRef) (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos) (e : Ast.Expr) (fty : FunType)
    (gen : Bool) (ty : QualType) (bf : BlockId) (x : Val) (fpa : Footprint) : RExpr :=
  .op (.call (decayE r t lv pT lf) #[e] fty gen) ty [.val (.ptr (.blk bf 0 .whole)) [], .val x fpa]

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {r : VarRef} {t : QualType}
  {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
  {bf : BlockId} {x : Val} {fpa : Footprint} {c : ExprCont} {kk : Cont} {stk : List Frame}

theorem readyV_plug {r₀ y r' : RExpr} (hp : Plug (readyV r t lv pT lf e fty gen ty bf x fpa) r₀ y r') :
    (r₀ = readyV r t lv pT lf e fty gen ty bf x fpa ∧ r' = y) ∨ ∃ w fp, r₀ = .val w fp := by
  rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
  · exact .inl ⟨rfl, rfl⟩
  · obtain ⟨rfl, -⟩ := plug_val hp₁; exact .inr ⟨_, _, rfl⟩
  · obtain ⟨rfl, -⟩ := plug_val hp₁; exact .inr ⟨_, _, rfl⟩

theorem readyV_redexes : Redexes L a m (readyV r t lv pT lf e fty gen ty bf x fpa) :=
  .op (.inr ⟨_, _, _, _, _, _, rfl, fun i st r => by
      match i with
      | 0 => simp
      | 1 => simp
      | _ + 2 => simp⟩)
    (fun k hk => by simp at hk; rcases hk with rfl | rfl <;> exact .val)

/-- The ready call has no conflict, whatever its argument's footprint:
its designator's is empty. -/
theorem readyV_nc : ¬ ExprConflict (readyV r t lv pT lf e fty gen ty bf x fpa) := by
  rintro ⟨n, ty', kids, r', e', hp, hc⟩
  rcases readyV_plug hp with ⟨he, -⟩ | ⟨w, fp, he⟩
  · cases he
    obtain ⟨i, j, ki, kj, hij, hi, hj, y, hy, z, hz, -⟩ := hc.of_unseq
    match i, j, hi, hj with
    | 0, _, hi, _ => simp at hi; subst hi; simp [RExpr.touched] at hy
    | _, 0, _, hj => simp at hj; subst hj; simp [RExpr.touched] at hz
    | 1, 1, _, _ => exact hij rfl
    | i + 2, _, hi, _ => simp at hi
    | _, j + 2, _, hj => simp at hj
  · cases he

/-- **The steps of a call ready to be made** are its call steps, where
its preconditions hold (`PreOK`). -/
theorem step_readyV (hpre : PreOK L E log (readyV r t lv pT lf e fty gen ty bf x fpa) a m) (hc : NotAsm c)
    (hcs : ∃ l s, CallStep L E log (readyV r t lv pT lf e fty gen ty bf x fpa) c kk a stk m l s)
    {l : Option Event} {s : State} (hs : Step L E log (.expr (readyV r t lv pT lf e fty gen ty bf x fpa) c kk a stk m) l s) :
    CallStep L E log (readyV r t lv pT lf e fty gen ty bf x fpa) c kk a stk m l s := by
  have hx := readyV_redexes (L := L) (a := a) (m := m) (r := r) (t := t) (lv := lv) (pT := pT) (lf := lf) (e := e)
    (fty := fty) (gen := gen) (ty := ty) (bf := bf) (x := x) (fpa := fpa)
  rcases step_callsP hpre hx.plug hx.plugRet readyV_nc rfl hc
      (fun _ _ _ _ _ _ _ _ _ _ _ => hcs) hs with ⟨-, r₀, y, r', m', hp, hi, hr, -⟩ | h
  · rcases readyV_plug hp with ⟨rfl, -⟩ | ⟨w, fp, rfl⟩
    · exact absurd rfl (hi.notCall _ _ _ _ _ _)
    · cases hr
  · exact h

/-- A call step of the ready call gives a step. -/
theorem step_of_readyV {l : Option Event} {s : State}
    (hcs : CallStep L E log (readyV r t lv pT lf e fty gen ty bf x fpa) c kk a stk m l s) :
    Step L E log (.expr (readyV r t lv pT lf e fty gen ty bf x fpa) c kk a stk m) l s :=
  .call readyV_nc hcs (by simp [RExpr.rmwOpen, heldRead, rmwOpenList])

/-- **A call of a function of the environment**, ready with the argument
`x`, whose result is not returned in memory (`hrm`): its call steps are
`CallStep.external`'s, the event `extCall`, and
then the environment waits in the call, in the memory after the
argument was passed, what it reaches shared and its fragments
resolved, its definition bound; or `CallStep.placeRefused`'s, where the
call has no preparation (`ExtPrep`). -/
theorem callStep_readyV {sym : String} (hblk : ∃ blk, m.blocks bf = some blk ∧ blk.kind = .function none sym)
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = false)
    {l : Option Event} {s : State} (hs : CallStep L E log (readyV r t lv pT lf e fty gen ty bf x fpa) c kk a stk m l s) :
    (l = none ∧ s = .refused ∧ ¬ ExtPrep L a.unit m [e.ty.ty] [x]) ∨
    ∃ sp h t' knr m₁ abis m₂ m₃, l = some (.extCall sym abis sp) ∧
      ExtCallOK L E m a.unit sym fty [e.ty.ty] [x] h t' knr ∧
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m [(e.ty.ty, x)] m₁ abis ∧ m₁.ExposeClosure [x] m₂ ∧
      m₂.RevealShared m₃ ∧
      (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m₃.histView log))
        (m₃.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) [e.ty.ty] [x]) m₃.sharedView ∧
      s = .wait (.pending sym abis [] fty.ret (.hole [[], fpa].flatten) c kk a :: stk) (m₃.recordExt sym h ⟨a.unit, fty, [e.ty.ty], [x]⟩).pushView := by
  obtain ⟨blk, hb, hkd⟩ := hblk
  cases hs with
  | internal hp hv _ hn hb' _ hk =>
    rcases readyV_plug hp with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
    simp [valsOf] at hv; obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn; obtain ⟨rfl, rfl⟩ := hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
  | internalVol hp hv _ hn hb' _ hk =>
    rcases readyV_plug hp with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
    simp [valsOf] at hv; obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn; obtain ⟨rfl, rfl⟩ := hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
  | internalVa hp hv _ hn hb' _ hk | internalMem hp hv _ hn hb' _ hk | internalMemVol hp hv _ hn hb' _ hk =>
    rcases readyV_plug hp with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
    simp [valsOf] at hv; obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn; obtain ⟨rfl, rfl⟩ := hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
  | external hp hv _ hn hb' _ hk hx _ _ hpre hta _ hxc hrs =>
    rcases readyV_plug hp with ⟨he, rfl⟩ | ⟨w, fp, he⟩
    · cases he
      simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
      simp [Mem.norm] at hn; obtain ⟨rfl, rfl⟩ := hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
      exact .inr ⟨_, _, _, _, _, _, _, _, rfl, hx, by simpa using hta, hxc, hrs, by simpa using hpre, rfl⟩
    · cases he
  | externalMem hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr | placeMemRefused hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
    rcases readyV_plug hp with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
    rw [hrm] at hr; cases hr
  | placeRefused hp hv _ hn hb' _ hk _ _ _ _ hno =>
    rcases readyV_plug hp with ⟨he, -⟩ | ⟨w, fp, he⟩
    · cases he
      simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
      exact .inl ⟨rfl, rfl, by simpa using hno⟩
    · cases he

end

/-- **A call of a function of the environment, ready with the argument
`x`** (module documentation), whose result is not returned in memory
(`hrm`; the witness `hex` alone does not give a call whose result is):
with its preconditions (`hpre`) and a
first outcome of the call (`hex`, a witness of a legal call of the
environment, with the argument's ABI conversion and sharing, and a
placement where the argument needs one), every execution makes the call and reaches the wait
the continuation `hk` gives for every outcome. -/
theorem reach_readyV {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {r : VarRef}
    {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} {fty : FunType} {gen : Bool}
    {ty : QualType} {bf : BlockId} {x : Val} {fpa : Footprint} {c : ExprCont} {kk : Cont} {stk : List Frame}
    {sym : String} {P : List Event → Prop} {W Q : State × List Event → Prop}
    (hc : NotAsm c)
    (hblk : ∃ blk, m.blocks bf = some blk ∧ blk.alive = true ∧ blk.kind = .function none sym)
    (hna : noAbiTy L.target fty.ret.ty = false) (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = false)
    (hpre : PreOK L E log (readyV r t lv pT lf e fty gen ty bf x fpa) a m)
    (hex : ∃ h t' knr m₁ abis m₂ m₃, ExtCallOK L E m a.unit sym fty [e.ty.ty] [x] h t' knr ∧
      ¬ VarAggs t'.params.length [e.ty.ty] ∧
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m [(e.ty.ty, x)] m₁ abis ∧ abis.length = 1 ∧
      m₁.ExposeClosure [x] m₂ ∧ m₂.RevealShared m₃ ∧
      (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m₃.histView log))
        (m₃.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) [e.ty.ty] [x]) m₃.sharedView)
    (hP : P log)
    (hk : ∀ sp h t' knr m₁ abis m₂ m₃, ExtCallOK L E m a.unit sym fty [e.ty.ty] [x] h t' knr →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m [(e.ty.ty, x)] m₁ abis → m₁.ExposeClosure [x] m₂ →
      m₂.RevealShared m₃ →
      (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m₃.histView log))
        (m₃.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) [e.ty.ty] [x]) m₃.sharedView →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.wait (.pending sym abis [] fty.ret (.hole [[], fpa].flatten) c kk a :: stk) (m₃.recordExt sym h ⟨a.unit, fty, [e.ty.ty], [x]⟩).pushView,
          log ++ [.extCall sym abis sp])) :
    Reach (openLTS L E) (fun c => P c.2) W Q (.expr (readyV r t lv pT lf e fty gen ty bf x fpa) c kk a stk m, log) := by
  obtain ⟨blk, hb, hal, hkd⟩ := hblk
  obtain ⟨h₀, t₀, knr₀, m₁₀, abis₀, m₂₀, m₃₀, hx₀, hva₀, hta₀, hlen₀, hxc₀, hrs₀, hpre₀⟩ := hex
  have hcs : CallStep L E log (readyV r t lv pT lf e fty gen ty bf x fpa) c kk a stk m
      (some (.extCall sym abis₀ 0))
      (.wait (.pending sym abis₀ [] fty.ret (.hole [[], fpa].flatten) c kk a :: stk)
        (m₃₀.recordExt sym h₀ ⟨a.unit, fty, [e.ty.ty], [x]⟩).pushView) :=
    .external .here rfl noConflict_nil_pair (by simp [Mem.norm]; rfl) hb hal hkd hx₀ hna (by simpa using hva₀)
      (by simpa using hpre₀) (by simpa using hta₀) (by simpa using hlen₀) hxc₀ hrs₀ hrm (sp := 0)
  refine .step hP (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS])
    (by simp [openLTS]) ⟨_, (_, _), step_of_readyV hcs, rfl⟩ fun l s hs => ?_
  obtain ⟨hs, hlog⟩ := hs
  rcases callStep_readyV ⟨blk, hb, hkd⟩ hrm (step_readyV hpre hc ⟨_, _, hcs⟩ hs) with
    ⟨-, -, hno⟩ | ⟨sp, h, t', knr, m₁, abis, m₂, m₃, rfl, hx, hta, hxc, hrs, hpr, hs1⟩
  · exact absurd ⟨_, _, _, _, by simpa using hta₀, by simpa using hlen₀, hxc₀, hrs₀⟩ hno
  rcases s with ⟨s, lg⟩
  simp only at hs1 hlog; subst hs1; subst hlog
  simpa using hk sp h t' knr m₁ abis m₂ m₃ hx hta hxc hrs hpr

/-! ### Several pure arguments -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {r : VarRef} {t : QualType}
  {lv : SrcPos} {pT : QualType} {lf : SrcPos} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
  {bf : BlockId} {vs : List Val} {kas : List RExpr} {c : ExprCont} {kk : Cont} {stk : List Frame}

/-- `step_readyN` with the preconditions proved (`PreOK`). -/
theorem step_readyNP (hpre : PreOK L E log (readyN r t lv pT lf es fty gen ty bf kas) a m) (hc : NotAsm c)
    (hav : ArgVals kas vs)
    (hcs : ∃ l s, CallStep L E log (readyN r t lv pT lf es fty gen ty bf kas) c kk a stk m l s)
    {l : Option Event} {s : State} (hs : Step L E log (.expr (readyN r t lv pT lf es fty gen ty bf kas) c kk a stk m) l s) :
    CallStep L E log (readyN r t lv pT lf es fty gen ty bf kas) c kk a stk m l s := by
  have hx := readyN_redexes (L := L) (a := a) (m := m) (r := r) (t := t) (lv := lv) (pT := pT) (lf := lf) (es := es)
    (fty := fty) (gen := gen) (ty := ty) (bf := bf) hav
  rcases step_callsP hpre hx.plug hx.plugRet (not_exprConflict_of_reads (readyN_reads hav)) rfl hc
      (fun _ _ _ _ _ _ _ _ _ _ _ => hcs) hs with ⟨-, r₀, x, r', m', hp, hi, hr, -⟩ | h
  · rcases readyN_plug hav hp with ⟨rfl, -⟩ | ⟨w, fp, rfl⟩
    · exact absurd rfl (hi.notCall _ _ _ _ _ _)
    · cases hr
  · exact h

theorem step_of_readyNP (hav : ArgVals kas vs) {l : Option Event} {s : State}
    (hcs : CallStep L E log (readyN r t lv pT lf es fty gen ty bf kas) c kk a stk m l s) :
    Step L E log (.expr (readyN r t lv pT lf es fty gen ty bf kas) c kk a stk m) l s :=
  .call (not_exprConflict_of_reads (readyN_reads hav)) hcs (readyN_rmwOpen hav)

/-- **A call of a function of the environment, ready with pure
arguments**, whose result is not returned in memory (`hrm`): its call
steps are `CallStep.external`'s and `CallStep.placeRefused`'s. -/
theorem callStep_readyN {sym : String} (hav : ArgVals kas vs)
    (hblk : ∃ blk, m.blocks bf = some blk ∧ blk.kind = .function none sym)
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = false)
    {l : Option Event} {s : State} (hs : CallStep L E log (readyN r t lv pT lf es fty gen ty bf kas) c kk a stk m l s) :
    (l = none ∧ s = .refused ∧ ¬ ExtPrep L a.unit m (es.toList.map (·.ty.ty)) vs) ∨
    ∃ sp h t' knr m₁ abis m₂ m₃ e', l = some (.extCall sym abis sp) ∧
      Plug (readyN r t lv pT lf es fty gen ty bf kas) (.op (.call (decayE r t lv pT lf) es fty gen) ty
        (.val (.ptr (.blk bf 0 .whole)) [] :: kas)) (.hole ([] :: (C.valsOf kas).elim [] (·.2)).flatten) e' ∧
      ExtCallOK L E m a.unit sym fty (es.toList.map (·.ty.ty)) vs h t' knr ∧
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((es.toList.map (·.ty.ty)).zip vs) m₁ abis ∧
      m₁.ExposeClosure vs m₂ ∧ m₂.RevealShared m₃ ∧
      (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m₃.histView log))
        (m₃.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (es.toList.map (·.ty.ty)) vs) m₃.sharedView ∧
      s = .wait (.pending sym abis [] fty.ret e' c kk a :: stk) (m₃.recordExt sym h ⟨a.unit, fty, es.toList.map (·.ty.ty), vs⟩).pushView := by
  obtain ⟨blk, hb, hkd⟩ := hblk
  obtain ⟨fps, hvk, -⟩ := hav.valsOf
  cases hs with
  | internal hp hv _ hn hb' _ hk =>
    rcases readyN_plug hav hp with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
    simp [valsOf, hvk] at hv; obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn; obtain ⟨rfl, rfl⟩ := hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
  | internalVol hp hv _ hn hb' _ hk =>
    rcases readyN_plug hav hp with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
    simp [valsOf, hvk] at hv; obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn; obtain ⟨rfl, rfl⟩ := hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
  | internalVa hp hv _ hn hb' _ hk | internalMem hp hv _ hn hb' _ hk | internalMemVol hp hv _ hn hb' _ hk =>
    rcases readyN_plug hav hp with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
    simp [valsOf, hvk] at hv; obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn; obtain ⟨rfl, rfl⟩ := hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
  | external hp hv _ hn hb' _ hk hx _ _ hpre hta _ hxc hrs =>
    rcases readyN_plug hav hp with ⟨he, rfl⟩ | ⟨w, fp, he⟩
    · cases he
      simp [valsOf, hvk] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
      simp [Mem.norm] at hn; obtain ⟨rfl, rfl⟩ := hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
      exact .inr ⟨_, _, _, _, _, _, _, _, _, rfl, by simpa [hvk] using hp, hx, hta, hxc, hrs, hpre, rfl⟩
    · cases he
  | externalMem hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr | placeMemRefused hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
    rcases readyN_plug hav hp with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
    rw [hrm] at hr; cases hr
  | placeRefused hp hv _ hn hb' _ hk _ _ _ _ hno =>
    rcases readyN_plug hav hp with ⟨he, -⟩ | ⟨w, fp, he⟩
    · cases he
      simp [valsOf, hvk] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
      exact .inl ⟨rfl, rfl, hno⟩
    · cases he

end

/-- **A call of a function of the environment, ready with pure
arguments** (as `reach_readyV`, whose result is not returned in memory,
`hrm`): with its preconditions and a first
outcome of the call, every execution makes the call and reaches the
wait the continuation gives for every outcome, the call the whole of
its operand: the hole, with the footprint of the evaluated arguments. -/
theorem reach_readyN {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {r : VarRef}
    {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
    {ty : QualType} {bf : BlockId} {vs : List Val} {kas : List RExpr} {c : ExprCont} {kk : Cont} {stk : List Frame}
    {sym : String} {P : List Event → Prop} {W Q : State × List Event → Prop}
    (hc : NotAsm c) (hav : ArgVals kas vs)
    (hblk : ∃ blk, m.blocks bf = some blk ∧ blk.alive = true ∧ blk.kind = .function none sym)
    (hna : noAbiTy L.target fty.ret.ty = false) (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = false)
    (hpre : PreOK L E log (readyN r t lv pT lf es fty gen ty bf kas) a m)
    (hex : ∃ h t' knr m₁ abis m₂ m₃, ExtCallOK L E m a.unit sym fty (es.toList.map (·.ty.ty)) vs h t' knr ∧
      ¬ VarAggs t'.params.length (es.toList.map (·.ty.ty)) ∧
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((es.toList.map (·.ty.ty)).zip vs) m₁ abis ∧
      abis.length = vs.length ∧ m₁.ExposeClosure vs m₂ ∧ m₂.RevealShared m₃ ∧
      (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m₃.histView log))
        (m₃.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (es.toList.map (·.ty.ty)) vs) m₃.sharedView)
    (hP : P log)
    (hk : ∀ fps, C.valsOf kas = some (vs, fps) → ∀ sp h t' knr m₁ abis m₂ m₃,
      ExtCallOK L E m a.unit sym fty (es.toList.map (·.ty.ty)) vs h t' knr →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((es.toList.map (·.ty.ty)).zip vs) m₁ abis →
      m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ →
      (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m₃.histView log))
        (m₃.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (es.toList.map (·.ty.ty)) vs) m₃.sharedView →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.wait (.pending sym abis [] fty.ret (.hole ([] :: fps).flatten) c kk a :: stk)
          (m₃.recordExt sym h ⟨a.unit, fty, es.toList.map (·.ty.ty), vs⟩).pushView, log ++ [.extCall sym abis sp])) :
    Reach (openLTS L E) (fun c => P c.2) W Q (.expr (readyN r t lv pT lf es fty gen ty bf kas) c kk a stk m, log) := by
  obtain ⟨blk, hb, hal, hkd⟩ := hblk
  obtain ⟨h₀, t₀, knr₀, m₁₀, abis₀, m₂₀, m₃₀, hx₀, hva₀, hta₀, hlen₀, hxc₀, hrs₀, hpre₀⟩ := hex
  obtain ⟨fps, hvk, hrd⟩ := hav.valsOf
  have hcs : CallStep L E log (readyN r t lv pT lf es fty gen ty bf kas) c kk a stk m
      (some (.extCall sym abis₀ 0))
      (.wait (.pending sym abis₀ [] fty.ret (.hole ([] :: fps).flatten) c kk a :: stk)
        (m₃₀.recordExt sym h₀ ⟨a.unit, fty, es.toList.map (·.ty.ty), vs⟩).pushView) :=
    .external (p := .blk bf 0 .whole) (vs := vs) (fps := [] :: fps) .here (by simp [valsOf, hvk]) (noConflict_reads (by simpa [reads_nil] using hrd))
      (by simp [Mem.norm]; rfl) hb hal hkd hx₀ hna hva₀ hpre₀ hta₀ hlen₀ hxc₀ hrs₀ hrm (sp := 0)
  refine .step hP (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS])
    (by simp [openLTS]) ⟨_, (_, _), step_of_readyNP hav hcs, rfl⟩ fun l s hs => ?_
  obtain ⟨hs, hlog⟩ := hs
  rcases callStep_readyN hav ⟨blk, hb, hkd⟩ hrm (step_readyNP hpre hc hav ⟨_, _, hcs⟩ hs) with
    ⟨-, -, hno⟩ | ⟨sp, h, t', knr, m₁, abis, m₂, m₃, e', rfl, hpl, hx, hta, hxc, hrs, hpr, hs1⟩
  · exact absurd ⟨_, _, _, _, hta₀, hlen₀, hxc₀, hrs₀⟩ hno
  rcases s with ⟨s, lg⟩
  simp only at hs1 hlog; subst hs1; subst hlog
  rcases readyN_plug hav hpl with ⟨-, rfl⟩ | ⟨w, fp, he⟩
  · simpa [hvk] using hk fps hvk sp h t' knr m₁ abis m₂ m₃ hx hta hxc hrs hpr
  · cases he

end VerifiedCC.Logic
