/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.StartMem
import VerifiedCC.Proof.Lower.SettingVolTests

/-!
# The volatile non-vacuity instance, unconditional (c-2c follow-up)

`SettingVolTests` proves the whole simulation at `vol := true` for
`volatile int v; int f(void) { v = 3; return v; }` (`rUnit_refines`)
from any startup memory, and that at any state with the invariant whose
redex is the read of `v`, the read is in `v`'s block (`rRead_block`).
This module discharges both hypotheses:

- **A startup memory exists** (`initMem_exists`):
  `VerifiedCC.Main.StartBuild.startMem_spec` (from `Main.StartMem`)
  at the unit's facts (`blockFacts`, from `rUnit_wf`) and at a concrete
  layout, `v` at 16 and `f` at 32 (`FL`, `addrFacts`). Its
  initialisers are defined (`startupOK`), so it is an initial state of
  the open semantics (`openInit_exists`).
- **The read is reached** (`reach`): from any startup memory, in the
  most general environment, the call in of `f` (`Step.callIn`) runs
  through the volatile store of 3 (`Step.vol`, `VolStep.store`) to the
  state whose redex is the read of `v`, with the trace of the call in
  and the store at `v`'s address (`trR`). The read then steps
  (`VolStep.load`), reading 3 with the 32-bit read event at that address
  (`reach_load`).
- There the lowering's invariant holds (`invAt_init`, `InvAt.star`),
  so `rRead_block` applies (`read_reached`), and with the existence of a
  startup memory and `rUnit_refines` the instance needs no hypothesis
  (`read_reached_closed`).

It imports `Main.StartMem` (for `startMem_spec`), so it is a test module, not
part of `VerifiedCC`.
-/

namespace VerifiedCC.VolReachTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Sem VerifiedCC.Proof.Lower
open VerifiedCC.Proof VerifiedCC.Proof.Lower.SettingVolTests VerifiedCC.Main.StartBuild

abbrev S : C.Linked := srcL [rUnit]

theorem syms : S.syms = [⟨none, "v"⟩, ⟨none, "f"⟩] := by decide +kernel
theorem strs : S.strs = [] := by decide +kernel
theorem statics : S.statics = [⟨none, "v"⟩, ⟨none, "f"⟩] := by decide +kernel
theorem loaderObjs : S.loaderObjs = [] := by decide +kernel

abbrev sv : C.Sym := ⟨none, "v"⟩
abbrev sf : C.Sym := ⟨none, "f"⟩

theorem odv : S.objDecls sv = [(0, TotalVolTests.vG)] := rfl
theorem odf : S.objDecls sf = [] := by decide +kernel
theorem fdv : S.funDefs sv = [] := rfl
theorem fdf : S.funDefs sf = [(0, rF, rBody)] := rfl
theorem fDv : S.funDecls sv = [] := rfl
theorem oDv : S.objDefs sv = [(0, TotalVolTests.vG)] := rfl
theorem oDf : S.objDefs sf = [] := by decide +kernel
theorem vsize : C.objSize S.target (S.comps 0) (S.enums 0) TotalVolTests.vG.type.ty = some 4 := by decide +kernel

theorem symSize_v : symSize S sv = 4 := by
  unfold symSize blockFor; simp only [fdv, fDv, oDv]; rfl
theorem symAlign_v : symAlign S sv = 4 := by
  unfold symAlign blockFor; simp only [fdv, fDv, oDv]; rfl
theorem symSize_f : symSize S sf = 1 := by
  unfold symSize blockFor; simp only [fdf]
theorem symAlign_f : symAlign S sf = 1 := by
  unfold symAlign blockFor; simp only [fdf]

theorem blockFacts : BlockFacts S where
  wf := rUnit_wf
  pow2 := by
    intro s hs d hd
    rw [syms] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rw [odv] at hd; simp only [List.mem_singleton] at hd; subst hd; exact ⟨by decide, by decide⟩
    · rw [odf] at hd; cases hd
  complete := by
    intro s hs hne
    rw [syms] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨_, by rw [odv]; exact List.mem_singleton_self _, 4, vsize, by decide⟩
    · exact absurd odf hne
  noLoader := loaderObjs

/-- The layout: `v` at 16, `f` at 32. -/
def FL : Bridge.FlatLayout :=
  ⟨fun s => if s = sv then some 16 else if s = sf then some 32 else none, fun _ => none, 0, 0, []⟩

def f₀ : Nat → Option (BitVec 8) := fun _ => some 0

theorem addrFacts : AddrFacts S FL f₀ where
  addr := by
    intro b s hs
    rw [statics] at hs
    match b, hs with
    | 0, hs =>
      cases hs
      refine ⟨16, rfl, ?_, by decide, ?_⟩
      · rw [stAlign_sym (s := sv) (by rw [syms]; rfl), symAlign_v]
      · rw [stSize_sym (s := sv) (by rw [syms]; rfl), symSize_v]; decide
    | 1, hs =>
      cases hs
      refine ⟨32, rfl, ?_, by decide, ?_⟩
      · rw [stAlign_sym (s := sf) (by rw [syms]; rfl), symAlign_f]
      · rw [stSize_sym (s := sf) (by rw [syms]; rfl), symSize_f]; decide
  disjoint := by
    intro b b' s s' a a' hne hs hs' ha ha'
    rw [statics] at hs hs'
    have h0 : stSize S 0 = 4 := by rw [stSize_sym (s := sv) (by rw [syms]; rfl), symSize_v]
    match b, b', hs, hs' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 0, 1, hs, hs' =>
      cases hs; cases hs'; cases ha; cases ha'; rw [h0]; left; decide
    | 1, 0, hs, hs' =>
      cases hs; cases hs'; cases ha; cases ha'; rw [h0]; right; decide
  envMapped := by intro _ _ _ _ _ _ _ _ _; rfl

/-- **A startup memory of the unit exists** (`startMem_spec`). -/
theorem initMem_exists : ∃ m₀, C.InitMem S m₀ :=
  ⟨_, (startMem_spec blockFacts addrFacts).1⟩

/-- The unit's static initialisers are defined in every memory
(`C.StartupOK`): its one object, `v`, has no initialiser. -/
theorem startupOK (m : C.Mem) : C.StartupOK S m := by
  have h : ∀ s ∈ S.syms, ∀ d ∈ S.objDefs s, d.2.init = none := by
    intro s hs d hd
    rw [syms] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rw [oDv] at hd; simp only [List.mem_singleton] at hd; subst hd; rfl
    · rw [oDf] at hd; cases hd
  refine ⟨fun s hs d hd i hi => ?_, fun s hs d hd i hi => ?_⟩ <;> rw [h s hs d hd] at hi <;> cases hi

/-- **The startup memory is an initial state of the open semantics**
(`C.openInit`, not its undefined case): the unit links, and the
memory of `initMem_exists` is a startup memory whose initialisers are
defined. -/
theorem openInit_exists : ∃ m₀, C.InitMem S m₀ ∧ C.openInit S (.wait [] m₀, []) :=
  ⟨_, (startMem_spec blockFacts addrFacts).1,
    rUnit_wf, rfl, _, (startMem_spec blockFacts addrFacts).1, .inl ⟨startupOK _, rfl⟩⟩

/-! ### The run to the read -/

open VerifiedCC.C in
/-- No operand of a node with unevaluated or empty-footprint operands
has conflicting accesses. -/
theorem noConflict_flat (n : ExprNode) (ty : QualType) (kids : List RExpr)
    (h : ∀ k ∈ kids, (∃ e, k = .src e) ∨ (∃ v, k = .val v []) ∨ (∃ p, k = .loc p [])) :
    ¬ ExprConflict (.op n ty kids) := by
  rintro ⟨n', ty', kids', r', e', hp, i, j, ki, kj, -, hi, -, hc⟩
  cases hp with
  | here =>
    obtain ⟨x, hx, -⟩ := hc
    rcases h ki (List.mem_of_getElem? (unseqKids_getElem? hi)) with ⟨e, rfl⟩ | ⟨v, rfl⟩ | ⟨p, rfl⟩ <;>
      simp [RExpr.touched] at hx
  | kid hk hp' =>
    rcases h _ (List.mem_of_getElem? hk) with ⟨e, rfl⟩ | ⟨v, rfl⟩ | ⟨p, rfl⟩ <;> cases hp'

theorem srcNC (e : Ast.Expr) : ¬ C.ExprConflict (.src e) := by
  rintro ⟨_, _, _, _, _, hp, _⟩; cases hp

theorem plugRed {e r r' e' : C.RExpr} (hb : r.isBuiltin = false) (h : C.Plug e r r' e') : C.PlugRed e r r' e' := by
  simp only [C.PlugRed, hb]; exact h

/-- The activation of `f` the call in starts. -/
abbrev aF : C.Act := C.Act.startIn 0 rF rBody none

abbrev kF : C.Cont := .endBlock [] .stop

/-- `v = 3;` and `return v;`. -/
abbrev st₁ : Ast.Stmt := .expr (TotalVolTests.rv (.assign TotalVolTests.gv (TotalVolTests.rv (.intConst 3)
  TotalVolTests.intTy)) TotalVolTests.intTy)
abbrev st₂ : Ast.Stmt := .ret (some (TotalVolTests.rd TotalVolTests.gv))
abbrev r3 : Ast.Expr := TotalVolTests.rv (.intConst 3) TotalVolTests.intTy

abbrev kR : C.Cont := .seq [] (.endBlock [] kF)

/-- The read of `v`: the lvalue conversion of `v`, its operand evaluated
to `v`'s block. -/
abbrev readR : C.RExpr :=
  .op (.conv .lvalue TotalVolTests.gv false false []) TotalVolTests.intTy [.loc (.blk 0 0 .whole) []]

theorem resolve_v : S.resolve 0 "v" = some 0 := by decide +kernel
theorem sv_get : S.syms[0]? = some sv := by rw [syms]; rfl
theorem sf_get : S.syms[1]? = some sf := by rw [syms]; rfl

theorem shared_of {m₀ : C.Mem} (hm : C.InitMem S m₀) {b s blk} (hs : S.syms[b]? = some s) (hu : s.unit = none)
    (hb : m₀.blocks b = some blk) : blk.shared = true ∧ ∃ a, blk.addr = some a := by
  have hsh : blk.shared = true :=
    (hm.sharedIff b blk hb).2 (.sym hs hu (C.Linked.loaderDataOf_nil loaderObjs b))
  refine ⟨hsh, Option.isSome_iff_exists.1 ?_⟩
  rw [hm.revealed b blk hb, hsh]

theorem st {log : List C.Event} {s s' : C.State} {l : Option C.Event} (h : C.Step S C.EnvSpec.any log s l s')
    {tr : List C.Event} {c : C.State × List C.Event} (h₂ : Star (C.openLTS S C.EnvSpec.any) (s', log ++ l.toList) tr c) :
    Star (C.openLTS S C.EnvSpec.any) (s, log) (l.toList ++ tr) c :=
  .step ⟨h, rfl⟩ h₂

/-- The trace of the run to the read: the environment's call of `f` at
`fa`, then the volatile store of 3 (32 bits) at `v`'s address `a₀`. -/
abbrev trR (fa a₀ : Nat) : List C.Event := [.callIn fa [] [] 0 0, .vol true a₀ (.mk 32 (BitVec.ofInt 32 3))]

/-- An integer byte list exposes nothing. -/
theorem exposeFrags_ints (m : C.Mem) : ∀ ws : List (BitVec 8), C.Mem.ExposeFrags m (ws.map .int) m
  | [] => .nil
  | _ :: ws => .other (fun _ _ h => by cases h) (exposeFrags_ints m ws)

/-- An integer byte list reads as its bytes. -/
theorem intBytes_ints (m : C.Mem) : ∀ ws : List (BitVec 8), C.Mem.intBytes m (ws.map .int) = some ws
  | [] => rfl
  | w :: ws => by
    have := intBytes_ints m ws
    simp only [C.Mem.intBytes, List.map_cons, List.mapM_cons, C.Mem.intByte] at this ⊢
    rw [this]; rfl

theorem dec3 : C.intOfBytes true (C.bytesOfInt 4 3) = 3 := by decide

/-- The run to the read and, from there, the read's step: the volatile
load of `v` reads 3, with the 32-bit read event at `v`'s address. -/
theorem reach_step {m₀ : C.Mem} (hm : C.InitMem S m₀) :
    ∃ fa a₀ log m, (∃ blk, m₀.blocks 0 = some blk ∧ blk.addr = some a₀) ∧
      Star (C.openLTS S C.EnvSpec.any) (.wait [] m₀, []) (trR fa a₀) (.expr readR .ret kR aF [] m, log) ∧
      ∃ fp, C.Step S C.EnvSpec.any log (.expr readR .ret kR aF [] m)
        (some (.vol false a₀ (.mk 32 (BitVec.ofInt 32 3)))) (.expr (.val (.int 3) fp) .ret kR aF [] m) := by
  obtain ⟨blk₁, hb₁, hi₁, hal₁, -, -⟩ := hm.blocks 1 sf sf_get
  obtain ⟨hsh₁, fa, hfa⟩ := shared_of hm sf_get rfl hb₁
  have hk₁ : blk₁.kind = .function (some 0) "f" := by
    cases hi₁ with
    | fnUnit hd hk => rw [fdf] at hd; cases hd; exact hk
    | fnEnv _ hd => rw [fdf] at hd; cases hd
    | objUnit hd => rw [oDf] at hd; cases hd
    | objEnv hd => rw [odf] at hd; cases hd
  have hcall : C.Step S C.EnvSpec.any [] (.wait [] m₀) (some (.callIn fa [] [] 0 0))
      (.stmt rBody.body kF aF [] m₀) :=
    C.Step.callIn (u := 0) (d := rF) (body := rBody) (dest := none) (bs := []) trivial ⟨1, blk₁, "f", hb₁, hal₁, hsh₁, hfa, hk₁, rfl, rfl⟩
      (by decide +kernel) .nil (.scalar (by decide +kernel) .nil) rfl .nil
      (fun ⟨_, _, _, _, _, _, _, _, h, _⟩ => by omega)
  obtain ⟨blk₀, hb₀, hi₀, hal₀, -, -⟩ := hm.blocks 0 sv sv_get
  obtain ⟨-, a₀, ha₀⟩ := shared_of hm sv_get rfl hb₀
  obtain ⟨hsz₀, hali₀, hkd₀, hty₀⟩ : blk₀.size = 4 ∧ blk₀.align = 4 ∧ blk₀.kind = .object true ∧
      blk₀.ty = S.declTy 0 TotalVolTests.vIntTy := by
    cases hi₀ with
    | fnUnit hd => rw [fdv] at hd; cases hd
    | fnEnv hd => exact absurd fDv hd
    | objUnit hd hn _ hs ha hk _ _ ht =>
      rw [oDv] at hd; cases hd; rw [vsize] at hn; cases hn; exact ⟨hs, ha, hk, ht⟩
    | objEnv _ hd => rw [oDv] at hd; cases hd
  have hal : C.Mem.Aligned m₀ (.blk 0 0 .whole) 4 := by
    intro pl hpl
    have := (hpl.1.1 0 blk₀ hb₀).1
    rw [hali₀] at this
    simpa [C.Mem.locOf, C.Ptr.loc] using this
  have hwr : blk₀.WritableBytes 0 4 := by
    refine ⟨by simp [C.Block.isWritable, hkd₀], fun j k _ hj hk hc => ?_⟩
    have hk8 : k < 8 := by
      apply Nat.lt_of_not_le; intro h
      have := BitVec.getLsbD_of_ge (255 : BitVec 8) k h
      simp only [] at hk; rw [this] at hk; cases hk
    unfold C.Block.ConstAt at hc
    rw [hty₀] at hc
    obtain ⟨-, -, hc⟩ := hc
    exact absurd (hc [] 0 _ _ (C.Leaf.scalar .self (fun c h => by cases h) (fun e l h => by cases h)
      (s := 4) (by decide +kernel) (Nat.zero_le _) (by omega) hk8)) (by decide)
  let bs : List C.AByte := (C.bytesOfInt 4 3).map .int
  let m₁ : C.Mem := m₀.update 0 (C.Mem.setBytes blk₀ 0 bs)
  have hst : m₀.Store (.int 4 true) 4 (.blk 0 0 .whole) (.int 3) 0 0 m₁ :=
    .mk (.blk hb₀ hal₀ (by simp [C.Block.isObject, hkd₀]) (by simp [C.Chunk.size, hsz₀]) hal) hb₀ hwr rfl
  have hb₀' : m₁.blocks 0 = some (C.Mem.setBytes blk₀ 0 bs) := by simp [m₁, C.Mem.update]
  have hrev : m₁.Reveal 0 m₁ a₀ := .known hb₀' hal₀ ha₀
  have hva : ∀ {es}, C.VolAbi S.target es m₁ (.int .int) (.int 3) m₁ (.mk (8 * 4) (BitVec.ofInt (8 * 4) 3)) :=
    .int (by decide +kernel)
  have hnc : ¬ C.WriteClash ([] ++ []) ⟨true, 0, 0, (C.Chunk.int 4 true).size, false, false,
      C.MemberRepr m₀ 0 0 TotalVolTests.gv, C.touchKindAt m₀ 0 0 (.int 4 true) TotalVolTests.gv⟩ := by
    rintro ⟨x, hx, -⟩; simp at hx
  have hNC : C.NoConflict [[], []] := by
    rintro i j f g - hi hj ⟨x, hx, -⟩
    rcases i with _ | _ | i <;> simp at hi <;> subst hi <;> simp at hx
  let E := C.EnvSpec.any
  let gv := TotalVolTests.gv
  let iT := TotalVolTests.intTy
  let K₁ : C.Cont := .seq [st₂] (.endBlock [] kF)
  let asg : ExprNode := .assign gv r3
  let tch : C.Touch := ⟨true, 0, 0, (C.Chunk.int 4 true).size, false, false,
      C.MemberRepr m₀ 0 0 gv, C.touchKindAt m₀ 0 0 (.int 4 true) gv⟩
  have h2 : ∀ log, C.Step S E log (.stmt rBody.body kF aF [] m₀) none
      (.stmt .null (.seq [st₁, st₂] (.endBlock [] kF)) aF [] m₀) := fun _ => .block .nil
  have h3 : ∀ log, C.Step S E log (.stmt .null (.seq [st₁, st₂] (.endBlock [] kF)) aF [] m₀) none
      (.stmt st₁ K₁ aF [] m₀) := fun _ => .nullSeq
  have h4 : ∀ log, C.Step S E log (.stmt st₁ K₁ aF [] m₀) none
      (.expr (.src (TotalVolTests.rv asg iT)) .discard K₁ aF [] m₀) := fun _ => .exprS
  have h5 : ∀ log, C.Step S E log (.expr (.src (TotalVolTests.rv asg iT)) .discard K₁ aF [] m₀) none
      (.expr (.op asg iT [.src gv, .src r3]) .discard K₁ aF [] m₀) := fun _ =>
    .exprStep (srcNC _) (plugRed rfl .here) (.unfold (es := [gv, r3]) rfl)
  have h6 : ∀ log, C.Step S E log (.expr (.op asg iT [.src gv, .src r3]) .discard K₁ aF [] m₀) none
      (.expr (.op asg iT [.loc (.blk 0 0 .whole) [], .src r3]) .discard K₁ aF [] m₀) := fun _ =>
    .exprStep (noConflict_flat _ _ _ (by simp)) (plugRed rfl (.kid (i := 0) rfl .here)) (.globalVar resolve_v)
  have h7 : ∀ log, C.Step S E log (.expr (.op asg iT [.loc (.blk 0 0 .whole) [], .src r3]) .discard K₁ aF [] m₀) none
      (.expr (.op asg iT [.loc (.blk 0 0 .whole) [], .val (.int 3) []]) .discard K₁ aF [] m₀) := fun _ =>
    .exprStep (noConflict_flat _ _ _ (by simp)) (plugRed rfl (.kid (i := 1) rfl .here)) .intConst
  have h8 : ∀ log, C.Step S E log (.expr (.op asg iT [.loc (.blk 0 0 .whole) [], .val (.int 3) []]) .discard K₁ aF [] m₀)
      (some (.vol true (a₀ + 0) (.mk (8 * 4) (BitVec.ofInt (8 * 4) 3))))
      (.expr (.val (.int 3) ([] ++ [] ++ [tch])) .discard K₁ aF [] m₁) := fun _ =>
    .vol (noConflict_flat _ _ _ (by simp)) .here (.store rfl rfl hNC hst hnc hrev hva)
  have h9 : ∀ log, C.Step S E log (.expr (.val (.int 3) ([] ++ [] ++ [tch])) .discard K₁ aF [] m₁) none
      (.stmt .null K₁ aF [] m₁) := fun _ => .discardV
  have h10 : ∀ log, C.Step S E log (.stmt .null K₁ aF [] m₁) none (.stmt st₂ kR aF [] m₁) := fun _ => .nullSeq
  have h11 : ∀ log, C.Step S E log (.stmt st₂ kR aF [] m₁) none
      (.expr (.src (TotalVolTests.rd gv)) .ret kR aF [] m₁) := fun _ => .retSome
  have h12 : ∀ log, C.Step S E log (.expr (.src (TotalVolTests.rd gv)) .ret kR aF [] m₁) none
      (.expr (.op (.conv .lvalue gv false false []) iT [.src gv]) .ret kR aF [] m₁) := fun _ =>
    .exprStep (srcNC _) (plugRed rfl .here) (.unfold (es := [gv]) rfl)
  have h13 : ∀ log, C.Step S E log (.expr (.op (.conv .lvalue gv false false []) iT [.src gv]) .ret kR aF [] m₁) none
      (.expr readR .ret kR aF [] m₁) := fun _ =>
    .exprStep (noConflict_flat _ _ _ (by simp)) (plugRed rfl (.kid (i := 0) rfl .here)) (.globalVar resolve_v)
  have hal₁ : C.Mem.Aligned m₁ (.blk 0 0 .whole) 4 := by
    intro pl hpl
    have := (hpl.1.1 0 _ hb₀').1
    simp only [C.Mem.setBytes] at this
    rw [hali₀] at this
    simpa [C.Mem.locOf, C.Ptr.loc] using this
  have hgb : C.Mem.getBytes (C.Mem.setBytes blk₀ 0 bs) 0 (C.Chunk.int 4 true).size = (C.bytesOfInt 4 3).map .int := rfl
  have hld : m₁.LoadV (.int 4 true) 4 (.blk 0 0 .whole) 0 0 m₁ (.int (C.intOfBytes true (C.bytesOfInt 4 3))) :=
    .other (fun _ h => by simp at h)
      (.mk (.blk hb₀' hal₀ (by simp [C.Block.isObject, C.Mem.setBytes, hkd₀]) (by simp [C.Chunk.size, C.Mem.setBytes, hsz₀]) hal₁)
        hb₀' (hgb ▸ .int (exposeFrags_ints _ _) (intBytes_ints _ _)))
      (fun _ h => by simp [C.Val.Indet] at h)
  have hrev₁ : m₁.Reveal 0 m₁ a₀ := .known hb₀' hal₀ ha₀
  have hload : ∀ log, ∃ fp, C.Step S E log (.expr readR .ret kR aF [] m₁)
      (some (.vol false a₀ (.mk 32 (BitVec.ofInt 32 3)))) (.expr (.val (.int 3) fp) .ret kR aF [] m₁) := by
    intro log
    rw [← dec3]
    exact ⟨_, .vol (noConflict_flat _ _ _ (by simp)) .here
      (.load rfl rfl hld (by rintro ⟨x, hx, -⟩; cases hx) hrev₁ (C.VolAbi.int (T := S.target) (k := .int) (n := 4) (by decide +kernel)))⟩
  exact ⟨fa, a₀, _, _, ⟨blk₀, hb₀, ha₀⟩, st hcall (st (h2 _) (st (h3 _) (st (h4 _) (st (h5 _) (st (h6 _) (st (h7 _) (st (h8 _)
    (st (h9 _) (st (h10 _) (st (h11 _) (st (h12 _) (st (h13 _) (.refl _))))))))))))), hload _⟩

/-- **From any startup memory, the environment's call of `f` reaches the
read of `v`**, through the volatile store of 3 at `v`'s address. -/
theorem reach {m₀ : C.Mem} (hm : C.InitMem S m₀) :
    ∃ fa a₀ log m, (∃ blk, m₀.blocks 0 = some blk ∧ blk.addr = some a₀) ∧
      Star (C.openLTS S C.EnvSpec.any) (.wait [] m₀, []) (trR fa a₀) (.expr readR .ret kR aF [] m, log) := by
  obtain ⟨fa, a₀, log, m, ha, h, -⟩ := reach_step hm
  exact ⟨fa, a₀, log, m, ha, h⟩

/-- **The read itself**: from any startup memory the run goes on through
the volatile load of `v` (`VolStep.load`), which reads 3 at `v`'s
address, the 32-bit read event after the store's. -/
theorem reach_load {m₀ : C.Mem} (hm : C.InitMem S m₀) :
    ∃ fa a₀ log m fp, (∃ blk, m₀.blocks 0 = some blk ∧ blk.addr = some a₀) ∧
      Star (C.openLTS S C.EnvSpec.any) (.wait [] m₀, [])
        (trR fa a₀ ++ [.vol false a₀ (.mk 32 (BitVec.ofInt 32 3))]) (.expr (.val (.int 3) fp) .ret kR aF [] m, log) := by
  obtain ⟨fa, a₀, log, m, ha, h, fp, hs⟩ := reach_step hm
  exact ⟨fa, a₀, _, m, fp, ha, h.trans (st hs (.refl _))⟩

open VerifiedCC.Compile.Lower in
/-- The lowering's invariant at the initial state, as `refinesAt` builds it. -/
theorem invAt_init {m₀ : C.Mem} (hm₀ : C.InitMem S m₀) : InvAt true true [rUnit] (.wait [] m₀) := by
  have hS := rUnit_setting
  have hl := lowersAt_iff_mapM.2 rUnit_lowers
  have hk : RetainedOK (srcL [rUnit]) := RetainedOK.of_nil rfl
  have hm := Progress.InitMemUpTo.of_initMem hm₀
  have hpos : CStep.ObjPos m₀ :=
    (objPos_init (m₀ := { m₀ with constraints := [] }) hl (SF.lowerAt_units hl) hm.1 : CStep.ObjPos _)
  have hA : ∀ (u : Nat) P, (srcL [rUnit]).units[u]? = some P → Admit P :=
    fun _ _ hP => admit_of_intake (VolFree.inSlice_of_lowers hl hP)
  exact ⟨Progress.sInv_init hm, fun m h => (by cases h; exact hpos), (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun _ h => nomatch h), fun m h => by cases h; exact (funBlocks_init hm.1 : FunBlocks _ { m₀ with constraints := [] }),
    (fun m h => by cases h; exact (volDeclOK_init hS.wf hk hA hm.1 : VolDeclOK { m₀ with constraints := [] })),
    (fun m h => by cases h; exact (globalTys_init hm.1 : GlobalTys _ { m₀ with constraints := [] })),
    (fun m h => by cases h; exact (volSyms_init hS.wf hk hA hm.1 : VolSyms _ { m₀ with constraints := [] })),
    by simp [StateLocals, LocalNoVolAt, stkLocals], by simp [StateDesig], by simp [StatePT], hS.wf,
    fun m h => by cases h; exact (CStep.expAddr_init hm.1 : CStep.ExpAddr { m₀ with constraints := [] }),
    (fun m h => by cases h; exact fun _ h => nomatch h), trivial, fun _ h => nomatch h⟩

/-- **The read is reached, and its block is `v`'s object**: from any
startup memory, the environment's call of `f` runs through the volatile
store of 3 to the read of `v` (`reach`), and there the lowering's
invariant (`InvAt.star` from `invAt_init`) gives `rRead_block`'s
conclusion: the read's block is block 0, the symbol `v`, of the type the
startup memory gives `v`. -/
theorem read_reached {m₀ : C.Mem} (hm : C.InitMem S m₀) :
    ∃ fa a₀ log m, (∃ blk, m₀.blocks 0 = some blk ∧ blk.addr = some a₀) ∧
      Star (C.openLTS S C.EnvSpec.any) (.wait [] m₀, []) (trR fa a₀) (.expr readR .ret kR aF [] m, log) ∧
      S.syms[0]? = some sv ∧ ∃ blk, m.blocks 0 = some blk ∧ ∃ blk₀, C.InitBlock S sv blk₀ ∧ blk.ty = blk₀.ty := by
  obtain ⟨fa, a₀, log, m, ha, h⟩ := reach hm
  have hS := rUnit_setting
  have hinv := InvAt.star hS.units hS.objs hS.noVolObjs h (invAt_init hm)
  obtain ⟨-, hs, hb⟩ := rRead_block hinv rfl rfl
  exact ⟨fa, a₀, log, m, ha, h, hs, hb⟩

/-- **The non-vacuity instance, unconditional**: a startup memory of
the unit exists (`openInit_exists`, from `startMem_spec`), an initial
state of the open semantics, and from it the run reaches the read of `v`
in `v`'s block, where the refinement
`rUnit_refines` holds. -/
theorem read_reached_closed :
    ∃ m₀, C.InitMem S m₀ ∧ C.openInit S (.wait [] m₀, []) ∧
      (∀ E, Refines (Lc.lts rLcs E) (.wait [] m₀, []) (C.openLTS S E) (.wait [] m₀, [])) ∧
      ∃ fa a₀ log m, (∃ blk, m₀.blocks 0 = some blk ∧ blk.addr = some a₀) ∧
        Star (C.openLTS S C.EnvSpec.any) (.wait [] m₀, []) (trR fa a₀) (.expr readR .ret kR aF [] m, log) ∧
        S.syms[0]? = some sv ∧ ∃ blk, m.blocks 0 = some blk ∧ ∃ blk₀, C.InitBlock S sv blk₀ ∧ blk.ty = blk₀.ty := by
  obtain ⟨m₀, hm, hi⟩ := openInit_exists
  exact ⟨m₀, hm, hi, fun E => rUnit_refines E m₀ hm, read_reached hm⟩

end VerifiedCC.VolReachTests
