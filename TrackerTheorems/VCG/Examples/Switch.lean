/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.VCG.ReachSwitch
import TrackerTheorems.VCG.Frame

/-!
# `switch`, by the rules of `ReachSwitch.lean`

## nauty.c:977, `processnode`'s `switch (code)`

* `sw977`: the statement in the frontend's tree of nauty
  (`TrackerTheorems.NautyCanonIO.nauty`, function 524, `processnode`; its
  body's statement 9). `sw977_eq`: it is `switch (code) body977`, the
  controlling expression the read of the local `int` `code`
  (`ctl977_eq`, only the source positions free), `body977` a block with
  no objects of 33 statements.
* `sel977_0` .. `sel977_4`: the jump on each value `0` .. `4` is to its
  `case` label at the top level of the block (frames `[.block [], .seq rest]`,
  no objects, so `enterK` gives the continuation); for `0` the target is
  `return level;`, for `4` it is `++stats->numbadleaves;` followed only by
  `break;`. `sel977_5`, `sel977_neg1`: no match and no `default`.
* `processnode_switch`: for `code`'s slot holding `z` with `0 ≤ z ≤ 4`
  in a frame, the `switch` reaches its case's statement in the same
  memory, with the remaining statements of the `switch` body after the
  `case` and the end of the `switch` as continuation.
* `processnode_switch0`: `case 0` runs through to `return level`'s value.
* `processnode_switch4`: `case 4`, given a `Reach` derivation of the
  statement `++stats->numbadleaves;` (a member store through a static
  pointer, the rule another PR's) to the end of that statement (`hinc`),
  whose end states `hR` identifies (`.stmt .null` before the `break`, in
  some memory `M'`, with `I`), runs `break` and leaves the `switch`: the
  state after it is `.stmt .null k`, in `M'`.
* `processnode_switch5`: `code` holding `5` skips the body
  (`reach_switchSkip`), exercised on the real tree although processnode
  never gets there (below).

Where `0 ≤ z ≤ 4` comes from: in `processnode` (nauty.c:923), `code` is a
local `int` set to `0` at nauty.c:929 and afterwards assigned only the
constants `4` (931, 968, 971), `1` (940), `2` (963) and `3` (966) before
the `switch`; `processnode_switch`'s premise is that fact, to be
discharged by the caller's proof of those statements.

## A toy `switch`

`switch (c) { case 1: ; case 2: ; break; default: ; }` (`toyBody`) and the
same without `default` (`toySkipBody`), in the frontend's node shapes, the
controlling expression's value a premise: `1` falls through `case 2` to
the `break` (`toy_fall`), `7` goes to `default` and runs to the end of the
body (`toy_default`), `7` without `default` skips it (`toy_skip`). Each
reaches `.stmt .null k`, after the `switch`, in the same memory.
-/

namespace VerifiedCC.Logic.VCG.Examples.SwitchEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none

/-- The value of the local `int` `x`, as the frontend writes it. -/
abbrev rdI (x : String) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) tI .lvalue l) false false []) tI .rvalue l

/-- Statement 9 of `processnode`'s body in the frontend's tree of nauty. -/
def sw977 : Option Stmt :=
  match TrackerTheorems.NautyCanonIO.nauty.functions[524]? with
  | some d => if d.symbol = "processnode" then
      match d.body with
      | some b => match b.body with
        | .block _ ss => ss[9]?
        | _ => none
      | none => none
    else none
  | none => none

/-- Its controlling expression. -/
def ctl977 : Ast.Expr :=
  match sw977 with
  | some (Stmt.switch c _) => c
  | _ => .mk (.intConst 0) tI .rvalue default

/-- Its body. -/
def body977 : Stmt :=
  match sw977 with
  | some (Stmt.switch _ b) => b
  | _ => .null

set_option maxRecDepth 200000

/-- **nauty.c:977 is `switch (code) body977`.** -/
theorem sw977_eq : sw977 = some (.switch ctl977 body977) := rfl

/-- **The controlling expression is the read of the local `int` `code`.** -/
theorem ctl977_eq : ∃ l : SrcPos, ctl977 = rdI "code" l := ⟨_, rfl⟩

/-- **The body is a block with no objects, of 33 statements.** -/
theorem body977_eq : ∃ ss : Array Stmt, body977 = .block #[] ss ∧ ss.size = 33 := ⟨_, rfl, rfl⟩

/-- `return level;`, `case 0`'s statement. -/
def ret977 : Stmt :=
  match body977 with
  | .block _ ss => match ss[0]? with
    | some (Stmt.case _ _ t) => t
    | _ => .null
  | _ => .null

/-- `++stats->numbadleaves`, `case 4`'s statement's expression. -/
def inc977 : Ast.Expr :=
  match body977 with
  | .block _ ss => match ss[31]? with
    | some (Stmt.case _ _ (Stmt.expr e)) => e
    | _ => .mk (.intConst 0) tI .rvalue default
  | _ => .mk (.intConst 0) tI .rvalue default

/-- `case 0`'s statement is `return level;`. -/
theorem ret977_eq : ∃ l : SrcPos, ret977 = .ret (some (rdI "level" l)) := ⟨_, rfl⟩

/-- `case 4`'s statement is `++stats->numbadleaves` (a prefix increment
of a member of `*stats`, `stats` a global). -/
theorem inc977_eq : ∃ (kd : ArithKind) (ct ty ty' ty'' t₀ ty₀ : QualType) (cat cat' cat'' : ValueCat)
    (loc l' l'' l₀ l₁ : SrcPos) (fe : Bool),
    inc977 = .mk (.incDec true true (.mk (.member (.mk (.deref (.mk (.conv .lvalue
      (.mk (.var (.global "stats" none)) t₀ .lvalue l₀) false false []) ty₀ .rvalue l₁) false) ty'' cat'' l'')
      39 6) ty' cat' l') kd ct fe) ty cat loc :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

/-! ### The jump on each value -/

theorem sel977_0 : ∃ rest, selectCase 0 body977 = some ([.block [], .seq rest], .case 0 0 ret977) := ⟨_, rfl⟩
theorem sel977_1 : ∃ rest t, selectCase 1 body977 = some ([.block [], .seq rest], .case 1 1 t) := ⟨_, _, rfl⟩
theorem sel977_2 : ∃ rest t, selectCase 2 body977 = some ([.block [], .seq rest], .case 2 2 t) := ⟨_, _, rfl⟩
theorem sel977_3 : ∃ rest t, selectCase 3 body977 = some ([.block [], .seq rest], .case 3 3 t) := ⟨_, _, rfl⟩
theorem sel977_4 : selectCase 4 body977 = some ([.block [], .seq [.break]], .case 4 4 (.expr inc977)) := rfl
theorem sel977_5 : selectCase 5 body977 = none := rfl
theorem sel977_neg1 : selectCase (-1) body977 = none := rfl

/-- The jump on `0` .. `4`. -/
theorem sel977 {z : Int} (h0 : 0 ≤ z) (h4 : z ≤ 4) :
    ∃ rest t, selectCase z body977 = some ([.block [], .seq rest], .case z z t) := by
  have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, sel977_0.choose_spec⟩
  · exact sel977_1
  · exact sel977_2
  · exact sel977_3
  · exact ⟨_, _, sel977_4⟩

/-- The continuation of a jump to a `case` at the top level of a block
with an empty list of automatic objects to allocate. -/
theorem enterK_top {rest : List Stmt} {k : Cont} :
    enterK [.block [], .seq rest] (.endSwitch k) = some (.seq rest (.endBlock [] (.endSwitch k))) := rfl

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- `code`'s value, from its slot. -/
theorem pv_code (hF : FrB heap L m₀ A S M) {s : Slot} (hl : look S "code" = some s) (hlay : s.lay = .int 4 true 4)
    {z : Int} (hv : s.v = .int z) (hlo : LayOK L A tI (.int 4 true 4)) :
    pureVal ⟨L, A⟩ M ctl977 = some z := by
  obtain ⟨l, hc⟩ := ctl977_eq
  rw [hc]; exact hF.pureVal hl hlay hv hlo

/-- **`switch (code)` at nauty.c:977**, `code` holding `z` with `0 ≤ z ≤ 4`
(module documentation: the only values processnode gives it): the jump
to `case z`'s statement `t`, the rest of the body after it and the end of
the `switch` as continuation, in the same memory and frame. -/
theorem processnode_switch (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {s : Slot}
    (hl : look S "code" = some s) (hlay : s.lay = .int 4 true 4) {z : Int} (hv : s.v = .int z)
    (hlo : LayOK L A tI (.int 4 true 4)) (h0 : 0 ≤ z) (h4 : z ≤ 4)
    (hI : I (.stmt (.switch ctl977 body977) k A stk M, log))
    (h : ∀ rest t, selectCase z body977 = some ([.block [], .seq rest], .case z z t) →
      I (.stmt t (.seq rest (.endBlock [] (.endSwitch k))) A stk M, log) →
      Reach (openLTS L E) I W Q (.stmt t (.seq rest (.endBlock [] (.endSwitch k))) A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (.switch ctl977 body977) k A stk M, log) := by
  obtain ⟨rest, t, hsel⟩ := sel977 h0 h4
  exact reach_switchK hIK (pv_code hF hl hlay hv hlo) hsel enterK_top hI fun hI₀ =>
    reach_case hIK hI₀ (h rest t hsel)

/-- **`case 0`: `return level;`**, `level`'s slot holding `y`: the
`switch` runs to the return of `y`. -/
theorem processnode_switch0 (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {s : Slot}
    (hl : look S "code" = some s) (hlay : s.lay = .int 4 true 4) (hv : s.v = .int 0)
    (hlo : LayOK L A tI (.int 4 true 4)) {sl : Slot} (hll : look S "level" = some sl)
    (hlayl : sl.lay = .int 4 true 4) {y : Int} (hvl : sl.v = .int y)
    (hI : I (.stmt (.switch ctl977 body977) k A stk M, log))
    (h : ∀ k', I (.ret (.int y) k' A stk M, log) → Reach (openLTS L E) I W Q (.ret (.int y) k' A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (.switch ctl977 body977) k A stk M, log) := by
  obtain ⟨rest, hsel⟩ := sel977_0
  obtain ⟨l, hr⟩ := ret977_eq
  refine reach_switchK hIK (pv_code hF hl hlay hv hlo) hsel enterK_top hI fun hI₀ =>
    reach_case hIK hI₀ fun hI₁ => ?_
  rw [hr] at hI₁ ⊢
  exact reach_ret hIK (hF.pureVal hll hlayl hvl hlo) hI₁ (h _)

/-- **`case 4`: `++stats->numbadleaves; break;`**: given the increment's
statement, which runs (as the derivation `hinc`) to the end of the
statement in some memory `M'` with `I` (the states `R`), the `break`
leaves the `switch`: the run continues after it, at `.stmt .null k`, in
`M'`. -/
theorem processnode_switch4 (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {s : Slot}
    (hl : look S "code" = some s) (hlay : s.lay = .int 4 true 4) (hv : s.v = .int 4)
    (hlo : LayOK L A tI (.int 4 true 4)) (hI : I (.stmt (.switch ctl977 body977) k A stk M, log))
    {R : State × List Event → Prop}
    (hinc : I (.stmt (.expr inc977) (.seq [.break] (.endBlock [] (.endSwitch k))) A stk M, log) →
      Reach (openLTS L E) I W R (.stmt (.expr inc977) (.seq [.break] (.endBlock [] (.endSwitch k))) A stk M, log))
    (hR : ∀ q, R q → ∃ M' log', q = (.stmt .null (.seq [.break] (.endBlock [] (.endSwitch k))) A stk M', log') ∧
      I q ∧ (I (.stmt .null k A stk M', log') → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log'))) :
    Reach (openLTS L E) I W Q (.stmt (.switch ctl977 body977) k A stk M, log) := by
  refine reach_switchK hIK (pv_code hF hl hlay hv hlo) sel977_4 enterK_top hI fun hI₀ =>
    reach_case hIK hI₀ fun hI₁ => (hinc hI₁).bind fun q hq => ?_
  obtain ⟨M', log', rfl, hIq, hk⟩ := hR q hq
  exact reach_nullSeq hIK hIq fun hI₂ => reach_break hIK (bs := []) (by simp) hI₂ hk

/-- **`code` holding `5`**: no `case` matches and there is no `default`,
so the body is skipped. -/
theorem processnode_switch5 (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {s : Slot}
    (hl : look S "code" = some s) (hlay : s.lay = .int 4 true 4) (hv : s.v = .int 5)
    (hlo : LayOK L A tI (.int 4 true 4)) (hI : I (.stmt (.switch ctl977 body977) k A stk M, log))
    (h : I (.stmt .null k A stk M, log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (.switch ctl977 body977) k A stk M, log) :=
  reach_switchSkip hIK (pv_code hF hl hlay hv hlo) sel977_5 hI h

end

/-! ### A toy `switch` -/

/-- `case 1: ; case 2: ; break; default: ;` -/
def toyBody : Stmt := .block #[] #[.case 1 1 .null, .case 2 2 .null, .break, .default .null]

/-- `case 1: ; case 2: ; break;` -/
def toySkipBody : Stmt := .block #[] #[.case 1 1 .null, .case 2 2 .null, .break]

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {c : Ast.Expr} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}

/-- **Fall-through**: `1` enters `case 1`, falls through `case 2` to the
`break`, which leaves the `switch`. -/
theorem toy_fall (hIK : IKeep I K) (hv : pureVal ⟨L, a⟩ m c = some 1)
    (hI : I (.stmt (.switch c toyBody) k a stk m, log))
    (h : I (.stmt .null k a stk m, log) → Reach (openLTS L E) I W Q (.stmt .null k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.switch c toyBody) k a stk m, log) :=
  reach_switchK hIK hv rfl rfl hI fun hI₀ =>
    reach_case hIK hI₀ fun hI₁ => reach_nullSeq hIK hI₁ fun hI₂ =>
      reach_case hIK hI₂ fun hI₃ => reach_nullSeq hIK hI₃ fun hI₄ =>
        reach_break hIK (bs := []) (by simp) hI₄ h

/-- **`default`**: `7` matches no `case` and enters `default`, the last
statement, then the end of the block and of the `switch`. -/
theorem toy_default (hIK : IKeep I K) (hv : pureVal ⟨L, a⟩ m c = some 7)
    (hI : I (.stmt (.switch c toyBody) k a stk m, log))
    (h : I (.stmt .null k a stk m, log) → Reach (openLTS L E) I W Q (.stmt .null k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.switch c toyBody) k a stk m, log) :=
  reach_switchK hIK hv rfl rfl hI fun hI₀ =>
    reach_default hIK hI₀ fun hI₁ => reach_nullSeqEnd hIK hI₁ fun hI₂ =>
      reach_nullEnd hIK hI₂ fun hI₃ => reach_nullSwitch hIK hI₃ h

/-- **No match, no `default`**: the body is skipped. -/
theorem toy_skip (hIK : IKeep I K) (hv : pureVal ⟨L, a⟩ m c = some 7)
    (hI : I (.stmt (.switch c toySkipBody) k a stk m, log))
    (h : I (.stmt .null k a stk m, log) → Reach (openLTS L E) I W Q (.stmt .null k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.switch c toySkipBody) k a stk m, log) :=
  reach_switchSkip hIK hv rfl hI h

end

end VerifiedCC.Logic.VCG.Examples.SwitchEx
