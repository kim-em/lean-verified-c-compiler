/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.Pass
import VerifiedCC.Compile.Pipeline
import VerifiedCC.IR.Lc.LowerTests

/-!
# Tests of the pass framework

docs/design/OPT.md, section 2.3, *Reporting*, and F6. Test passes, none
of them in the schedule (`Opt.schedule`: slot promotion, constant
folding, then compare-and-branch; their own tests are
`Compile/Opt/PromoteRwTests.lean`, `Proof/Opt/FoldTests.lean` and
`Proof/Opt/CmpBranchTests.lean`).

* `refusing` refuses its candidate on every function (a fallback) and
  `idle` finds nothing to do: each returns its input, and `Pass.apply`
  counts one outcome per function, of the right kind.
* `runPasses` runs passes in order and reports each one's counts, in
  that order; `passesAt` keeps the passes of a level, in order.
* Both test passes meet the contract (`refusing_correct`,
  `idle_correct`): a pass that keeps its input does, so the contract is
  satisfiable as stated; so does `seesSsa`, which keeps its input and
  sets `needsSsa` (M2), and the schedule's guarantee holds of it, on
  units in SSA of their non-floating temporaries (`Cfg.SsaInt`). For a
  pass that needs SSA, a unit it changed in `Pass.Some` is in
  `Cfg.SsaInt` (`ssaInt_of_some`), and an unchanged one is admitted
  without it; `Some.apply` takes the premise of its input unit, which
  `seesSsa` (an identity pass) is given.
* At `O0` the middle end is `middle`, and a unit carries no counts; at
  every other level it carries three rows, slot promotion's, constant
  folding's and compare-and-branch's, each counting each function once.
* The schedule reaches a fixpoint in one run: on its own output, at
  every level, no pass changes anything (promotion leaves no replaceable
  load, folding creates no promotion or compare-and-branch candidate, and
  compare-and-branch leaves nothing to promote or fold), on lowered C
  with locals, comparisons, branches and foldable operators. Folding
  after promotion folds the conversion promotion adds to a write of a
  constant (`int x = 7; return x;`: folding alone changes nothing in
  it, and after promotion it changes the conversion).
-/

namespace VerifiedCC.Proof.Opt.PassTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile VerifiedCC.Compile.Opt

/-- Refuses every candidate: a fallback on every function. -/
def refusing : Pass where
  name := "refusing"
  prep g := { unit := g }
  run _ _ := .fallback
  needsSsa := false
  levels := [.O1, .O2, .O3, .Os, .Og]

/-- Finds nothing to do. -/
def idle : Pass where
  name := "idle"
  prep g := { unit := g }
  run _ _ := .noChange
  needsSsa := false
  levels := [.O2]

/-- Finds nothing to do, and needs SSA of the non-floating temporaries. -/
def seesSsa : Pass where
  name := "seesSsa"
  prep g := { unit := g }
  run _ _ := .noChange
  needsSsa := true
  levels := [.O1]

/-- A unit of three functions, through the middle end. -/
def unit3 : Cfg.Unit :=
  match VerifiedCC.IR.Lc.LowerTests.parse "int f(int x) { return x + 1; }\nint g(int y) { if (y) return 2; return 3; }\nvoid h(void) { }\n" with
  | .ok p => match lower p with
    | .ok lc => middle lc
    | .error _ => { target := "", globals := [], decls := [], funcs := [] }
  | .error _ => { target := "", globals := [], decls := [], funcs := [] }

#guard unit3.funcs.length == 3

-- One outcome per function, of the pass's kind.
#guard (refusing.apply unit3).2 == ("refusing", 0, 0, 3)
#guard (idle.apply unit3).2 == ("idle", 0, 3, 0)

/-- One of each outcome, by function: changes `f` (its entry to 1),
leaves `g`, refuses `h`. -/
def mixed : Pass where
  name := "mixed"
  prep g := { unit := g }
  run _ f :=
    if f.name.name == "f" then
      if h : f.entry = 1 then .noChange else .changed { f with entry := 1 } (fun e => h (by rw [← e]))
    else if f.name.name == "g" then .noChange else .fallback
  needsSsa := false
  levels := [.O1]

-- Each function counted by its own outcome, and only `f`'s body changed.
#guard (mixed.apply unit3).2 == ("mixed", 1, 1, 1)
#guard (mixed.unit unit3).funcs.map (·.entry) == unit3.funcs.map fun f => if f.name.name == "f" then 1 else f.entry

-- In order, each pass's counts.
#guard (runPasses [refusing, idle] unit3).2 == [("refusing", 0, 0, 3), ("idle", 0, 3, 0)]
#guard (runPasses [idle, refusing] unit3).2 == [("idle", 0, 3, 0), ("refusing", 0, 0, 3)]

-- A level runs its own passes, in the schedule's order.
#guard (passesAt [refusing, idle] .O0).map (·.name) == []
#guard (passesAt [refusing, idle] .O1).map (·.name) == ["refusing"]
#guard (passesAt [refusing, idle] .O2).map (·.name) == ["refusing", "idle"]

-- No counts at `O0`; at every other level, slot promotion's row, then
-- constant folding's, then compare-and-branch's, each counting each of
-- the three functions once.
#guard (Opt.run { debugLines := false, debugPrefixMap := [], unitTag := "u", profile := C.Profile.base, codeModel := .nonPic, optLevel := .O0 } unit3).2.isEmpty
#guard [OptLevel.O1, .O2, .O3, .Os, .Og].all fun l =>
  match (Opt.run { debugLines := false, debugPrefixMap := [], unitTag := "u", profile := C.Profile.base, codeModel := .nonPic, optLevel := l } unit3).2 with
  | [("promote", c₀, n₀, 0), ("fold", c, n, 0), ("cmpbr", c', n', 0)] => c₀ + n₀ == 3 && c + n == 3 && c' + n' == 3
  | _ => false


/-- A C source through the lowering and `middle`. -/
def midOf (src : String) : Cfg.Unit :=
  match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok p => match lower p with
    | .ok lc => middle lc
    | .error _ => { target := "", globals := [], decls := [], funcs := [] }
  | .error _ => { target := "", globals := [], decls := [], funcs := [] }

/-- The schedule at level `l`, run on unit `g`, then again on its output:
whether the second run changed nothing (`stable`), and also the first
something (`fixpoint`). -/
def stable (l : OptLevel) (g : Cfg.Unit) : Bool :=
  let ps := passesAt schedule l
  let r₁ := runPasses ps g
  let r₂ := runPasses ps r₁.1
  r₂.2.all (·.2.1 == 0) && reprStr r₂.1.funcs == reprStr r₁.1.funcs



/-- The blocks of a unit that branch on a comparison. -/
def cmpBrs (g : Cfg.Unit) : Nat :=
  (g.funcs.flatMap (·.blocks)).countP fun lb => match lb.2.term with
    | .branch (.cmp ..) .. => true
    | _ => false

/-- The first run's rows are `want` and leave `k` branches on a
comparison, and a second run changes nothing. -/
def fixpoint (l : OptLevel) (g : Cfg.Unit) (want : List (String × Nat × Nat × Nat)) (k : Nat) : Bool :=
  let r₁ := runPasses (passesAt schedule l) g
  r₁.2 == want && cmpBrs r₁.1 == k && stable l g

-- Slot promotion, constant folding and compare-and-branch reach a
-- fixpoint in one run: comparisons branched on, of folded operands too,
-- in conditions and loops (the loop's local `s` promoted, its loads
-- replaced, so the second run's promotion finds none), and a comparison
-- that folds to a constant (which folding turns into an assignment of 1,
-- so it is no candidate: one branch on a comparison, the `a < b`); and a
-- unit with nothing to do stays as it is, every pass reporting each of
-- its functions unchanged.
#guard [OptLevel.O1, .O2, .O3, .Os, .Og].all fun l =>
  fixpoint l (midOf "int f(int a, int b) { if (a < b) return 1; return 2; }")
    [("promote", 0, 1, 0), ("fold", 0, 1, 0), ("cmpbr", 1, 0, 0)] 1 &&
  fixpoint l (midOf "int f(int a, int b) { if (a + 2 * 3 < b) return 1; return 2; }")
    [("promote", 0, 1, 0), ("fold", 1, 0, 0), ("cmpbr", 1, 0, 0)] 1 &&
  fixpoint l (midOf "int f(int a) { int s = 0; while (s < a) s = s + 1 * 2; return s; }")
    [("promote", 1, 0, 0), ("fold", 1, 0, 0), ("cmpbr", 1, 0, 0)] 1 &&
  fixpoint l (midOf "int f(int a, int b) { if (a < b && b < 3) return 1; if (2 < 3) return a; return 2; }")
    [("promote", 0, 1, 0), ("fold", 1, 0, 0), ("cmpbr", 1, 0, 0)] 1 &&
  fixpoint l (midOf "int f(void) { int x = 7; return x; }")
    [("promote", 1, 0, 0), ("fold", 1, 0, 0), ("cmpbr", 0, 1, 0)] 0 &&
  (fold.apply (midOf "int f(void) { int x = 7; return x; }")).2 == ("fold", 0, 1, 0) &&
  fixpoint l (midOf "int f(void) { return 7; }")
    [("promote", 0, 1, 0), ("fold", 0, 1, 0), ("cmpbr", 0, 1, 0)] 0 &&
  stable l unit3 &&
  (let r₁ := runPasses (passesAt schedule l) unit3
   r₁.2 == [("promote", 0, unit3.funcs.length, 0), ("fold", 0, unit3.funcs.length, 0),
     ("cmpbr", 0, unit3.funcs.length, 0)] &&
     reprStr r₁.1.funcs == reprStr unit3.funcs)

/-- Moves every function's entry label to 1: a change wherever it is
not 1 already. -/
def toOne : Pass where
  name := "toOne"
  prep g := { unit := g }
  run _ f := if h : f.entry = 1 then .noChange else .changed { f with entry := 1 } (fun e => h (by rw [← e]))
  needsSsa := false
  levels := [.O1]

/-- Refuses a function whose entry label is 1, and finds nothing to do
in the others: so its counts tell whether it saw `toOne`'s output. -/
def seesOne : Pass where
  name := "seesOne"
  prep g := { unit := g }
  run _ f := if f.entry = 1 then .fallback else .noChange
  needsSsa := false
  levels := [.O1]

-- No function of `unit3` has entry label 1, so `toOne` changes all three,
-- and `seesOne`, run after it, sees the changed bodies.
#guard unit3.funcs.all (·.entry != 1)
#guard (toOne.apply unit3).2 == ("toOne", 3, 0, 0)
#guard (seesOne.apply unit3).2 == ("seesOne", 0, 3, 0)
#guard (runPasses [toOne, seesOne] unit3).2 == [("toOne", 3, 0, 0), ("seesOne", 0, 0, 3)]
#guard (runPasses [toOne, seesOne] unit3).1.funcs.all (·.entry == 1)
-- A second `toOne` finds nothing left to change.
#guard (runPasses [toOne, toOne] unit3).2 == [("toOne", 3, 0, 0), ("toOne", 0, 3, 0)]

/-! ### The references (`Refs`, `Foreign`) -/


/-- A unit with an external function and object, a static object, a
local with its address taken, a call, a branch and a returned value.
(The storage-class keyword is spelled in two pieces: the word may not
appear in Lean source.) -/
def unitR : Cfg.Unit :=
  match VerifiedCC.IR.Lc.LowerTests.parse ("int ext(int);\n" ++ "ext" ++ "ern" ++ " int obj;\nstatic int loc = 3;\nint f(int x) { int a = x; int *p = &a; if (x) { int b = ext(*p); return b + obj; } return loc; }\n") with
  | .ok p => match lower p with
    | .ok lc => middle lc
    | .error _ => { target := "", globals := [], decls := [], funcs := [] }
  | .error _ => { target := "", globals := [], decls := [], funcs := [] }

def fR : SymRef := { name := "f" }

#guard unitR.funcs.length == 1
-- The direct call, with its signature.
#guard decide (Refs unitR (.call (some { name := "ext" }) { params := [.cint], ret := some .cint, fnParams := [false] }))
#guard !decide (Refs unitR (.call (some { name := "ext" }) { params := [], ret := some .cint }))
-- The symbols named, the static one with internal linkage.
#guard decide (Refs unitR (.sym { name := "obj" }))
#guard decide (Refs unitR (.sym { name := "loc", internal := true })) && !decide (Refs unitR (.sym { name := "loc" }))
-- Slots, named by their function, in expressions and in `alloc`.
#guard (unitR.funcs.flatMap funcRefs).any fun | .slot fn _ => fn == fR | _ => false
#guard (unitR.funcs.flatMap fun f => f.blocks.flatMap fun lb => lb.2.body.flatMap (instRefs f.name)).any
  fun | .slot fn _ => fn == fR | _ => false
-- What the unit defines, and so its foreign references.
#guard decide (Defines unitR fR) && !decide (Defines unitR { name := "ext" }) && !decide (Defines unitR { name := "obj" })
#guard decide (Foreign unitR ({ name := "obj" }, .addr)) && !decide (Foreign unitR (fR, .addr))
-- A foreign direct call (`foreignCallB_iff`), and none for a symbol the
-- unit does not call.
#guard foreignCallB unitR { name := "ext" } && !foreignCallB unitR { name := "obj" }

/-- A unit that calls its own function, takes the address of a
tentatively defined object, and calls a foreign one (the address of its
own function: `unitG`, below). -/
def unitL : Cfg.Unit :=
  match VerifiedCC.IR.Lc.LowerTests.parse "int ext(int);\nint t;\nint g(int x) { return x; }\nint h(void) { int *p = &t; return g(*p) + ext(1); }\n" with
  | .ok p => match lower p with
    | .ok lc => middle lc
    | .error _ => { target := "", globals := [], decls := [], funcs := [] }
  | .error _ => { target := "", globals := [], decls := [], funcs := [] }

#guard unitL.funcs.length == 2
-- A call of a function the unit defines is not foreign; nor is the address
-- of an object it defines tentatively (C17 6.9.2p2); the foreign call is.
#guard decide (Refs unitL (.call (some { name := "g" }) { params := [.cint], ret := some .cint, fnParams := [false] }))
#guard !foreignCallB unitL { name := "g" } && foreignCallB unitL { name := "ext" }
#guard decide (Refs unitL (.sym { name := "t" })) && decide (Defines unitL { name := "t" }) &&
  !decide (Foreign unitL ({ name := "t" }, .addr))

-- Indirect calls, edges and terminators, on instructions built here (not
-- from a C unit, though the slice has function pointers since fn-ptr F3a).
#guard instrRefs fR (.call none (.indirect (.sym { name := "fp" })) { params := [.ptr], ret := none } [⟨.ptr, .slot 3⟩]) ==
  [.call none { params := [.ptr], ret := none }, .sym { name := "fp" }, .slot fR 3]
#guard instRefs fR (.alloc [1, 2]) == [.slot fR 1, .slot fR 2] && instRefs fR (.free [2]) == [.slot fR 2]
-- Each pointer operand of the body instructions, in order.
def sA : Expr .ptr := .sym { name := "a" }
def sB : Expr .ptr := .slot 9
def tP : Temp .ptr := ⟨0⟩
def tI : Temp .cint := ⟨1⟩
#guard instrRefs fR (.load tP sA 8 .plain) == [.sym { name := "a" }]
#guard instrRefs fR (.store sA sB 8) == [.sym { name := "a" }, .slot fR 9]
#guard instrRefs fR (.init sB sA 8) == [.slot fR 9, .sym { name := "a" }]
#guard instrRefs fR (.ptrAdd tP sA (.temp ⟨2⟩) 4 none) == [.sym { name := "a" }]
#guard instrRefs fR (.ptrCmp tI .eq sA sB) == [.sym { name := "a" }, .slot fR 9]
#guard instrRefs fR (.ptrDiff ⟨3⟩ sB sA 4) == [.slot fR 9, .sym { name := "a" }]
#guard instrRefs fR (.ptrToInt tI sA) == [.sym { name := "a" }]
#guard instrRefs fR (.ptrTruth tI sB) == [.slot fR 9]
#guard instrRefs fR (.copy sA sB 4 []) == [.sym { name := "a" }, .slot fR 9]
#guard instrRefs fR (.set tP sB) == [.slot fR 9]
#guard instrRefs fR (.call (some ⟨.ptr, tP⟩) (.direct { name := "d" }) { params := [.ptr], ret := some .ptr } [⟨.ptr, sB⟩]) ==
  [.call (some { name := "d" }) { params := [.ptr], ret := some .ptr }, .slot fR 9]
#guard termRefs fR (.branch (Expr.const (w := .b32) (s := true) 1) ⟨4, [⟨.ptr, .sym { name := "t" }⟩]⟩ ⟨5, [⟨.ptr, .slot 7⟩]⟩) ==
  [.sym { name := "t" }, .slot fR 7]
#guard termRefs fR (.jump ⟨4, [⟨.ptr, .sym { name := "j" }⟩]⟩) == [.sym { name := "j" }]
#guard termRefs fR (.ret (some ⟨.ptr, .sym { name := "r" }⟩)) == [.sym { name := "r" }]

/-- `unitL` with, in `h`, the addresses of its own function `g` and of
the foreign function `ext` it also calls taken, and a block that only
its terminator makes a reference in (built here: the slice has no
function pointers). -/
def unitG : Cfg.Unit :=
  { unitL with funcs := unitL.funcs.map fun f =>
      if f.name.name == "h" then
        { f with blocks := f.blocks.map (fun (l, b) => (l, { b with body := b.body ++
            [.op (.ptrToInt tI (.sym { name := "g" })), .op (.ptrToInt tI (.sym { name := "ext" }))] })) ++
          [(998, { params := [], body := [], term := .ret (some ⟨.ptr, .sym { name := "onlyTerm" }⟩) })] }
      else f }

-- The address key is there, and is not foreign: the unit defines `g`.
#guard decide (Refs unitG (.sym { name := "g" })) && !decide (Refs unitL (.sym { name := "g" }))
#guard decide (Defines unitG { name := "g" }) && !decide (Foreign unitG ({ name := "g" }, .addr))
-- A foreign function both called and named: both kinds.
#guard foreignCallB unitG { name := "ext" } && decide (Foreign unitG ({ name := "ext" }, .addr)) &&
  !decide (Foreign unitL ({ name := "ext" }, .addr))
-- A terminator's reference reaches the unit's (`funcRefs`).
#guard decide (Refs unitG (.sym { name := "onlyTerm" })) && decide (Foreign unitG ({ name := "onlyTerm" }, .addr))

/-- `unitR` with an external `loc` named beside its static one (one
spelling, two linkages, C17 6.2.2p2: possible in two units' IR, built
here). -/
def unitS : Cfg.Unit :=
  { unitR with funcs := unitR.funcs.map fun f =>
      { f with blocks := f.blocks.map fun (l, b) => (l, { b with body := b.body ++ [.op (.ptrToInt tI (.sym { name := "loc" }))] }) } }

-- The external one is foreign; the static one, which the unit defines, is not.
#guard decide (Defines unitS { name := "loc", internal := true }) && !decide (Defines unitS { name := "loc" })
#guard decide (Foreign unitS ({ name := "loc" }, .addr)) && !decide (Foreign unitS ({ name := "loc", internal := true }, .addr))

-- One slot number in two functions (`f`'s `x` and `g`'s `y`, both slot
-- 0 of `unit3`): each key names its own function, and neither the third.
#guard (unit3.funcs.map fun f => f.params.map (·.1)) == [[0], [0], []]
#guard decide (Refs unit3 (.slot { name := "f" } 0)) && decide (Refs unit3 (.slot { name := "g" } 0)) &&
  !decide (Refs unit3 (.slot { name := "h" } 0))
#guard (unit3.funcs.filter (·.name.name == "f")).all fun f => (funcRefs f).all fun | .slot fn _ => fn.name == "f" | _ => true
#guard (unit3.funcs.filter (·.name.name == "g")).all fun f => (funcRefs f).all fun | .slot fn _ => fn.name == "g" | _ => true

/-- A call of a static function: its key keeps the internal linkage. -/
def unitC : Cfg.Unit :=
  match VerifiedCC.IR.Lc.LowerTests.parse "static int sh(int x) { return x; }\nint k(int y) { return sh(y); }\n" with
  | .ok p => match lower p with
    | .ok lc => middle lc
    | .error _ => { target := "", globals := [], decls := [], funcs := [] }
  | .error _ => { target := "", globals := [], decls := [], funcs := [] }

#guard unitC.funcs.length == 2
#guard decide (Refs unitC (.call (some { name := "sh", internal := true }) { params := [.cint], ret := some .cint, fnParams := [false] })) &&
  !decide (Refs unitC (.call (some { name := "sh" }) { params := [.cint], ret := some .cint, fnParams := [false] }))
#guard !foreignCallB unitC { name := "sh", internal := true }
#guard termRefs fR (.ret none) == [] && termRefs fR .trap == []
-- A return's `first` slots are references too (milestone 9), after its value's.
#guard termRefs fR (.ret none [3, 1]) == [.slot fR 3, .slot fR 1]
#guard termRefs fR (.ret (some ⟨.ptr, .sym { name := "r" }⟩) [3]) == [.sym { name := "r" }, .slot fR 3]

/-- A pass whose every result keeps the input leaves the unit as it is. -/
theorem unit_of_keeps {P : Pass} (h : ∀ g f, P.func g f = f) (g : Cfg.Unit) : P.unit g = g := by
  have : g.funcs.map (P.func g) = g.funcs := by
    conv => rhs; rw [← List.map_id g.funcs]
    exact List.map_congr_left fun f _ => h g f
  simp only [Pass.unit, this]

theorem some_of_keeps {P : Pass} (h : ∀ g f, P.func g f = f) {gs gs' : List Cfg.Unit}
    (hs : P.Some gs gs') : gs' = gs := by
  induction hs with
  | nil => rfl
  | keep _ ih => rw [ih]
  | apply _ _ ih => rw [ih, unit_of_keeps h]

/-- **A pass that keeps its input meets the contract.** -/
theorem correct_of_keeps {P : Pass} (h : ∀ g f, P.func g f = f) : P.Correct where
  header g f := by rw [h]
  pre g hg := by rw [unit_of_keeps h]; exact hg
  refs g k hk := by rw [unit_of_keeps h] at hk; exact hk
  imports g k hk := by rw [unit_of_keeps h]; exact hk
  keepsSsa g _ hg := by rw [unit_of_keeps h]; exact hg
  correct gs gs' E m₀ _ _ hsome := by
    rw [some_of_keeps h hsome]
    exact Opt.Refines.refl _ _ _

theorem refusing_correct : refusing.Correct := correct_of_keeps (fun _ _ => rfl)
theorem idle_correct : idle.Correct := correct_of_keeps (fun _ _ => rfl)
theorem seesSsa_correct : seesSsa.Correct := correct_of_keeps (fun _ _ => rfl)

example : seesSsa.needsSsa = true := rfl

/-- `Some.apply` for `seesSsa` (an identity pass) given `Cfg.SsaInt` of
its input; for `refusing`, which does not need it, without. -/
example {g : Cfg.Unit} {gs gs' : List Cfg.Unit} (h : seesSsa.Some gs gs') (hs : Cfg.SsaInt g) :
    seesSsa.Some (g :: gs) (seesSsa.unit g :: gs') :=
  .apply h fun _ => hs

/-- For a pass that needs SSA, a unit it changed in `Pass.Some` is in
`Cfg.SsaInt`: only `apply` can change it, and `apply` asks for it. -/
theorem ssaInt_of_some {P : Pass} (hn : P.needsSsa = true) {g : Cfg.Unit} {gs gs' : List Cfg.Unit}
    (hne : P.unit g ≠ g) (h : P.Some (g :: gs) (P.unit g :: gs')) : Cfg.SsaInt g := by
  have key : ∀ as bs, P.Some as bs → as = g :: gs → bs = P.unit g :: gs' → Cfg.SsaInt g := by
    intro as bs h ha hb
    cases h with
    | nil => cases ha
    | keep _ =>
      rename_i g₀ _ _ _
      have h₁ : g₀ = g := (List.cons.inj ha).1
      have h₂ : g₀ = P.unit g := (List.cons.inj hb).1
      exact absurd (h₂.symm.trans h₁) hne
    | apply _ hs =>
      rename_i g₀ _ _ _
      have h₁ : g₀ = g := (List.cons.inj ha).1
      subst h₁
      exact hs hn
  exact key _ _ h rfl rfl

/-- An unchanged unit is admitted without it (`keep`). -/
example {g : Cfg.Unit} {gs gs' : List Cfg.Unit} (h : seesSsa.Some gs gs') : seesSsa.Some (g :: gs) (g :: gs') :=
  .keep h

example {g : Cfg.Unit} {gs gs' : List Cfg.Unit} (h : refusing.Some gs gs') :
    refusing.Some (g :: gs) (refusing.unit g :: gs') :=
  .apply h fun hn => nomatch hn

/-- The schedule's guarantee holds of the test passes. -/
example (us : List (Opts × Cfg.Unit)) (E : C.EnvSpec) (m₀ : C.Mem)
    (hpre : ∀ p ∈ us, Pre p.2) (hssa : ∀ p ∈ us, Cfg.SsaInt p.2) (hst : Start (us.map (·.2)) m₀) :
    Sem.Refines (Cfg.lts (us.map fun p => runOn [refusing, seesSsa, idle] p.1 p.2) E) (.wait [] m₀, [])
      (Cfg.lts (us.map (·.2)) E) (.wait [] m₀, []) :=
  (runOn_refines [refusing, seesSsa, idle] (by simp [refusing_correct, seesSsa_correct, idle_correct]) us E m₀
    hpre hssa hst).2.1

/-- At `O0` the middle end is `middle` and the prune. -/
example (o : Opts) (lc : Lc.Unit) (h : o.optLevel = .O0) : middleAt o lc = prune (middle lc) := by
  simp [middleAt, Opt.run, h, passesAt_schedule_O0, runPasses]


/-! ### The restricted escape (`Opt.Refines` against `Sem.Refines`)

Small transition systems: a target that terminates at once; a source
that takes one silent step into undefined behaviour (`srcU`) or into an
environment contract violation (`srcE`); and a target that is undefined
at once. With every step into undefined behaviour marked model-only
(`fun _ => True`, as `ModelOnly` marks every such `Cfg` step outside its
genuine list), the source's undefined behaviour is no escape for
`Opt.Refines`, though it is for `Sem.Refines`; an environment violation
still is, and an exact `ub []` match needs none. -/

section Escape
open VerifiedCC.Sem

def tgtT : LTS _root_.Unit _root_.Unit := { step := fun _ _ _ => False, final := fun _ => True, ub := fun _ => False }
def tgtU : LTS _root_.Unit _root_.Unit := { step := fun _ _ _ => False, final := fun _ => False, ub := fun _ => True }
def srcU : LTS Bool _root_.Unit := { step := fun s l s' => s = false ∧ l = none ∧ s' = true, final := fun _ => False, ub := fun s => s = true }
def srcE : LTS Bool _root_.Unit :=
  { step := fun s l s' => s = false ∧ l = none ∧ s' = true, final := fun _ => False, ub := fun _ => False,
    envBad := fun s => s = true }

/-- A one-state system with no step has only the empty trace. -/
theorem star_nil {L : LTS _root_.Unit _root_.Unit} (hL : ∀ l s', ¬ L.step () l s') {tr : List _root_.Unit} {s' : _root_.Unit}
    (h : Star L () tr s') : tr = [] := by
  cases h with
  | refl => rfl
  | step h _ => exact absurd h (hL _ _)

theorem tgtT_beh {bt : Beh _root_.Unit} (h : Behaves tgtT () bt) : bt = .term [] := by
  have hn : ∀ l s', ¬ tgtT.step () l s' := fun _ _ h => h
  cases h with
  | term h _ => rw [star_nil hn h]
  | ub _ h => exact h.elim
  | envBad _ h => exact h.elim
  | fault _ h => exact h.elim
  | trap _ h => exact h.elim
  | stuck _ h => exact (h.1 trivial).elim
  | diverge _ x _ => exact (x.steps 0).elim
  | react x _ => exact (x.steps 0).elim

theorem tgtU_beh {bt : Beh _root_.Unit} (h : Behaves tgtU () bt) : bt = .ub [] := by
  have hn : ∀ l s', ¬ tgtU.step () l s' := fun _ _ h => h
  cases h with
  | term _ h => exact h.elim
  | ub h _ => rw [star_nil hn h]
  | envBad _ h => exact h.elim
  | fault _ h => exact h.elim
  | trap _ h => exact h.elim
  | stuck _ h => exact (h.2.1 trivial).elim
  | diverge _ x _ => exact (x.steps 0).elim
  | react x _ => exact (x.steps 0).elim

theorem srcU_ub : Behaves srcU false (.ub []) := .ub (.step (l := none) ⟨rfl, rfl, rfl⟩ (.refl true)) rfl

/-- A marked step into undefined behaviour does not permit the target's
termination. -/
theorem no_ub_escape : ¬ Opt.Refines (fun _ => True) tgtT () srcU false := by
  intro h
  obtain ⟨bs, hb, hi⟩ := h (.term []) (.term (.refl ()) trivial)
  rcases hi with e | ⟨tr, ⟨-, ⟨_, _, s₀, _, _, _, _, _, hmo⟩⟩ | rfl, -⟩ | ⟨_, e, -⟩
  · subst e
    cases hb with
    | term _ hf => exact hf
  · exact hmo trivial
  · cases hb with
    | envBad _ h => exact h
  · cases e

/-- `Sem.Refines` takes that escape. -/
theorem sem_ub_escape : Sem.Refines tgtT () srcU false := by
  intro bt hb
  rw [tgtT_beh hb]
  exact ⟨.ub [], srcU_ub, .inr (.inl ⟨[], .inl rfl, List.nil_prefix⟩)⟩

/-- An environment contract violation stays an escape. -/
theorem envBad_escape : Opt.Refines (fun _ => True) tgtT () srcE false := by
  intro bt hb
  rw [tgtT_beh hb]
  exact ⟨.envBad [], .envBad (.step (l := none) ⟨rfl, rfl, rfl⟩ (.refl true)) rfl,
    .inr (.inl ⟨[], .inr rfl, List.nil_prefix⟩)⟩

/-- An exact undefined-behaviour match needs no escape. -/
theorem ub_exact : Opt.Refines (fun _ => True) tgtU () srcU false := by
  intro bt hb
  rw [tgtU_beh hb]
  exact ⟨.ub [], srcU_ub, .inl rfl⟩

/-! A genuine escape: after a visible event, a step from an unmarked
state into undefined behaviour (`srcV`, nothing marked) permits a target
that emits the event and terminates (`tgtV`); and through two links, a
genuine escape at the middle program matched exactly by the last source
composes (`Opt.Refines.trans`, the premise on the last source only). -/

def tgtV : LTS Bool _root_.Unit := { step := fun s l s' => s = false ∧ l = some () ∧ s' = true, final := fun s => s = true, ub := fun _ => False }
def srcV : LTS Nat _root_.Unit :=
  { step := fun s l s' => (s = 0 ∧ l = some () ∧ s' = 1) ∨ (s = 1 ∧ l = none ∧ s' = 2), final := fun _ => False,
    ub := fun s => s = 2 }

theorem tgtV_star {tr : List _root_.Unit} {s' : Bool} (h : Star tgtV false tr s') :
    (tr = [] ∧ s' = false) ∨ (tr = [()] ∧ s' = true) := by
  cases h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | step h hs =>
    obtain ⟨-, rfl, rfl⟩ := h
    cases hs with
    | refl => exact .inr ⟨rfl, rfl⟩
    | step h _ => exact absurd h.1 (by decide)

theorem tgtV_beh {bt : Beh _root_.Unit} (h : Behaves tgtV false bt) : bt = .term [()] := by
  cases h with
  | term h hf =>
    rcases tgtV_star h with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · simp [tgtV] at hf
    · rfl
  | ub _ h => exact h.elim
  | envBad _ h => exact h.elim
  | fault _ h => exact h.elim
  | trap _ h => exact h.elim
  | stuck h hs =>
    rcases tgtV_star h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd ⟨rfl, rfl, rfl⟩ (hs.2.2.2.2.2 (some ()) true)
    · exact absurd rfl hs.1
  | diverge _ x hl =>
    have := (x.steps 0).2.1
    rw [hl] at this
    cases this
  | react x _ =>
    have h0 := x.steps 0
    have h1 := x.steps 1
    rw [x.start] at h0
    obtain ⟨-, -, e⟩ := h0
    rw [e] at h1
    exact absurd h1.1 (by decide)

theorem srcV_ub : Behaves srcV 0 (.ub [()]) :=
  .ub (.step (l := some ()) (.inl ⟨rfl, rfl, rfl⟩) (.step (l := none) (.inr ⟨rfl, rfl, rfl⟩) (.refl 2))) rfl

theorem genuine_escape : Opt.Refines (fun _ => False) tgtV false srcV 0 := by
  intro bt hb
  rw [tgtV_beh hb]
  refine ⟨.ub [()], srcV_ub,
    Or.inr (Or.inl ⟨[()], Or.inl ⟨rfl, [()], none, 1, 2, ?_, Or.inr ⟨rfl, rfl, rfl⟩, rfl, rfl, id⟩, List.prefix_refl _⟩)⟩
  exact .step (l := some ()) (.inl ⟨rfl, rfl, rfl⟩) (.refl 1)

theorem srcV_noModelOnly : Opt.NoModelOnly srcV (fun _ => False) 0 :=
  ⟨by simp [srcV], fun _ _ _ _ _ _ _ h => h⟩

theorem two_links : Opt.Refines (fun _ => False) tgtV false srcV 0 :=
  genuine_escape.trans (Opt.Refines.refl _ srcV 0) srcV_noModelOnly

/-- The failing step itself emitting the escape's last event: a step
that emits `()` and enters undefined behaviour (as `Cfg.Step.callInUB`
can) permits a target that emits it and terminates. -/
def srcW : LTS Bool _root_.Unit := { step := fun s l s' => s = false ∧ l = some () ∧ s' = true, final := fun _ => False, ub := fun s => s = true }

theorem event_escape : Opt.Refines (fun _ => False) tgtV false srcW false := by
  intro bt hb
  rw [tgtV_beh hb]
  exact ⟨.ub [()], .ub (.step (l := some ()) ⟨rfl, rfl, rfl⟩ (.refl true)) rfl,
    Or.inr (Or.inl ⟨[()], Or.inl ⟨rfl, [], some (), false, true, .refl false, ⟨rfl, rfl, rfl⟩, rfl, rfl, id⟩,
      List.prefix_refl _⟩)⟩

/-! Two links where the middle program does not meet the premise: `srcM`
fails genuinely after `true` (from 1, unmarked) and marked after `false`
(from 3, `MOm` marks it), so `NoModelOnly` fails for it; the last source
is `srcM` with nothing marked, whose failures are all genuine. -/

def tgtB : LTS Bool Bool := { step := fun s l s' => s = false ∧ l = some true ∧ s' = true, final := fun s => s = true, ub := fun _ => False }
def srcM : LTS Nat Bool :=
  { step := fun s l s' => (s = 0 ∧ l = some true ∧ s' = 1) ∨ (s = 1 ∧ l = none ∧ s' = 2) ∨
      (s = 0 ∧ l = some false ∧ s' = 3) ∨ (s = 3 ∧ l = none ∧ s' = 4),
    final := fun _ => False, ub := fun s => s = 2 ∨ s = 4 }

theorem tgtB_beh {bt : Beh Bool} (h : Behaves tgtB false bt) : bt = .term [true] := by
  have hstar : ∀ {tr s'}, Star tgtB false tr s' → (tr = [] ∧ s' = false) ∨ (tr = [true] ∧ s' = true) := by
    intro tr s' h
    cases h with
    | refl => exact .inl ⟨rfl, rfl⟩
    | step h hs =>
      obtain ⟨-, rfl, rfl⟩ := h
      cases hs with
      | refl => exact .inr ⟨rfl, rfl⟩
      | step h _ => exact absurd h.1 (by decide)
  cases h with
  | term h hf =>
    rcases hstar h with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · simp [tgtB] at hf
    · rfl
  | ub _ h => exact h.elim
  | envBad _ h => exact h.elim
  | fault _ h => exact h.elim
  | trap _ h => exact h.elim
  | stuck h hs =>
    rcases hstar h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd ⟨rfl, rfl, rfl⟩ (hs.2.2.2.2.2 (some true) true)
    · exact absurd rfl hs.1
  | diverge _ x hl =>
    have := (x.steps 0).2.1
    rw [hl] at this
    cases this
  | react x _ =>
    have h0 := x.steps 0
    have h1 := x.steps 1
    rw [x.start] at h0
    obtain ⟨-, -, e⟩ := h0
    rw [e] at h1
    exact absurd h1.1 (by decide)

theorem middle_escape : Opt.Refines (fun s => s = 3) tgtB false srcM 0 := by
  intro bt hb
  rw [tgtB_beh hb]
  refine ⟨.ub [true], .ub (.step (l := some true) (.inl ⟨rfl, rfl, rfl⟩) (.step (l := none) (.inr (.inl ⟨rfl, rfl, rfl⟩)) (.refl 2)))
    (.inl rfl), Or.inr (Or.inl ⟨[true], Or.inl ⟨rfl, [true], none, 1, 2, ?_, .inr (.inl ⟨rfl, rfl, rfl⟩), rfl, .inl rfl,
      by decide⟩, List.prefix_refl _⟩)⟩
  exact .step (l := some true) (.inl ⟨rfl, rfl, rfl⟩) (.refl 1)

/-- The middle program fails the premise. -/
theorem middle_not_premise : ¬ Opt.NoModelOnly srcM (fun s => s = 3) 0 := fun hn =>
  hn.step [false] 3 none 4 (.step (l := some false) (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))) (.refl 3))
    (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))) (.inr rfl) rfl

theorem last_premise : Opt.NoModelOnly srcM (fun _ => False) 0 :=
  ⟨by simp [srcM], fun _ _ _ _ _ _ _ h => h⟩

/-- Composed with the premise on the last source only. -/
theorem two_links_middle : Opt.Refines (fun _ => False) tgtB false srcM 0 :=
  middle_escape.trans (Opt.Refines.refl _ srcM 0) last_premise

end Escape

end VerifiedCC.Proof.Opt.PassTests
