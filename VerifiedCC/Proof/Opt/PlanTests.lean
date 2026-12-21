/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.Plan

/-!
# Tests of the witness plan

`Compile/Opt/Plan.lean`, `Proof/Opt/Plan.lean`. A unit whose `main` calls
the foreign `puts` twice, names the foreign `errno_obj`'s address, and
calls its own `helper`: the plan designates the first call of `puts` and
the address of `errno_obj`, and nothing for `helper`, which the unit
defines. A candidate that replaces the designated call fails the check;
one that drops only the other call passes it, and so does one that
keeps the body. Across two functions calling `puts`, the call is
designated in the first only, and the second's terminator naming its
address is designated on its own. An object definition and an
internal-linkage function of the same spelling as an external reference
are not foreign. The test pass commits where no designated reference is
lost and falls back where one would be.
-/

namespace VerifiedCC.Proof.Opt.PlanTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Opt

def sigV : Sig := { params := [], ret := none }

def callTo (f : String) : Inst := .op (.call none (.direct { name := f }) sigV [])

def addrOf (g : String) : Inst := .op (.set (t := .ptr) ⟨0⟩ (.sym { name := g }))

def mainF (body : List Inst) : Func :=
  { name := { name := "main" }, sig := sigV, slots := [], params := [], entry := 0,
    blocks := [(0, { params := [], body, term := .ret none })] }

def helperF : Func :=
  { name := { name := "helper" }, sig := sigV, slots := [], params := [], entry := 0,
    blocks := [(0, { params := [], body := [], term := .ret none })] }

def unitOf (body : List Inst) : Cfg.Unit :=
  { target := "x86_64", globals := [], decls := [], funcs := [mainF body, helperF] }

def body₀ : List Inst := [callTo "helper", callTo "puts", addrOf "errno_obj", callTo "puts"]

def g₀ : Cfg.Unit := unitOf body₀

/-- The plan as a set, as `prep` gives it. -/
def plan₀ : Std.HashSet Witness := (UnitCtx.ofUnit g₀).plan

/-- A neutral instruction, in place of a reference. -/
def nop : Inst := .op (.set (t := .cint) ⟨1⟩ (.const 0))

/-! The checks run by evaluation (`#guard`): the hash sets do not reduce
in the kernel. -/

/- The plan: the first call of `puts` (position 1) and the address of
`errno_obj` (position 2); none for `helper`, defined by the unit. -/
#guard planOf g₀ ==
    [⟨{ name := "puts" }, true, { name := "main" }, 0, 1⟩, ⟨{ name := "errno_obj" }, false, { name := "main" }, 0, 2⟩]

/- Replacing the designated call of `puts` by a neutral instruction
fails the check, the other references staying at their positions. -/
#guard !keepsPlan plan₀ (mainF body₀) (mainF [callTo "helper", nop, addrOf "errno_obj", callTo "puts"])

/- Replacing the address use fails it too. -/
#guard !keepsPlan plan₀ (mainF body₀) (mainF [callTo "helper", callTo "puts", nop, callTo "puts"])

/- Dropping the other call of `puts` (position 3) passes: the designated
one is kept. -/
#guard keepsPlan plan₀ (mainF body₀) (mainF [callTo "helper", callTo "puts", addrOf "errno_obj"])

/- Replacing the call of the unit's own `helper` passes. -/
#guard keepsPlan plan₀ (mainF body₀) (mainF [nop, callTo "puts", addrOf "errno_obj"])

/-- An unchanged body passes, and a function of the unit the plan names
nothing in passes whatever its candidate. -/
example : keepsPlan plan₀ (mainF body₀) (mainF body₀) = true := keepsPlan_self _ _
#guard keepsPlan plan₀ helperF (mainF [])

/-- The plan is complete for each foreign pair of the references
(`ForeignRef`, `plan_complete`); import witnesses have no site, and
passes carry them (`Pass.unit_imports`). -/
example : ∃ w ∈ planOf g₀, w.sym = { name := "puts" } ∧ w.call = true ∧ ∃ f ∈ g₀.funcs, w.holds f :=
  plan_complete (call := true) ⟨⟨sigV, mainF body₀, by simp [g₀, unitOf], by decide⟩, by decide⟩

/-! ### Across functions

`first` and `second` both call the foreign `puts`, and `second`'s
terminator returns its address: the call is designated in `first` only,
and the address in `second`, independently. -/

def fnWith (name : String) (body : List Inst) (term : Term) : Func :=
  { name := { name }, sig := sigV, slots := [], params := [], entry := 0,
    blocks := [(0, { params := [], body, term })] }

def retPuts : Term := .ret (some ⟨.ptr, .sym { name := "puts" }⟩)

def g₁ : Cfg.Unit :=
  { target := "x86_64", globals := [], decls := [],
    funcs := [fnWith "first" [callTo "puts"] (.ret none), fnWith "second" [callTo "puts"] retPuts] }

def plan₁ : Std.HashSet Witness := (UnitCtx.ofUnit g₁).plan

#guard planOf g₁ ==
    [⟨{ name := "puts" }, true, { name := "first" }, 0, 0⟩, ⟨{ name := "puts" }, false, { name := "second" }, 0, 1⟩]

/- `second` may drop its call, but not the address in its terminator;
`first` may not drop its call. -/
#guard keepsPlan plan₁ (fnWith "second" [callTo "puts"] retPuts) (fnWith "second" [nop] retPuts)
#guard !keepsPlan plan₁ (fnWith "second" [callTo "puts"] retPuts) (fnWith "second" [callTo "puts"] (.ret none))
#guard !keepsPlan plan₁ (fnWith "first" [callTo "puts"] (.ret none)) (fnWith "first" [nop] (.ret none))

/-! ### Two keys at one site

`f(&g)` holds a call witness and an address witness at one position;
dropping the argument loses the address witness though the call stays. -/

def callWith (f : String) (g : String) : Inst :=
  .op (.call none (.direct { name := f }) { params := [.ptr], ret := none } [⟨.ptr, .sym { name := g }⟩])

def g₅ : Cfg.Unit := { target := "x86_64", globals := [], decls := [], funcs := [mainF [callWith "f" "g"]] }

#guard planOf g₅ ==
    [⟨{ name := "f" }, true, { name := "main" }, 0, 0⟩, ⟨{ name := "g" }, false, { name := "main" }, 0, 0⟩]
#guard !keepsPlan (UnitCtx.ofUnit g₅).plan (mainF [callWith "f" "g"])
    (mainF [.op (.call none (.direct { name := "f" }) { params := [.ptr], ret := none } [⟨.ptr, .null⟩])])

/-! ### Edge arguments

The only `&ext` is an argument of a branch's untaken edge, or of a jump:
designated there, and a candidate that drops it fails the check (the
imports are syntactic, so an untaken edge counts). -/

def one : Expr .cint := .const (BitVec.ofInt 32 1)
def toExt : Edge := ⟨7, [⟨.ptr, .sym { name := "ext" }⟩]⟩

def gBr (e : Edge) : Cfg.Unit :=
  { target := "x86_64", globals := [], decls := [], funcs := [fnWith "main" [] (.branch one ⟨7, []⟩ e)] }

#guard planOf (gBr toExt) == [⟨{ name := "ext" }, false, { name := "main" }, 0, 0⟩]
#guard !keepsPlan (UnitCtx.ofUnit (gBr toExt)).plan (fnWith "main" [] (.branch one ⟨7, []⟩ toExt))
    (fnWith "main" [] (.branch one ⟨7, []⟩ ⟨7, []⟩))
#guard planOf { gBr toExt with funcs := [fnWith "main" [nop] (.jump toExt)] } ==
    [⟨{ name := "ext" }, false, { name := "main" }, 0, 1⟩]
#guard !keepsPlan (UnitCtx.ofUnit { gBr toExt with funcs := [fnWith "main" [nop] (.jump toExt)] }).plan
    (fnWith "main" [nop] (.jump toExt)) (fnWith "main" [nop] (.jump ⟨7, []⟩))

/-! ### Blocks

`twoBlocks` has blocks 5 and 7, each with one instruction at position
0; `puts` is called in block 7 only, then in block 5 too in a later
version. The witness names block 7, and a candidate that moves the call
to block 5 loses it. -/

def twoBlocks (b5 b7 : List Inst) : Func :=
  { name := { name := "main" }, sig := sigV, slots := [], params := [], entry := 5,
    blocks := [(5, { params := [], body := b5, term := .jump ⟨7, []⟩ }), (7, { params := [], body := b7, term := .ret none })] }

def g₄ : Cfg.Unit := { target := "x86_64", globals := [], decls := [], funcs := [twoBlocks [nop] [callTo "puts"]] }

#guard planOf g₄ == [⟨{ name := "puts" }, true, { name := "main" }, 7, 0⟩]
#guard !keepsPlan (UnitCtx.ofUnit g₄).plan (twoBlocks [nop] [callTo "puts"]) (twoBlocks [callTo "puts"] [nop])
#guard keepsPlan (UnitCtx.ofUnit g₄).plan (twoBlocks [nop] [callTo "puts"]) (twoBlocks [callTo "puts"] [callTo "puts"])

/- With calls in both blocks, the first site in block order is block 5's. -/
#guard planOf { g₄ with funcs := [twoBlocks [callTo "puts"] [callTo "puts"]] } ==
    [⟨{ name := "puts" }, true, { name := "main" }, 5, 0⟩]

/-! ### Objects and linkage

`g₂` defines the object `data` and declares `ext`, and defines an
internal-linkage `h`; `main` names both objects' addresses and calls
the internal `h` and the external `h` of the same spelling. Only `ext`'s
address and the external `h`'s call are foreign. -/

def obj (name : String) (init : Option (Array LeanCFrontend.Ast.DataItem)) : Lc.Global :=
  { name := { name }, size := 4, align := 4, readOnly := false, init }

def hInt : SymRef := { name := "h", internal := true }

def mainF₂ : Func :=
  fnWith "main" [addrOf "data", addrOf "ext", .op (.call none (.direct hInt) sigV []), callTo "h"] (.ret none)

def g₂ : Cfg.Unit :=
  { target := "x86_64", globals := [obj "data" (some #[.zeros 4]), obj "ext" none], decls := [],
    funcs := [mainF₂, { fnWith "h" [] (.ret none) with name := hInt }] }

#guard planOf g₂ ==
    [⟨{ name := "ext" }, false, { name := "main" }, 0, 1⟩, ⟨{ name := "h" }, true, { name := "main" }, 0, 3⟩]

/-! ## A pass that checks its candidates against the plan

`emptying` empties every block's body, and commits that candidate only
if it keeps the plan its `prep` computed (`UnitCtx.ofUnit`): otherwise it
falls back. `imports_of_keeps` gives it the contract's `imports` field.
On `g₀` it falls back on `main`, whose designated references the
candidate drops. -/

/-- Every block's body emptied. -/
def emptied (f : Func) : Func := { f with blocks := f.blocks.map fun lb => (lb.1, { lb.2 with body := [] }) }

theorem emptied_ne {f : Func} (h : f.blocks.any (fun lb => !lb.2.body.isEmpty) = true) : emptied f ≠ f := by
  intro e
  have hb := congrArg Func.blocks e
  simp only [emptied] at hb
  obtain ⟨lb, hlb, hne⟩ := List.any_eq_true.mp h
  have : (lb.1, { lb.2 with body := [] }) ∈ f.blocks := by rw [← hb]; exact List.mem_map_of_mem hlb
  have key : ∀ l : List (Label × Block), l.map (fun lb => (lb.1, { lb.2 with body := [] })) = l →
      ∀ x ∈ l, x.2.body = [] := by
    intro l hl x hx
    induction l with
    | nil => cases hx
    | cons y l ih =>
      simp only [List.map_cons, List.cons.injEq] at hl
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [← hl.1]
      · exact ih hl.2 hx
  simp [key _ hb lb hlb] at hne

def emptying : Pass where
  name := "emptying"
  prep := UnitCtx.ofUnit
  run u f :=
    if keepsPlan u.plan f (emptied f) = true then
      if h : f.blocks.any (fun lb => !lb.2.body.isEmpty) = true then .changed (emptied f) (emptied_ne h) else .noChange
    else .fallback
  needsSsa := false
  levels := [.O1]

theorem emptying_body (g : Cfg.Unit) (f : Func) :
    emptying.func g f = f ∨ (emptying.func g f = emptied f ∧ keepsPlan (UnitCtx.ofUnit g).plan f (emptied f) = true) := by
  simp only [Pass.func, emptying]
  split
  · split
    · exact .inr ⟨rfl, by assumption⟩
    · exact .inl rfl
  · exact .inl rfl

theorem emptying_header (g : Cfg.Unit) (f : Func) : Opt.Header (emptying.func g f) = Opt.Header f := by
  rcases emptying_body g f with h | ⟨h, -⟩ <;> rw [h]; rfl

/-- **`emptying` keeps the imports**, by the plan. -/
theorem emptying_imports : ∀ g k, Opt.Foreign g k → Opt.Foreign (emptying.unit g) k :=
  imports_of_keeps emptying_header fun g f _ => by
    rcases emptying_body g f with h | ⟨h, hk⟩
    · rw [h]; exact keepsPlan_self _ _
    · rw [h]; exact hk

/- On `g₀` it falls back on `main`, and empties nothing there. -/
#guard (emptying.func g₀ (mainF body₀)).blocks.map (·.2.body.length) == [4]

/- On a unit whose `main` holds no designated reference beside one that
does, it commits the first and falls back on the second: one change,
one fallback (`Pass.apply`'s counts `(changed, noChange, fallback)`). -/
def g₃ : Cfg.Unit :=
  { target := "x86_64", globals := [], decls := [],
    funcs := [fnWith "quiet" [nop] (.ret none), fnWith "loud" [callTo "puts"] (.ret none)] }

#guard (emptying.apply g₃).2 == ("emptying", 1, 0, 1)
#guard ((emptying.apply g₃).1.funcs.map fun f => f.blocks.map (·.2.body.length)) == [[0], [1]]

end VerifiedCC.Proof.Opt.PlanTests
