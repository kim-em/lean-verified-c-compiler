/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.Program
import TrackerTheorems.Logic.Frame

/-!
# The parts of `blend`'s definition

The definition of `blend` in the frozen AST (`program`), and its parts,
named, with their shapes, proved by evaluation: its seven `unsigned`
parameters (`bP`), its three `unsigned` locals `r`, `g` and `b`, each
declared with an initialiser of the form `chanE`, and the expression it
returns, `packE`.
-/

namespace TrackerTheorems.Rgb

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `blend`'s declaration. -/
def blendDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "blend")).get!

/-- `blend`'s body. -/
def blendBody : FunctionBody := blendDecl.body.get!

theorem find_blend : program.functions.toList.find? (·.symbol == "blend") = some blendDecl := by rfl

theorem blendDecl_body : blendDecl.body = some blendBody := by rfl

/-- `unsigned`. -/
abbrev tU : QualType := .mk (.int .uint) {} none
/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none

/-- The rvalue of the `unsigned` variable `x`. -/
abbrev rdU (x : String) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) tU .lvalue l₁) false false []) tU .rvalue l₂

/-- An operation on `unsigned`. -/
abbrev opU (o : ArithOp) (a b : Expr) (l : SrcPos) : Expr := .mk (.arith o (.unsigned 32) a b false) tU .rvalue l

/-- An `unsigned` constant. -/
abbrev constU (v : Int) (l : SrcPos) : Expr := .mk (.intConst v) tU .rvalue l

/-- The initialiser of a channel, `(c1 * alpha + c2 * (255u - alpha)) / 255u`,
with the source positions `l`. -/
abbrev chanE (c1 c2 : String) (l : List SrcPos) : Expr :=
  opU .div
    (opU .add (opU .mul (rdU c1 l[0]! l[1]!) (rdU "alpha" l[2]! l[3]!) l[4]!)
      (opU .mul (rdU c2 l[5]! l[6]!) (opU .sub (constU 255 l[7]!) (rdU "alpha" l[8]! l[9]!) l[10]!) l[11]!) l[12]!)
    (constU 255 l[13]!) l[14]!

/-- The expression `blend` returns, `r << 16 | g << 8 | b`, with the
source positions `l`. -/
abbrev packE (l : List SrcPos) : Expr :=
  opU .bitOr
    (opU .bitOr (opU .shl (rdU "r" l[0]! l[1]!) (.mk (.intConst 16) tI .rvalue l[2]!) l[3]!)
      (opU .shl (rdU "g" l[4]! l[5]!) (.mk (.intConst 8) tI .rvalue l[6]!) l[7]!) l[8]!)
    (rdU "b" l[9]! l[10]!) l[11]!

/-- **`blend`'s body**: a block declaring `r`, `g` and `b`, each with
its channel's initialiser, then `return r << 16 | g << 8 | b;`. -/
theorem blendBody_body : ∃ l₁ l₂ l₃ l₄ : List SrcPos,
    blendBody.body = .block #["r", "g", "b"]
      #[.init "r" #[.store #[] (chanE "r1" "r2" l₁)], .init "g" #[.store #[] (chanE "g1" "g2" l₂)],
        .init "b" #[.store #[] (chanE "b1" "b2" l₃)], .ret (some (packE l₄))] :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _],
    [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], [_, _, _, _, _, _, _, _, _, _, _, _], rfl⟩

/-! ### Parameters and locals -/

/-- `blend`'s parameters, `r1`, `g1`, `b1`, `r2`, `g2`, `b2` and `alpha`. -/
def bP (i : Nat) : Param := blendBody.params[i]!

theorem blendBody_params : blendBody.params.toList = [bP 0, bP 1, bP 2, bP 3, bP 4, bP 5, bP 6] := by rfl

/-- The parameters' names. -/
abbrev bNames : List String := ["r1", "g1", "b1", "r2", "g2", "b2", "alpha"]

theorem blendBody_names : blendBody.params.toList.map (·.var.name) = bNames := by rfl

/-- The locals' names. -/
abbrev lNames : List String := ["r", "g", "b"]

theorem blendBody_locals : blendBody.locals.toList.map (·.name) = lNames := by rfl

/-- `blend`'s type, `unsigned (unsigned, …, unsigned)`, seven parameters,
with a prototype. -/
abbrev blendFty : FunType := .mk tU (List.replicate 7 tU) false true

theorem blendDecl_type : blendDecl.type = blendFty := by rfl

theorem blendDecl_variadic : blendDecl.type.variadic = false := by rfl
theorem blendBody_hasVolParam : hasVolParam blendBody = false := by rfl
theorem blendDecl_noreturn (L : Linked) : ¬ L.NoreturnFn blendDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show blendDecl.noreturn = false by rfl, show blendDecl.linkage = .internal by rfl] at h

theorem blendBody_incoming : blendBody.params.toList.map (·.incoming.ty.nonAtomic) = List.replicate 7 (.int .uint) := by
  rfl

/-- **`blend`'s parameters are `unsigned`**, of 4 bytes. -/
theorem bP_int {L : Linked} (hT : L.target = Target.x86_64_linux) :
    ∀ p ∈ blendBody.params.toList, IntParam L.target p 4 false := by
  rw [hT, blendBody_params]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact IntParam.x86 rfl rfl rfl (by simp [x86Ints])

/-- The declaration of the local or parameter `x`, in `blend`'s activations. -/
def bVar (x : String) : LocalVar := (blendBody.params.toList.map (·.var) ++ blendBody.locals.toList).find? (·.name == x)
  |>.get!

theorem localVar_blend {a : Act} (ha : a.body = blendBody) {x : String} (hx : x ∈ bNames ∨ x ∈ lNames) :
    a.localVar x = some (bVar x) := by
  simp only [Act.localVar, ha]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> rfl

/-- **`blend`'s variables are `unsigned`**, of 4 bytes. -/
theorem bVar_int {L : Linked} (hT : L.target = Target.x86_64_linux) {x : String} (hx : x ∈ bNames ∨ x ∈ lNames) :
    IntVar L.target (bVar x) 4 false := by
  rw [hT]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
    exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem bVar_type (x : String) (hx : x ∈ bNames ∨ x ∈ lNames) : (bVar x).type = tU := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> rfl

end TrackerTheorems.Rgb
