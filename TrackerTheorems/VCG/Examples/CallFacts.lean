/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Examples.CallProgram
import TrackerTheorems.VCG.CallStmt
import TrackerTheorems.Logic.Observed

/-!
# The parts of the call example's definitions

The definitions of `sq`, `both`, `sum` and `sum_to` in the frozen AST
(`program`), their parts named, with their shapes, proved by evaluation;
the activations of their bodies; the memory at their entry
(`pushArgs`: one `int` cell); the values of the pure expressions; and
the end of a frame (`frame_end`: the caller's memory kept, sound).
-/

namespace VerifiedCC.Logic.VCG.Examples.CallEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### Types and expressions -/

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- The type of every function of the unit, `int (int)`, with a prototype. -/
abbrev iFty : FunType := .mk tI [tI] false true
/-- The function type `int (int)`. -/
abbrev tF : QualType := .mk (.function iFty) {} none
/-- `int (*)(int)`. -/
abbrev tPF : QualType := .mk (.pointer tF) {} none

/-- The `int` variable `x`, an lvalue. -/
abbrev lvI (x : String) (l : SrcPos) : Ast.Expr := .mk (.var (.local x)) tI .lvalue l
/-- The rvalue of the `int` variable `x`. -/
abbrev rdI (x : String) (l₁ l₂ : SrcPos) : Ast.Expr := .mk (.conv .lvalue (lvI x l₁) false false []) tI .rvalue l₂
/-- The `int` constant `k`. -/
abbrev cI (k : Int) (l : SrcPos) : Ast.Expr := .mk (.intConst k) tI .rvalue l
/-- `int` arithmetic. -/
abbrev arI (o : ArithOp) (a b : Ast.Expr) (l : SrcPos) : Ast.Expr := .mk (.arith o (.signed 32) a b false) tI .rvalue l
/-- The function `s`, decayed to a pointer. -/
abbrev decG (s : String) (l₁ l₂ : SrcPos) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global s none)) tF .lvalue l₁) false false []) tPF .rvalue l₂
/-- `struct ops`, the unit's composite 1. -/
abbrev tOps : QualType := .mk (.composite 1) {} none
/-- `tbl.f`, read. -/
abbrev tblF (l : List SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.member (.mk (.var (.global "tbl" none)) tOps .lvalue l[0]!) 1 0) tPF .lvalue l[1]!)
    false false []) tPF .rvalue l[2]!
/-- `*tbl.f`, decayed to a pointer. -/
abbrev decTbl (sb : Bool) (l : List SrcPos) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.deref (tblF l) sb) tF .lvalue l[3]!) false false []) tPF .rvalue l[4]!
/-- A call `f(e)` of an `int (int)` function. -/
abbrev callI (f e : Ast.Expr) (l : SrcPos) : Ast.Expr := callGE f #[e] iFty false tI .rvalue l

/-! ### The declarations -/

/-- The unit's function `s`. -/
def declOf (s : String) : FunctionDecl := (program.functions.toList.find? (·.symbol == s)).get!
/-- Its body. -/
def bodyOf (s : String) : FunctionBody := (declOf s).body.get!

abbrev sqD : FunctionDecl := declOf "sq"
abbrev sqB : FunctionBody := bodyOf "sq"
abbrev bothD : FunctionDecl := declOf "both"
abbrev bothB : FunctionBody := bodyOf "both"
abbrev sumD : FunctionDecl := declOf "sum"
abbrev sumB : FunctionBody := bodyOf "sum"
abbrev sumToD : FunctionDecl := declOf "sum_to"
abbrev sumToB : FunctionBody := bodyOf "sum_to"

/-- The four functions' names. -/
def fns : List String := ["sq", "both", "sum", "sum_to"]

theorem decl_type {s : String} (h : s ∈ fns) : (declOf s).type = iFty := by
  simp only [fns, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem decl_variadic {s : String} (h : s ∈ fns) : (declOf s).type.variadic = false := by
  rw [decl_type h]; rfl

theorem body_hasVolParam {s : String} (h : s ∈ fns) : hasVolParam (bodyOf s) = false := by
  simp only [fns, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- `sq` and `sum`, of internal linkage and not `_Noreturn`, return. -/
theorem decl_noreturn {s : String} (h : s = "sq" ∨ s = "sum") (L : Linked) : ¬ L.NoreturnFn (declOf s) := by
  rcases h with rfl | rfl <;>
  · rintro (hn | ⟨hn, -⟩) <;> revert hn <;> decide

theorem body_params {s : String} (h : s ∈ fns) :
    ∃ p, (bodyOf s).params.toList = [p] ∧ IntParam Target.x86_64_linux p 4 true := by
  simp only [fns, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, IntParam.x86 rfl rfl rfl (by simp [x86Ints])⟩

theorem body_size {s : String} (h : s ∈ fns) : (bodyOf s).params.size = 1 := by
  obtain ⟨p, hp, -⟩ := body_params h
  rw [← Array.length_toList, hp]; rfl

theorem body_incoming {s : String} (h : s ∈ fns) :
    (bodyOf s).params.toList.map (·.incoming.ty.nonAtomic) = [.int .int] := by
  simp only [fns, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- The parameters' names. -/
theorem sq_names : paramNames sqB = ["x"] := rfl
theorem both_names : paramNames bothB = ["a"] := rfl
theorem sum_names : paramNames sumB = ["n"] := rfl
theorem sumTo_names : paramNames sumToB = ["n"] := rfl

/-! ### The bodies -/

/-- **`sq`'s body**: `return x * x;`. -/
theorem sq_body : ∃ (l₁ l₂ l₃ l₄ l : SrcPos),
    sqB.body = .block #[] #[.ret (some (arI .mul (rdI "x" l₁ l₂) (rdI "x" l₃ l₄) l))] :=
  ⟨_, _, _, _, _, rfl⟩

/-- **`both`'s body**: `int s = sq(a); int t = (*tbl.f)(a); return s + t;`. -/
theorem both_body : ∃ (ls : List SrcPos) (sb : Bool),
    bothB.body = .block #["s", "t"] #[
      .init "s" #[.store #[] (callI (decG "sq" ls[0]! ls[1]!) (rdI "a" ls[2]! ls[3]!) ls[4]!)],
      .init "t" #[.store #[] (callI (decTbl sb (ls.drop 5)) (rdI "a" ls[10]! ls[11]!) ls[12]!)],
      .ret (some (arI .add (rdI "s" ls[13]! ls[14]!) (rdI "t" ls[15]! ls[16]!) ls[17]!))] :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, rfl⟩

/-- **`sum`'s body**: `if (n <= 0) return 0; int r = sum(n - 1); return n + r;`. -/
theorem sum_body : ∃ (ls : List SrcPos),
    sumB.body = .block #["r"] #[
      .ite (.mk (.cmp .le (.signed 32) (rdI "n" ls[0]! ls[1]!) (cI 0 ls[2]!) false) tI .rvalue ls[3]!)
        (.ret (some (cI 0 ls[4]!))) .null,
      .init "r" #[.store #[] (callI (decG "sum" ls[5]! ls[6]!) (arI .sub (rdI "n" ls[7]! ls[8]!) (cI 1 ls[9]!) ls[10]!)
        ls[11]!)],
      .ret (some (arI .add (rdI "n" ls[12]! ls[13]!) (rdI "r" ls[14]! ls[15]!) ls[16]!))] :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], rfl⟩

/-- **`sum_to`'s body**: `return sum(n);`. -/
theorem sumTo_body : ∃ (ls : List SrcPos),
    sumToB.body = .block #[] #[.ret (some (callI (decG "sum" ls[0]! ls[1]!) (rdI "n" ls[2]! ls[3]!) ls[4]!))] :=
  ⟨[_, _, _, _, _], rfl⟩

/-! ### Values -/

section
variable {L : Linked} (hT : L.target = Target.x86_64_linux)
include hT

theorem access_tI (es : Array LeanCFrontend.Ast.EnumInfo) : accessOf L.target es tI = some (.int 4 true, 4) := by
  rw [hT]; rfl

variable {A : Act} {M : Mem}

/-- The read of an `int` variable whose cell `c` holds `v`. -/
theorem pv_rdI {x : String} {c : BlockId} (hc : A.locals x = some c)
    (hd : VerifiedCC.Logic.declVol ⟨L, A⟩ (.local x) = false) {v : Int} (hv : cellVal M c 4 true 4 = some v)
    (l₁ l₂ : SrcPos) : pureVal ⟨L, A⟩ M (rdI x l₁ l₂) = some v := by
  simp only [pureVal]
  rw [readVal_eq rfl hd (by simpa [refBlock] using hc) (access_tI hT _), hv]

/-- `int` arithmetic without overflow. -/
theorem pv_arI {o : ArithOp} {e₁ e₂ : Ast.Expr} {x y z : Int} (h₁ : pureVal ⟨L, A⟩ M e₁ = some x)
    (h₂ : pureVal ⟨L, A⟩ M e₂ = some y) (ht₁ : e₁.ty = tI) (ht₂ : e₂.ty = tI)
    (ho : intArith o true 32 x y = some z) (l : SrcPos) : pureVal ⟨L, A⟩ M (arI o e₁ e₂ l) = some z := by
  simp only [pureVal, ht₁, ht₂, h₁, h₂]
  simp (config := { decide := true }) only [intTy, QualType.ty, QualType.quals, ↓reduceIte, arithIntOf]
  exact ho
end

/-! ### Entries -/

section
variable {L : Linked} (hT : L.target = Target.x86_64_linux) {u : Nat} {s : String} (hs : s ∈ fns) {x : Int}
  (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31)
include hT hs h0 h1

theorem args_fit : ArgsFit L.target (bodyOf s).params.toList [.int x] := by
  obtain ⟨p, he, hp⟩ := body_params hs
  rw [he, hT]; exact .int hp (by simp only [Fits, ↓reduceIte]; omega) .nil

/-- The parameter's cell holds the argument. -/
theorem entry_cell (m : Mem) :
    cellVal (pushArgs (L.declTy u) m (bodyOf s).params.toList [.int x]) m.next 4 true 4 = some x := by
  obtain ⟨p, he, hp⟩ := body_params hs
  have hf : ArgsFit L.target [p] [.int x] := he ▸ args_fit hT hs h0 h1
  have := pushArgs_cell (dt := L.declTy u) hf m 0 (by simp) (x := x) rfl (n := 4) (sg := true) (hT ▸ hp)
  rw [he]; simpa using this
end

/-! ### The end of a frame -/

/-- **A frame's end**: the blocks `k` pushed on `m` (`Pushed m E k`), then
kept (`Keeps E M₂`) in a sound memory, die, keeping `m` and the memory
sound. -/
theorem frame_end {m E M₂ : Mem} {k : Nat} (hok : MemOK m) (hp : Pushed m E k) (hk : Keeps E M₂) (hM : MemOK M₂) :
    Keeps m (M₂.freeAll (List.range' m.next k)) ∧ MemOK (M₂.freeAll (List.range' m.next k)) := by
  have hK := Keeps.callN hok.fresh hp hk
  obtain ⟨pl, hc⟩ := hM.minv.consistent
  exact ⟨hK, hok.keeps hK ⟨pl, Keeps.callN_consistent hp hk hc⟩⟩

/-! ### Memory facts -/

theorem cellVal_of_blocks {m m' : Mem} {b : BlockId} (e : m'.blocks b = m.blocks b) (n : Nat) (sg : Bool) (al : Nat) :
    cellVal m' b n sg al = cellVal m b n sg al := by
  simp only [cellVal, e]

theorem ptrCellAt_of_blocks {m m' : Mem} {b : BlockId} (e : m'.blocks b = m.blocks b) (off al : Nat) :
    ptrCellAt m' b off al = ptrCellAt m b off al := by
  simp only [ptrCellAt, e]

/-- **`tbl`'s block `btbl` holds the pointer to `sq`'s block `bsq`**, live,
an object of at least 8 bytes. -/
def TblAt (m : Mem) (btbl bsq : BlockId) : Prop :=
  ∃ blk, m.blocks btbl = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ 8 ≤ blk.size ∧
    ptrCellAt m btbl 0 8 = some (.blk bsq 0 .whole)

theorem TblAt.of_blocks {m m' : Mem} {btbl bsq : BlockId} (h : TblAt m btbl bsq) (e : m'.blocks btbl = m.blocks btbl) :
    TblAt m' btbl bsq := by
  obtain ⟨blk, hb, h1, h2, h3, h4⟩ := h
  exact ⟨blk, e.trans hb, h1, h2, h3, (ptrCellAt_of_blocks e _ _).trans h4⟩

/-! ### Function pointers, locals, frames -/

theorem pv_tblF {L : Linked} {A : Act} {M : Mem} {btbl bsq : BlockId} (hT : L.target = Target.x86_64_linux)
    (hu : L.units[A.unit]? = some program) (hc : L.comps A.unit = program.composites)
    (hr : L.resolve A.unit "tbl" = some btbl) (h : TblAt M btbl bsq) (l : List SrcPos) :
    ptrVal ⟨L, A⟩ M (tblF l) = some (.blk bsq 0 .whole) := by
  obtain ⟨blk, hb, hal, hob, hsz, hp⟩ := h
  have hmb : memberOf (L.comps A.unit) 1 0 = some (program.composites[1]!.members[0]!) := by
    rw [hc]; rfl
  have hcs : compSize (L.comps A.unit) 1 = some 8 := by rw [hc]; rfl
  have hm := memberPtr_blk (X := ⟨L, A⟩) (m := M) (off := 0) hmb hcs
    (by rw [show program.composites[1]!.members[0]!.offset = 0 from rfl]; omega) hb hal hob (by simpa using hsz)
  have hacc : accessOf L.target (L.enums A.unit) tPF = some (.fnPtr, 8) := by rw [hT]; rfl
  have hv : volFree ⟨L, A⟩ (.mk (.member (.mk (.var (.global "tbl" none)) tOps .lvalue l[0]!) 1 0) tPF .lvalue l[1]!) =
      true := by
    simp only [volFree, namedObj, hu, hc]; rfl
  have hoff : program.composites[1]!.members[0]!.offset = 0 := rfl
  have hpt : ptrTy tPF = true := rfl
  simp only [ptrVal, hpt, hv, Bool.and_self, ↓reduceIte, locVal, refBlock, hr, Option.map_some, hm, hacc, hoff]
  simpa using hp

/-- The locals and parameters of the four functions: `int` objects. -/
theorem lv_int {A : Act} {s x : String} (hA : A.body = bodyOf s)
    (h : (s = "both" ∧ (x = "a" ∨ x = "s" ∨ x = "t")) ∨ (s = "sum" ∧ (x = "n" ∨ x = "r"))) :
    ∃ lv, A.localVar x = some lv ∧ IntVar Target.x86_64_linux lv 4 true := by
  unfold Act.localVar; rw [hA]
  rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    exact ⟨_, rfl, IntVar.x86 rfl rfl (by simp [x86Ints])⟩

theorem declVol_of_int {L : Linked} {A : Act} {x : String} {lv : LocalVar} {T : Target} (hlv : A.localVar x = some lv)
    (hi : IntVar T lv 4 true) : VerifiedCC.Logic.declVol ⟨L, A⟩ (.local x) = false := by
  simp [VerifiedCC.Logic.declVol, hlv, hi.not_vol]


theorem cellAt_of_blocks {m m' : Mem} {b : BlockId} {n al : Nat} (h : CellAt m b n al) (e : m'.blocks b = m.blocks b) :
    CellAt m' b n al := by
  obtain ⟨blk, hb, hok⟩ := h; exact ⟨blk, e.trans hb, hok⟩

theorem fnBlock_of_blocks {m m' : Mem} {b : BlockId} {u : Nat} {s : String} (h : FnBlock m b u s)
    (e : m'.blocks b = m.blocks b) : FnBlock m' b u s := by
  obtain ⟨blk, hb, h⟩ := h; exact ⟨blk, e.trans hb, h⟩

/-- A block pushed and kept since is private. -/
theorem unshared_of_pushed {m E M : Mem} {k : Nat} (hp : Pushed m E k) {b : BlockId} (h1 : m.next ≤ b)
    (h2 : b < m.next + k) (e : M.blocks b = E.blocks b) : ∀ blk, M.blocks b = some blk → blk.shared = false := by
  intro blk hb
  obtain ⟨blk', h', hsh, -⟩ := hp.new b h1 h2
  rw [e, h'] at hb; cases hb; exact hsh


/-! ### Comparisons and constants -/

theorem pv_cI {X : Ctx} {M : Mem} (k : Int) (l : SrcPos) : pureVal X M (cI k l) = some k := by
  simp [pureVal]

theorem pv_cmpI {X : Ctx} {M : Mem} {o : CmpOp} {e₁ e₂ : Ast.Expr} {x y : Int} (h₁ : pureVal X M e₁ = some x)
    (h₂ : pureVal X M e₂ = some y) (ht₁ : e₁.ty = tI) (ht₂ : e₂.ty = tI) (l : SrcPos) :
    pureVal X M (.mk (.cmp o (.signed 32) e₁ e₂ false) tI .rvalue l) = some (if cmpNum o x y then 1 else 0) := by
  simp only [pureVal, ht₁, ht₂, h₁, h₂]
  simp (config := { decide := true }) only [intTy, cmpIsInt, QualType.ty, QualType.quals, ↓reduceIte, Bool.and_self]

end VerifiedCC.Logic.VCG.Examples.CallEx
