/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Records.Start
import TrackerTheorems.Logic.CallN
import TrackerTheorems.Logic.CastCall

/-!
# The parts of the definitions

The definitions of `bytes_of`, `checksum` and `main` in the frozen AST
(`program`), and their parts, named, with their shapes, proved by
evaluation:

    struct rec { unsigned key; unsigned val; };

    static const unsigned char *bytes_of(const struct rec *r) { return (const unsigned char *)r; }

    static unsigned checksum(const struct rec *recs, int n) {
      unsigned s = 0;
      int i;
      for (i = 0; i < n; i++) {
        const unsigned char *b = bytes_of(&recs[i]);
        const struct rec *r = (const struct rec *)b;
        s = (s << 7 | s >> 25) ^ (r->key * 31u + r->val);
      }
      return s;
    }

    int main(void) {
      struct rec recs[6] = {0};
      unsigned s;
      int i;
      for (i = 0; i < 6; i++) {
        recs[i].key = 0x9e3779b9u * (unsigned)(i + 1);
        recs[i].val = 0x85ebca6bu ^ (unsigned)i;
      }
      s = checksum(recs, 6);
      for (i = 28; i >= 0; i -= 4)
        putchar(hex[(s >> i) & 15u]);
      putchar('\n');
      return 0;
    }

(the frontend gives each `for`'s first clause as a statement before it,
in a block, `struct rec` as the unit's composite 10, `r->key` as
`(*r).key`, `recs`'s initialiser as a store of `0` into `recs[0].key`
(reached by brace elision, C17 6.7.9p20) and zero steps for
`recs[0].val` and `recs[1]` to `recs[5]` (6.7.9p10, p21), and ends `main`'s block with the `return 0;` it adds
after the last statement, C17 5.1.2.2.3p1, unreached).
-/

namespace TrackerTheorems.Records

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### Types -/

/-- `unsigned`. -/
abbrev tU : QualType := .mk (.int .uint) {} none
/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `const unsigned`. -/
abbrev tcU : QualType := .mk (.int .uint) { const := true } none
/-- `struct rec`, the unit's composite 10. -/
abbrev tR : QualType := .mk (.composite 10) {} none
/-- `const struct rec`. -/
abbrev tcR : QualType := .mk (.composite 10) { const := true } none
/-- `const struct rec *`. -/
abbrev tPcR : QualType := .mk (.pointer tcR) {} none
/-- `struct rec *`. -/
abbrev tPR : QualType := .mk (.pointer tR) {} none
/-- `const unsigned char`. -/
abbrev tcUC : QualType := .mk (.int .uchar) { const := true } none
/-- `const unsigned char *`. -/
abbrev tPcUC : QualType := .mk (.pointer tcUC) {} none
/-- `struct rec[6]`, `recs`'s type. -/
abbrev tRecs : QualType := .mk (.array tR (.fixed 6)) {} none

/-- `bytes_of`'s type, `const unsigned char *(const struct rec *)`. -/
abbrev boFty : FunType := .mk tPcUC [tPcR] false true
/-- `checksum`'s type, `unsigned (const struct rec *, int)`. -/
abbrev ckFty : FunType := .mk tU [tPcR, tI] false true

/-! ### The definitions -/

/-- `bytes_of`'s declaration. -/
def boDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "bytes_of")).get!
/-- `bytes_of`'s body. -/
def boBody : FunctionBody := boDecl.body.get!
/-- `checksum`'s declaration. -/
def ckDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "checksum")).get!
/-- `checksum`'s body. -/
def ckBody : FunctionBody := ckDecl.body.get!
/-- `main`'s declaration. -/
def mainDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "main")).get!
/-- `main`'s body. -/
def mainBody : FunctionBody := mainDecl.body.get!

theorem find_main : program.functions.toList.find? (·.symbol == "main") = some mainDecl := by rfl
theorem mainDecl_body : mainDecl.body = some mainBody := by rfl
theorem boDecl_type : boDecl.type = boFty := by rfl
theorem ckDecl_type : ckDecl.type = ckFty := by rfl
theorem ckDecl_variadic : ckDecl.type.variadic = false := by rfl
theorem boBody_hasVolParam : hasVolParam boBody = false := by rfl
theorem ckBody_hasVolParam : hasVolParam ckBody = false := by rfl

theorem boDecl_noreturn (L : Linked) : ¬ L.NoreturnFn boDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show boDecl.noreturn = false by rfl, show boDecl.linkage = .internal by rfl] at h

theorem ckDecl_noreturn (L : Linked) : ¬ L.NoreturnFn ckDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show ckDecl.noreturn = false by rfl, show ckDecl.linkage = .internal by rfl] at h

/-! ### `bytes_of` -/

/-- **`bytes_of`'s body**: `{ return (const unsigned char *)r; }`. -/
theorem boBody_body : ∃ l₁ l₂ l₃ f₁ f₂, boBody.body = .block #[] #[castRetS "r" tPcR tPcUC l₁ l₂ l₃ f₁ f₂] :=
  ⟨_, _, _, _, _, rfl⟩

/-- `bytes_of`'s parameter, `r`. -/
theorem boBody_param : ∃ p₁, boBody.params.toList = [p₁] ∧ PtrParam Target.x86_64_linux p₁ ∧ p₁.var.name = "r" ∧
    p₁.incoming.ty.nonAtomic = tPcR.ty :=
  ⟨_, rfl, PtrParam.x86 rfl rfl (by intro _ _ _ h; cases h) rfl, rfl, rfl⟩

/-! ### `checksum` -/

/-- The rvalue of the local `x` of type `t`. -/
abbrev rdV (x : String) (t : QualType) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) false false []) t .rvalue l₂

/-- The local `x` of type `t`, an lvalue. -/
abbrev lvV (x : String) (t : QualType) (l : SrcPos) : Expr := .mk (.var (.local x)) t .lvalue l

/-- `i = v;`. -/
abbrev setI (v : Int) (l : List SrcPos) : Stmt :=
  .expr (.mk (.assign (lvV "i" tI l[0]!) (.mk (.intConst v) tI .rvalue l[1]!)) tI .rvalue l[2]!)

/-- `i++`. -/
abbrev incI (l : List SrcPos) : Expr :=
  .mk (.incDec false true (lvV "i" tI l[0]!) (.signed 32) tI false) tI .rvalue l[1]!

/-- `i < e`. -/
abbrev ltI (e : Expr) (l : List SrcPos) : Expr :=
  .mk (.cmp .lt (.signed 32) (rdV "i" tI l[0]! l[1]!) e false) tI .rvalue l[2]!

/-- `&recs[i]`: the frontend's `&*(recs + i)`. -/
abbrev elemP (l : List SrcPos) : Expr :=
  .mk (.addrOf (.mk (.deref (.mk (.ptrAdd (rdV "recs" tPcR l[0]! l[1]!) (rdV "i" tI l[2]! l[3]!) 8 false) tPcR
    .rvalue l[4]!) true) tcR .lvalue l[5]!)) tPcR .rvalue l[6]!

/-- `bytes_of(&recs[i])`. -/
abbrev callBo (bT bP : QualType) (l : List SrcPos) : Expr :=
  callNE (.global "bytes_of" none) bT l[7]! bP l[8]! #[elemP l] boFty false tPcUC .rvalue l[9]!

/-- `(const struct rec *)b`. -/
abbrev castB (l : List SrcPos) (f₁ f₂ : Bool) : Expr :=
  .mk (.conv .pointerToPointer (rdV "b" tPcUC l[0]! l[1]!) f₁ f₂ []) tPcR .rvalue l[2]!

/-- An `unsigned` operation. -/
abbrev opU (o : ArithOp) (a b : Expr) (l : SrcPos) : Expr := .mk (.arith o (.unsigned 32) a b false) tU .rvalue l

/-- The `int` constant `v`, for `v` in `int`'s range (`-2 ^ 31 ≤ v < 2 ^ 31` on
this target), the range of the AST nodes the frontend gives an `int`
constant (C17 6.4.4.1p5). -/
abbrev cI (v : Int) (l : SrcPos) : Expr := .mk (.intConst v) tI .rvalue l

/-- The `unsigned` constant `v`, for `0 ≤ v < 2 ^ 32` on this target. -/
abbrev cU (v : Int) (l : SrcPos) : Expr := .mk (.intConst v) tU .rvalue l

/-- `r->j`, member `j` of `*r`, read. -/
abbrev rMem (j : Nat) (l : List SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.member (.mk (.deref (rdV "r" tPcR l[0]! l[1]!) false) tcR .lvalue l[2]!) 10 j) tcU
    .lvalue l[3]!) false false []) tU .rvalue l[4]!

/-- `(s << 7 | s >> 25) ^ (r->key * 31u + r->val)`. -/
abbrev stepE (l lk lv : List SrcPos) : Expr :=
  opU .bitXor (opU .bitOr (opU .shl (rdV "s" tU l[0]! l[1]!) (cI 7 l[2]!) l[3]!)
    (opU .shr (rdV "s" tU l[4]! l[5]!) (cI 25 l[6]!) l[7]!) l[8]!)
    (opU .add (opU .mul (rMem 0 lk) (cU 31 l[9]!) l[10]!) (rMem 1 lv) l[11]!) l[12]!

/-- The loop's body. -/
abbrev ckLoopBody (bT bP : QualType) (lb lw lx lk lv : List SrcPos) (f₁ f₂ : Bool) (a c : SrcPos) : Stmt :=
  .block #["b", "r"] #[.init "b" #[.store #[] (callBo bT bP lb)], .init "r" #[.store #[] (castB lw f₁ f₂)],
    .expr (.mk (.assign (lvV "s" tU a) (stepE lx lk lv)) tU .rvalue c)]

/-- `checksum`'s loop. -/
abbrev ckLoop (lc li : List SrcPos) (bT bP : QualType) (lb lw lx lk lv : List SrcPos) (f₁ f₂ : Bool)
    (a c : SrcPos) : Stmt :=
  .for (some (ltI (rdV "n" tI lc[3]! lc[4]!) lc)) (some (incI li)) (ckLoopBody bT bP lb lw lx lk lv f₁ f₂ a c) .expr

/-- **`checksum`'s body**: a block declaring `s` and `i`, `s = 0`, the
loop, its first clause `i = 0` a statement before it in a block, and the
return of `s`. -/
theorem ckBody_body : ∃ (l₀ l₁ : SrcPos) (lz lc li : List SrcPos) (bT bP : QualType) (lb lw lx lk lv : List SrcPos)
    (f₁ f₂ : Bool) (a c r₁ r₂ : SrcPos),
    ckBody.body = .block #["s", "i"] #[
      .init "s" #[.store #[] (.mk (.conv .assign (cI 0 l₀) false false []) tU .rvalue l₁)],
      .init "i" #[],
      .block #[] #[setI 0 lz, ckLoop lc li bT bP lb lw lx lk lv f₁ f₂ a c],
      .ret (some (rdV "s" tU r₁ r₂))] :=
  ⟨_, _, [_, _, _], [_, _, _, _, _], [_, _], _, _, [_, _, _, _, _, _, _, _, _, _], [_, _, _],
    [_, _, _, _, _, _, _, _, _, _, _, _, _], [_, _, _, _, _], [_, _, _, _, _], _, _, _, _, _, _, rfl⟩

/-- `checksum`'s parameters. -/
theorem ckBody_params : ∃ p₁ p₂, ckBody.params.toList = [p₁, p₂] ∧ PtrParam Target.x86_64_linux p₁ ∧
    IntParam Target.x86_64_linux p₂ 4 true :=
  ⟨_, _, rfl, PtrParam.x86 rfl rfl (by intro _ _ _ h; cases h) rfl, IntParam.x86 rfl rfl rfl (by simp [x86Ints])⟩

theorem ckBody_names : ckBody.params.toList.map (·.var.name) = ["recs", "n"] := by rfl

theorem ckBody_incoming : ckBody.params.toList.map (·.incoming.ty.nonAtomic) = [tPcR.ty, .int .int] := by rfl

/-! ### `main` -/

/-- `recs[i]`: the frontend's `*(recs + i)`, `recs` decayed. -/
abbrev elemR (l : List SrcPos) : Expr :=
  .mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (lvV "recs" tRecs l[0]!) false false []) tPR .rvalue l[1]!)
    (rdV "i" tI l[2]! l[3]!) 8 false) tPR .rvalue l[4]!) true) tR .lvalue l[5]!

/-- `recs[i].j`, an lvalue. -/
abbrev elemM (j : Nat) (l : List SrcPos) : Expr := .mk (.member (elemR l) 10 j) tU .lvalue l[6]!

/-- `0x9e3779b9u * (unsigned)(i + 1)`. -/
abbrev keyE (l : List SrcPos) : Expr :=
  opU .mul (cU 2654435769 l[0]!)
    (.mk (.conv .cast (.mk (.arith .add (.signed 32) (rdV "i" tI l[1]! l[2]!) (cI 1 l[3]!) false) tI .rvalue l[4]!)
      true false []) tU .rvalue l[5]!) l[6]!

/-- `0x85ebca6bu ^ (unsigned)i`. -/
abbrev valE (l : List SrcPos) : Expr :=
  opU .bitXor (cU 2246822507 l[0]!) (.mk (.conv .cast (rdV "i" tI l[1]! l[2]!) true false []) tU .rvalue l[3]!) l[4]!

/-- `recs[i].j = e;`. -/
abbrev setM (j : Nat) (e : Expr) (l : List SrcPos) (c : SrcPos) : Stmt :=
  .expr (.mk (.assign (elemM j l) e) tU .rvalue c)

/-- The fill loop's body. -/
abbrev fillS (lk lke lv lve : List SrcPos) (c₁ c₂ : SrcPos) : Stmt :=
  .block #[] #[setM 0 (keyE lke) lk c₁, setM 1 (valE lve) lv c₂]

/-- The fill loop. -/
abbrev fillLoop (lc li lk lke lv lve : List SrcPos) (c₁ c₂ : SrcPos) : Stmt :=
  .for (some (ltI (cI 6 lc[3]!) lc)) (some (incI li)) (fillS lk lke lv lve c₁ c₂) .expr

/-- `recs`, decayed and converted to `const struct rec *`: `checksum`'s
first argument. -/
abbrev recsArg (l : List SrcPos) : Expr :=
  .mk (.conv .pointerToPointer (.mk (.conv .arrayDecay (lvV "recs" tRecs l[0]!) false false []) tPR .rvalue l[1]!)
    false false []) tPcR .rvalue l[2]!

/-- `checksum(recs, 6)`. -/
abbrev callCk (cT cP : QualType) (l : List SrcPos) : Expr :=
  callNE (.global "checksum" none) cT l[3]! cP l[4]! #[recsArg l, cI 6 l[5]!] ckFty false tU .rvalue l[6]!

/-- `0` converted to `unsigned` by assignment. -/
abbrev zeroU (l₀ l₁ : SrcPos) : Expr := .mk (.conv .assign (cI 0 l₀) false false []) tU .rvalue l₁

/-- `recs`'s initialisation steps, `= {0}`: a store of `0` into
`recs[0].key`, zero steps for `recs[0].val` and `recs[1]` to `recs[5]`. -/
abbrev recsSteps (l₀ l₁ : SrcPos) : Array InitStep :=
  #[.store #[.element 0, .member 10 0] (zeroU l₀ l₁), .zero #[.element 0, .member 10 1], .zero #[.element 1],
    .zero #[.element 2], .zero #[.element 3], .zero #[.element 4], .zero #[.element 5]]

/-- **`main`'s body**: a block declaring `recs`, `s` and `i`, the fill
loop (its first clause before it, in a block), `s = checksum(recs, 6)`,
the hexadecimal loop (likewise), `putchar('\n')`, and `return 0;`
twice. -/
theorem mainBody_body : ∃ (l₀ l₁ : SrcPos) (lz lc li lk lke lv lve : List SrcPos) (c₁ c₂ : SrcPos)
    (cT cP : QualType) (lck : List SrcPos) (a c : SrcPos)
    (lz' lc' ls ld : List SrcPos) (gnT gT : QualType) (d e f : SrcPos) (nT nP : QualType) (n₁ n₂ n₃ n₄ r₁ r₂ : SrcPos),
    mainBody.body = .block #["recs", "s", "i"] #[.init "recs" (recsSteps l₀ l₁), .init "s" #[], .init "i" #[],
      .block #[] #[setI 0 lz, fillLoop lc li lk lke lv lve c₁ c₂],
      .expr (.mk (.assign (lvV "s" tU a) (callCk cT cP lck)) tU .rvalue c),
      .block #[] #[setI 28 lz', hxLoop "s" "i" gnT gT lc' ls ld d e f],
      .expr (call1E (.global "putchar" none) nT n₁ nP n₂ (cI 10 n₃) hxPcFty false tI .rvalue n₄),
      .ret (some (cI 0 r₁)), .ret (some (cI 0 r₂))] :=
  ⟨_, _, [_, _, _], [_, _, _, _], [_, _], [_, _, _, _, _, _, _], [_, _, _, _, _, _, _], [_, _, _, _, _, _, _],
    [_, _, _, _, _], _, _, _, _, [_, _, _, _, _, _, _], _, _,
    [_, _, _], [_, _, _, _], [_, _, _], [_, _, _, _, _, _, _, _, _, _, _, _, _], _, _, _, _, _, _, _, _, _, _, _, _,
    _, rfl⟩

theorem mainBody_params : mainBody.params.toList = [] := by rfl
theorem mainBody_vol : hasVolParam mainBody = false := by rfl

end TrackerTheorems.Records
