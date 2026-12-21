/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Words.Start
import TrackerTheorems.Logic.CallN
import TrackerTheorems.Logic.CastCall

/-!
# The parts of the definitions

The definitions of `bytes_of`, `checksum` and `main` in the frozen AST
(`program`), and their parts, named, with their shapes, proved by
evaluation:

    static const unsigned char *bytes_of(const unsigned *w) { return (const unsigned char *)w; }

    static unsigned checksum(const unsigned *data, int n) {
      unsigned s = 0;
      int i;
      for (i = 0; i < n; i++) {
        const unsigned char *b = bytes_of(&data[i]);
        const unsigned *w = (const unsigned *)b;
        s = (s << 5 | s >> 27) ^ *w;
      }
      return s;
    }

    int main(void) {
      unsigned data[8];
      unsigned s;
      int i;
      for (i = 0; i < 8; i++)
        data[i] = 0x9e3779b9u * (unsigned)(i + 1);
      s = checksum(data, 8);
      for (i = 28; i >= 0; i -= 4)
        putchar(hex[(s >> i) & 15u]);
      putchar('\n');
      return 0;
    }

(the frontend gives each `for`'s first clause as a statement before it,
in a block, and ends `main`'s block with the `return 0;` it adds after
the last statement, C17 5.1.2.2.3p1, unreached).
-/

namespace TrackerTheorems.Words

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### Types -/

/-- `unsigned`. -/
abbrev tU : QualType := .mk (.int .uint) {} none
/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `const unsigned`. -/
abbrev tcU : QualType := .mk (.int .uint) { const := true } none
/-- `const unsigned *`. -/
abbrev tPcU : QualType := .mk (.pointer tcU) {} none
/-- `const unsigned char`. -/
abbrev tcUC : QualType := .mk (.int .uchar) { const := true } none
/-- `const unsigned char *`. -/
abbrev tPcUC : QualType := .mk (.pointer tcUC) {} none
/-- `unsigned *`. -/
abbrev tPU : QualType := .mk (.pointer tU) {} none
/-- `unsigned[8]`, `data`'s type. -/
abbrev tData : QualType := .mk (.array tU (.fixed 8)) {} none

/-- `bytes_of`'s type, `const unsigned char *(const unsigned *)`. -/
abbrev boFty : FunType := .mk tPcUC [tPcU] false true
/-- `checksum`'s type, `unsigned (const unsigned *, int)`. -/
abbrev ckFty : FunType := .mk tU [tPcU, tI] false true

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

/-- **`bytes_of`'s body**: `{ return (const unsigned char *)w; }`. -/
theorem boBody_body : ∃ l₁ l₂ l₃ f₁ f₂, boBody.body = .block #[] #[castRetS "w" tPcU tPcUC l₁ l₂ l₃ f₁ f₂] :=
  ⟨_, _, _, _, _, rfl⟩

/-- `bytes_of`'s parameter, `w`. -/
theorem boBody_param : ∃ p₁, boBody.params.toList = [p₁] ∧ PtrParam Target.x86_64_linux p₁ ∧ p₁.var.name = "w" ∧
    p₁.incoming.ty.nonAtomic = tPcU.ty :=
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

/-- `&data[i]`: the frontend's `&*(data + i)`. -/
abbrev elemP (l : List SrcPos) : Expr :=
  .mk (.addrOf (.mk (.deref (.mk (.ptrAdd (rdV "data" tPcU l[0]! l[1]!) (rdV "i" tI l[2]! l[3]!) 4 false) tPcU
    .rvalue l[4]!) true) tcU .lvalue l[5]!)) tPcU .rvalue l[6]!

/-- `bytes_of(&data[i])`. -/
abbrev callBo (bT bP : QualType) (l : List SrcPos) : Expr :=
  callNE (.global "bytes_of" none) bT l[7]! bP l[8]! #[elemP l] boFty false tPcUC .rvalue l[9]!

/-- `(const unsigned *)b`. -/
abbrev castB (l : List SrcPos) (f₁ f₂ : Bool) : Expr :=
  .mk (.conv .pointerToPointer (rdV "b" tPcUC l[0]! l[1]!) f₁ f₂ []) tPcU .rvalue l[2]!

/-- An `unsigned` operation. -/
abbrev opU (o : ArithOp) (a b : Expr) (l : SrcPos) : Expr := .mk (.arith o (.unsigned 32) a b false) tU .rvalue l

/-- The `int` constant `v`, for `v` in `int`'s range (`-2 ^ 31 ≤ v < 2 ^ 31` on
this target), the range of the AST nodes the frontend gives an `int`
constant (C17 6.4.4.1p5). -/
abbrev cI (v : Int) (l : SrcPos) : Expr := .mk (.intConst v) tI .rvalue l

/-- `*w`, read. -/
abbrev starW (l : List SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.deref (rdV "w" tPcU l[0]! l[1]!) false) tcU .lvalue l[2]!) false false []) tU .rvalue l[3]!

/-- `(s << 5 | s >> 27) ^ *w`. -/
abbrev stepE (l lw : List SrcPos) : Expr :=
  opU .bitXor (opU .bitOr (opU .shl (rdV "s" tU l[0]! l[1]!) (cI 5 l[2]!) l[3]!)
    (opU .shr (rdV "s" tU l[4]! l[5]!) (cI 27 l[6]!) l[7]!) l[8]!) (starW lw) l[9]!

/-- The loop's body. -/
abbrev ckLoopBody (bT bP : QualType) (lb lw lx lxw : List SrcPos) (f₁ f₂ : Bool) (a c : SrcPos) : Stmt :=
  .block #["b", "w"] #[.init "b" #[.store #[] (callBo bT bP lb)], .init "w" #[.store #[] (castB lw f₁ f₂)],
    .expr (.mk (.assign (lvV "s" tU a) (stepE lx lxw)) tU .rvalue c)]

/-- `checksum`'s loop. -/
abbrev ckLoop (lc li : List SrcPos) (bT bP : QualType) (lb lw lx lxw : List SrcPos) (f₁ f₂ : Bool) (a c : SrcPos) :
    Stmt :=
  .for (some (ltI (rdV "n" tI lc[3]! lc[4]!) lc)) (some (incI li)) (ckLoopBody bT bP lb lw lx lxw f₁ f₂ a c) .expr

/-- **`checksum`'s body**: a block declaring `s` and `i`, `s = 0`, the
loop, its first clause `i = 0` a statement before it in a block, and the
return of `s`. -/
theorem ckBody_body : ∃ (l₀ l₁ : SrcPos) (lz lc li : List SrcPos) (bT bP : QualType) (lb lw lx lxw : List SrcPos)
    (f₁ f₂ : Bool) (a c r₁ r₂ : SrcPos),
    ckBody.body = .block #["s", "i"] #[
      .init "s" #[.store #[] (.mk (.conv .assign (cI 0 l₀) false false []) tU .rvalue l₁)],
      .init "i" #[],
      .block #[] #[setI 0 lz, ckLoop lc li bT bP lb lw lx lxw f₁ f₂ a c],
      .ret (some (rdV "s" tU r₁ r₂))] :=
  ⟨_, _, [_, _, _], [_, _, _, _, _], [_, _], _, _, [_, _, _, _, _, _, _, _, _, _], [_, _, _],
    [_, _, _, _, _, _, _, _, _, _], [_, _, _, _], _, _, _, _, _, _, rfl⟩

/-- `checksum`'s parameters. -/
theorem ckBody_params : ∃ p₁ p₂, ckBody.params.toList = [p₁, p₂] ∧ PtrParam Target.x86_64_linux p₁ ∧
    IntParam Target.x86_64_linux p₂ 4 true :=
  ⟨_, _, rfl, PtrParam.x86 rfl rfl (by intro _ _ _ h; cases h) rfl, IntParam.x86 rfl rfl rfl (by simp [x86Ints])⟩

theorem ckBody_names : ckBody.params.toList.map (·.var.name) = ["data", "n"] := by rfl

theorem ckBody_incoming : ckBody.params.toList.map (·.incoming.ty.nonAtomic) = [tPcU.ty, .int .int] := by rfl

/-! ### `main` -/

/-- `data[i] = 0x9e3779b9u * (unsigned)(i + 1)`, the fill loop's body. -/
abbrev fillS (l : List SrcPos) : Stmt :=
  .expr (.mk (.assign
    (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (lvV "data" tData l[0]!) false false []) tPU .rvalue l[1]!)
      (rdV "i" tI l[2]! l[3]!) 4 false) tPU .rvalue l[4]!) true) tU .lvalue l[5]!)
    (opU .mul (.mk (.intConst 2654435769) tU .rvalue l[6]!)
      (.mk (.conv .cast (.mk (.arith .add (.signed 32) (rdV "i" tI l[7]! l[8]!) (cI 1 l[9]!) false) tI .rvalue l[10]!)
        true false []) tU .rvalue l[11]!) l[12]!)) tU .rvalue l[13]!)

/-- The fill loop. -/
abbrev fillLoop (lc li lf : List SrcPos) : Stmt :=
  .for (some (ltI (cI 8 lc[3]!) lc)) (some (incI li)) (fillS lf) .expr

/-- `data`, decayed and converted to `const unsigned *`: `checksum`'s
first argument. -/
abbrev dataArg (l : List SrcPos) : Expr :=
  .mk (.conv .pointerToPointer (.mk (.conv .arrayDecay (lvV "data" tData l[0]!) false false []) tPU .rvalue l[1]!)
    false false []) tPcU .rvalue l[2]!

/-- `checksum(data, 8)`. -/
abbrev callCk (cT cP : QualType) (l : List SrcPos) : Expr :=
  callNE (.global "checksum" none) cT l[3]! cP l[4]! #[dataArg l, cI 8 l[5]!] ckFty false tU .rvalue l[6]!

/-- **`main`'s body**: a block declaring `data`, `s` and `i`, the fill
loop (its first clause before it, in a block), `s = checksum(data, 8)`,
the hexadecimal loop (likewise), `putchar('\n')`, and `return 0;`
twice. -/
theorem mainBody_body : ∃ (lz lc li lf : List SrcPos) (cT cP : QualType) (lk : List SrcPos) (a c : SrcPos)
    (lz' lc' ls ld : List SrcPos) (gnT gT : QualType) (d e f : SrcPos) (nT nP : QualType) (n₁ n₂ n₃ n₄ r₁ r₂ : SrcPos),
    mainBody.body = .block #["data", "s", "i"] #[.init "data" #[], .init "s" #[], .init "i" #[],
      .block #[] #[setI 0 lz, fillLoop lc li lf],
      .expr (.mk (.assign (lvV "s" tU a) (callCk cT cP lk)) tU .rvalue c),
      .block #[] #[setI 28 lz', hxLoop "s" "i" gnT gT lc' ls ld d e f],
      .expr (call1E (.global "putchar" none) nT n₁ nP n₂ (cI 10 n₃) hxPcFty false tI .rvalue n₄),
      .ret (some (cI 0 r₁)), .ret (some (cI 0 r₂))] :=
  ⟨[_, _, _], [_, _, _, _], [_, _], [_, _, _, _, _, _, _, _, _, _, _, _, _, _], _, _, [_, _, _, _, _, _, _], _, _,
    [_, _, _], [_, _, _, _], [_, _, _], [_, _, _, _, _, _, _, _, _, _, _, _, _], _, _, _, _, _, _, _, _, _, _, _, _,
    _, rfl⟩

theorem mainBody_params : mainBody.params.toList = [] := by rfl
theorem mainBody_vol : hasVolParam mainBody = false := by rfl

end TrackerTheorems.Words
