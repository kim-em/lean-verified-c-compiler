/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Bytes.Program
import TrackerTheorems.Logic.Call1
import TrackerTheorems.Logic.CallN
import TrackerTheorems.Logic.HexLoop

/-!
# The parts of the definitions

The definitions of `fnv1a`, `print_hex` and `main` in the frozen AST
(`program`), and their parts, named, with their shapes, proved by
evaluation:

    static unsigned fnv1a(unsigned long key) {
      unsigned h = 2166136261u;
      int i;
      for (i = 0; i < 8; i++) {
        h ^= ((const unsigned char *)&key)[i];
        h *= 16777619u;
      }
      return h;
    }

    static void print_hex(unsigned v) {
      int k;
      for (k = 28; k >= 0; k -= 4)
        putchar(hex[(v >> k) & 15u]);
    }

    int main(void) {
      unsigned acc = 0;
      unsigned long k;
      for (k = 0; k < 8; k++) {
        print_hex(fnv1a(k));
        putchar(k == 7 ? '\n' : ' ');
      }
      for (k = 0; k < 200000; k++)
        acc ^= fnv1a(k * 2654435761UL);
      print_hex(acc);
      putchar('\n');
      return 0;
    }

(the frontend gives each `for`'s first clause as a statement before it,
in a block, and ends `main`'s block with the `return 0;` it adds after
the last statement, C17 5.1.2.2.3p1, unreached). `h ^= b` converts the
byte `b` by the integer promotions to `int`, then by the usual
arithmetic conversions to `unsigned` (C17 6.3.1.1p2, 6.3.1.8p1).
-/

namespace TrackerTheorems.Bytes

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### Types -/

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `unsigned`. -/
abbrev tU : QualType := .mk (.int .uint) {} none
/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) {} none
/-- `unsigned long *`. -/
abbrev tPUL : QualType := .mk (.pointer tUL) {} none
/-- `unsigned char`. -/
abbrev tUC : QualType := .mk (.int .uchar) {} none
/-- `const unsigned char`. -/
abbrev tcUC : QualType := .mk (.int .uchar) { const := true } none
/-- `const unsigned char *`. -/
abbrev tPcUC : QualType := .mk (.pointer tcUC) {} none
/-- `void`. -/
abbrev tVoid : QualType := .mk .void {} none

/-- `fnv1a`'s type, `unsigned (unsigned long)`. -/
abbrev fnvFty : FunType := .mk tU [tUL] false true
/-- `print_hex`'s type, `void (unsigned)`. -/
abbrev phFty : FunType := .mk tVoid [tU] false true
/-- `putchar`'s type. -/
abbrev pcFty : FunType := hxPcFty

/-! ### The definitions -/

/-- `fnv1a`'s declaration. -/
def fnDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "fnv1a")).get!
/-- `fnv1a`'s body. -/
def fnBody : FunctionBody := fnDecl.body.get!
/-- `print_hex`'s declaration. -/
def phDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "print_hex")).get!
/-- `print_hex`'s body. -/
def phBody : FunctionBody := phDecl.body.get!
/-- `main`'s declaration. -/
def mainDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "main")).get!
/-- `main`'s body. -/
def mainBody : FunctionBody := mainDecl.body.get!

theorem find_main : program.functions.toList.find? (·.symbol == "main") = some mainDecl := by rfl
theorem mainDecl_body : mainDecl.body = some mainBody := by rfl
theorem fnDecl_type : fnDecl.type = fnvFty := by rfl
theorem phDecl_type : phDecl.type = phFty := by rfl
theorem fnDecl_variadic : fnDecl.type.variadic = false := by rfl
theorem phDecl_variadic : phDecl.type.variadic = false := by rfl
theorem fnBody_hasVolParam : hasVolParam fnBody = false := by rfl
theorem phBody_hasVolParam : hasVolParam phBody = false := by rfl
theorem fnBody_knr : fnBody.knr = false := by rfl
theorem phBody_knr : phBody.knr = false := by rfl

theorem fnDecl_noreturn (L : Linked) : ¬ L.NoreturnFn fnDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show fnDecl.noreturn = false by rfl, show fnDecl.linkage = .internal by rfl] at h

theorem phDecl_noreturn (L : Linked) : ¬ L.NoreturnFn phDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show phDecl.noreturn = false by rfl, show phDecl.linkage = .internal by rfl] at h

/-! ### Expressions -/

/-- The local `x` of type `t`, an lvalue. -/
abbrev lvV (x : String) (t : QualType) (l : SrcPos) : Expr := .mk (.var (.local x)) t .lvalue l

/-- The rvalue of the local `x` of type `t`. -/
abbrev rdV (x : String) (t : QualType) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (lvV x t l₁) false false []) t .rvalue l₂

/-- The `int` constant `v`. -/
abbrev cI (v : Int) (l : SrcPos) : Expr := .mk (.intConst v) tI .rvalue l

/-- The `unsigned` constant `v`. -/
abbrev cU (v : Int) (l : SrcPos) : Expr := .mk (.intConst v) tU .rvalue l

/-- The `int` constant `v`, converted to `unsigned long` by the usual
arithmetic conversions. -/
abbrev cUA (v : Int) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .usualArith (cI v l₁) false false []) tUL .rvalue l₂

/-- `x = v;`, `x` an `int`. -/
abbrev setI (x : String) (v : Int) (l : List SrcPos) : Stmt :=
  .expr (.mk (.assign (lvV x tI l[0]!) (cI v l[1]!)) tI .rvalue l[2]!)

/-- `x = 0;`, `x` an `unsigned long`, the `int` constant converted. -/
abbrev setUL0 (x : String) (l : List SrcPos) : Stmt :=
  .expr (.mk (.assign (lvV x tUL l[0]!) (.mk (.conv .assign (cI 0 l[1]!) false false []) tUL .rvalue l[2]!)) tUL
    .rvalue l[3]!)

/-! ### `fnv1a` -/

/-- `((const unsigned char *)&key)[i]`, promoted to `int` and converted
to `unsigned`. -/
abbrev byteE (l : List SrcPos) : Expr :=
  .mk (.conv .usualArith (.mk (.conv .intPromotion (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd
    (.mk (.conv .pointerToPointer (.mk (.addrOf (lvV "key" tUL l[0]!)) tPUL .rvalue l[1]!) true false []) tPcUC
      .rvalue l[2]!)
    (rdV "i" tI l[3]! l[4]!) 1 false) tPcUC .rvalue l[5]!) true) tcUC .lvalue l[6]!) false false []) tUC .rvalue l[7]!)
    false false []) tI .rvalue l[8]!) false false []) tU .rvalue l[9]!

/-- `h ^= ((const unsigned char *)&key)[i];`. -/
abbrev xorS (l lb : List SrcPos) : Stmt :=
  .expr (.mk (.compoundAssign .bitXor (.unsigned 32) (lvV "h" tU l[0]!) (byteE lb) tU .usualArith .assign false) tU
    .rvalue l[1]!)

/-- `h *= 16777619u;`. -/
abbrev mulS (l : List SrcPos) : Stmt :=
  .expr (.mk (.compoundAssign .mul (.unsigned 32) (lvV "h" tU l[0]!) (cU 16777619 l[1]!) tU .usualArith .assign false)
    tU .rvalue l[2]!)

/-- `i < 8`. -/
abbrev ltI8 (l : List SrcPos) : Expr :=
  .mk (.cmp .lt (.signed 32) (rdV "i" tI l[0]! l[1]!) (cI 8 l[2]!) false) tI .rvalue l[3]!

/-- `i++`. -/
abbrev incI (l : List SrcPos) : Expr :=
  .mk (.incDec false true (lvV "i" tI l[0]!) (.signed 32) tI false) tI .rvalue l[1]!

/-- `fnv1a`'s loop. -/
abbrev fnLoop (lc li lx lb lm : List SrcPos) : Stmt :=
  .for (some (ltI8 lc)) (some (incI li)) (.block #[] #[xorS lx lb, mulS lm]) .expr

/-- **`fnv1a`'s body**: a block declaring `h` and `i`, `h = 2166136261u`,
the loop (its first clause `i = 0` before it, in a block), and the
return of `h`. -/
theorem fnBody_body : ∃ (l₀ : SrcPos) (lz lc li lx lb lm : List SrcPos) (r₁ r₂ : SrcPos),
    fnBody.body = .block #["h", "i"] #[
      .init "h" #[.store #[] (cU 2166136261 l₀)],
      .init "i" #[],
      .block #[] #[setI "i" 0 lz, fnLoop lc li lx lb lm],
      .ret (some (rdV "h" tU r₁ r₂))] :=
  ⟨_, [_, _, _], [_, _, _, _], [_, _], [_, _], [_, _, _, _, _, _, _, _, _, _], [_, _, _], _, _, rfl⟩

/-! ### `print_hex` -/

/-- **`print_hex`'s body**: a block declaring `k`, and the hexadecimal
loop (its first clause `k = 28` before it, in a block). -/
theorem phBody_body : ∃ (lz : List SrcPos) (gnT gT : QualType) (lc ls ld : List SrcPos) (d e f : SrcPos),
    phBody.body = .block #["k"] #[.init "k" #[],
      .block #[] #[setI "k" 28 lz, hxLoop "v" "k" gnT gT lc ls ld d e f]] :=
  ⟨[_, _, _], _, _, [_, _, _, _], [_, _, _], [_, _, _, _, _, _, _, _, _, _, _, _, _], _, _, _, rfl⟩

/-! ### `main` -/

/-- `k < n`. -/
abbrev ltK (n : Int) (l : List SrcPos) : Expr :=
  .mk (.cmp .lt (.unsigned 64) (rdV "k" tUL l[0]! l[1]!) (cUA n l[2]! l[3]!) false) tI .rvalue l[4]!

/-- `k++`. -/
abbrev incK (l : List SrcPos) : Expr :=
  .mk (.incDec false true (lvV "k" tUL l[0]!) (.unsigned 64) tUL false) tUL .rvalue l[1]!

/-- `fnv1a(e)`. -/
abbrev fnCall (fT fP : QualType) (l : List SrcPos) (e : Expr) : Expr :=
  callNE (.global "fnv1a" none) fT l[0]! fP l[1]! #[e] fnvFty false tU .rvalue l[2]!

/-- `print_hex(e)`. -/
abbrev phCall (pT pP : QualType) (l : List SrcPos) (e : Expr) : Expr :=
  call1E (.global "print_hex" none) pT l[0]! pP l[1]! e phFty false tVoid .rvalue l[2]!

/-- `putchar(e)`. -/
abbrev pcCall (pcT pcP : QualType) (l : List SrcPos) (e : Expr) : Expr :=
  call1E (.global "putchar" none) pcT l[0]! pcP l[1]! e pcFty false tI .rvalue l[2]!

/-- `k == 7 ? '\n' : ' '`. -/
abbrev sepE (l : List SrcPos) : Expr :=
  .mk (.cond (.mk (.cmp .eq (.unsigned 64) (rdV "k" tUL l[0]! l[1]!) (cUA 7 l[2]! l[3]!) false) tI .rvalue l[4]!)
    (cI 10 l[5]!) (cI 32 l[6]!)) tI .rvalue l[7]!

/-- `k * 2654435761UL`. -/
abbrev keyE (l : List SrcPos) : Expr :=
  .mk (.arith .mul (.unsigned 64) (rdV "k" tUL l[0]! l[1]!) (.mk (.intConst 2654435761) tUL .rvalue l[2]!) false) tUL
    .rvalue l[3]!

/-- The first loop's body. -/
abbrev hashS (fT fP pT pP pcT pcP : QualType) (lp lf lk lq ls : List SrcPos) : Stmt :=
  .block #[] #[.expr (phCall pT pP lp (fnCall fT fP lf (rdV "k" tUL lk[0]! lk[1]!))),
    .expr (pcCall pcT pcP lq (sepE ls))]

/-- `acc ^= fnv1a(k * 2654435761UL);`. -/
abbrev accS (fT fP : QualType) (l lf lk : List SrcPos) : Stmt :=
  .expr (.mk (.compoundAssign .bitXor (.unsigned 32) (lvV "acc" tU l[0]!) (fnCall fT fP lf (keyE lk)) tU .usualArith
    .assign false) tU .rvalue l[1]!)

/-- `for (k = 0; k < n; k++) body`, its block. -/
abbrev loopK (n : Int) (body : Stmt) (lz lc li : List SrcPos) : Stmt :=
  .block #[] #[setUL0 "k" lz, .for (some (ltK n lc)) (some (incK li)) body .expr]

/-- **`main`'s body**: a block declaring `acc` (initialised by `0`
converted) and `k`, the two loops (each first clause before its loop, in
a block), `print_hex(acc)`, `putchar('\n')`, and `return 0;` twice. -/
theorem mainBody_body : ∃ (fT fP pT pP pcT pcP : QualType) (P : List (List SrcPos)),
    mainBody.body = .block #["acc", "k"] #[
      .init "acc" #[.store #[] (.mk (.conv .assign (cI 0 P[0]![0]!) false false []) tU .rvalue P[0]![1]!)],
      .init "k" #[],
      loopK 8 (hashS fT fP pT pP pcT pcP P[4]! P[5]! P[6]! P[7]! P[8]!) P[1]! P[2]! P[3]!,
      loopK 200000 (accS fT fP P[12]! P[13]! P[14]!) P[9]! P[10]! P[11]!,
      .expr (phCall pT pP P[15]! (rdV "acc" tU P[16]![0]! P[16]![1]!)),
      .expr (pcCall pcT pcP P[17]! (cI 10 P[18]![0]!)),
      .ret (some (cI 0 P[19]![0]!)), .ret (some (cI 0 P[20]![0]!))] :=
  ⟨_, _, _, _, _, _,
    [[_, _], [_, _, _, _], [_, _, _, _, _], [_, _], [_, _, _], [_, _, _], [_, _], [_, _, _], [_, _, _, _, _, _, _, _],
      [_, _, _, _], [_, _, _, _, _], [_, _], [_, _], [_, _, _], [_, _, _, _], [_, _, _], [_, _], [_, _, _], [_], [_], [_]],
    rfl⟩

theorem mainBody_params : mainBody.params.toList = [] := by rfl
theorem mainBody_vol : hasVolParam mainBody = false := by rfl

end TrackerTheorems.Bytes
