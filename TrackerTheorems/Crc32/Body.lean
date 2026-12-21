/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Crc32.Start
import TrackerTheorems.Logic.CallN
import TrackerTheorems.Logic.Call1
import TrackerTheorems.Logic.Frame

/-!
# crc32: the parts of the definitions

The definitions of `make_table`, `crc32`, `print_hex` and `main` in the
frozen AST (`program`), and their parts, named, with their shapes, proved
by evaluation:

    static void make_table(void) {
      unsigned i, k, c;
      for (i = 0; i < 256; i++) {
        c = i;
        for (k = 0; k < 8; k++)
          c = c & 1u ? 0xedb88320u ^ (c >> 1) : c >> 1;
        table[i] = c;
      }
    }

    static unsigned crc32(const unsigned char *p, unsigned long n) {
      unsigned c = 0xffffffffu;
      unsigned long i;
      for (i = 0; i < n; i++)
        c = table[(c ^ p[i]) & 0xffu] ^ (c >> 8);
      return c ^ 0xffffffffu;
    }

    static void print_hex(unsigned v) {
      int k;
      for (k = 28; k >= 0; k -= 4)
        putchar(hex[(v >> k) & 15u]);
      putchar('\n');
    }

    int main(void) {
      unsigned long i;
      make_table();
      print_hex(crc32((const unsigned char *)check, 9));
      for (i = 0; i < sizeof buf; i++)
        buf[i] = (unsigned char)(i * 7 + (i >> 8));
      print_hex(crc32(buf, sizeof buf));
      return 0;
    }

The frontend gives each `for` statement as a block of its own (C17
6.8.5p5) holding the assignment of its first clause, as an expression
statement, then the loop; the subscripts `a[k]` as `*(a + k)` (6.5.2.1p2);
`int` constants stored in `unsigned` or `unsigned long` objects converted
as if by assignment (6.5.16.1p2), and those compared with or combined
with `unsigned` operands by the usual arithmetic conversions (6.3.1.8p1);
the operand `p[i]` of `c ^ p[i]` promoted to `int` (6.3.1.1p2), then
converted to `unsigned`; `sizeof buf` folded to the constant 65536 of type
`unsigned long` (6.5.3.4p2, p5); and `main`'s two `return 0`s (the
explicit one, then the implicit one of 5.1.2.2.3p1) as two statements.
-/

namespace TrackerTheorems.Crc32

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### Types -/

/-- `unsigned`. -/
abbrev tU : QualType := .mk (.int .uint) {} none
/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) {} none
/-- `unsigned char`. -/
abbrev tUC : QualType := .mk (.int .uchar) {} none
/-- `const unsigned char`. -/
abbrev tcUC : QualType := .mk (.int .uchar) { const := true } none
/-- `const unsigned char *`. -/
abbrev tPcUC : QualType := .mk (.pointer tcUC) {} none
/-- `unsigned *`. -/
abbrev tPU : QualType := .mk (.pointer tU) {} none
/-- `unsigned char *`. -/
abbrev tPUC : QualType := .mk (.pointer tUC) {} none
/-- `const char`. -/
abbrev tCC : QualType := .mk (.int .char) { const := true } none
/-- `const char *`. -/
abbrev tPCC : QualType := .mk (.pointer tCC) {} none
/-- `unsigned[256]`, `table`'s type. -/
abbrev tTbl : QualType := .mk (.array tU (.fixed 256)) {} none
/-- `const char[10]`, `check`'s type. -/
abbrev tChk : QualType := .mk (.array tCC (.fixed 10)) {} none
/-- `unsigned char[65536]`, `buf`'s type. -/
abbrev tBuf : QualType := .mk (.array tUC (.fixed 65536)) {} none
/-- `void`. -/
abbrev tVoid : QualType := .mk .void {} none

/-- `make_table`'s type, `void (void)`. -/
abbrev mtFty : FunType := .mk tVoid [] false true
/-- `crc32`'s type, `unsigned (const unsigned char *, unsigned long)`. -/
abbrev crcFty : FunType := .mk tU [tPcUC, tUL] false true
/-- `print_hex`'s type, `void (unsigned)`. -/
abbrev phFty : FunType := .mk tVoid [tU] false true

/-! ### The definitions -/

/-- `make_table`'s declaration. -/
def mtDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "make_table")).get!
/-- `make_table`'s body. -/
def mtBody : FunctionBody := mtDecl.body.get!
/-- `crc32`'s declaration. -/
def crcDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "crc32")).get!
/-- `crc32`'s body. -/
def crcBody : FunctionBody := crcDecl.body.get!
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
theorem mtDecl_type : mtDecl.type = mtFty := by rfl
theorem crcDecl_type : crcDecl.type = crcFty := by rfl
theorem phDecl_type : phDecl.type = phFty := by rfl
theorem mtDecl_variadic : mtDecl.type.variadic = false := by rfl
theorem crcDecl_variadic : crcDecl.type.variadic = false := by rfl
theorem phDecl_variadic : phDecl.type.variadic = false := by rfl
theorem mtBody_hasVolParam : hasVolParam mtBody = false := by rfl
theorem crcBody_hasVolParam : hasVolParam crcBody = false := by rfl
theorem phBody_hasVolParam : hasVolParam phBody = false := by rfl
theorem mainBody_params : mainBody.params.toList = [] := by rfl
theorem mainBody_vol : hasVolParam mainBody = false := by rfl

theorem mtDecl_noreturn (L : Linked) : ¬ L.NoreturnFn mtDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show mtDecl.noreturn = false by rfl, show mtDecl.linkage = .internal by rfl] at h

theorem crcDecl_noreturn (L : Linked) : ¬ L.NoreturnFn crcDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show crcDecl.noreturn = false by rfl, show crcDecl.linkage = .internal by rfl] at h

theorem phDecl_noreturn (L : Linked) : ¬ L.NoreturnFn phDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show phDecl.noreturn = false by rfl, show phDecl.linkage = .internal by rfl] at h

/-! ### Common parts -/

/-- The local `x` of type `t`, an lvalue. -/
abbrev lvV (x : String) (t : QualType) (l : SrcPos) : Expr := .mk (.var (.local x)) t .lvalue l

/-- The rvalue of the local `x` of type `t`. -/
abbrev rdV (x : String) (t : QualType) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (lvV x t l₁) false false) t .rvalue l₂

/-- The `int` constant `v`. -/
abbrev cI (v : Int) (l : SrcPos) : Expr := .mk (.intConst v) tI .rvalue l

/-- The `unsigned` constant `v`. -/
abbrev cU (v : Int) (l : SrcPos) : Expr := .mk (.intConst v) tU .rvalue l

/-- The `int` constant `v`, converted to `t` as if by assignment. -/
abbrev cAs (t : QualType) (v : Int) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .assign (cI v l₁) false false) t .rvalue l₂

/-- The `int` constant `v`, converted to `t` by the usual arithmetic
conversions. -/
abbrev cUA (t : QualType) (v : Int) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .usualArith (cI v l₁) false false) t .rvalue l₂

/-- An `unsigned` operation. -/
abbrev opU (o : ArithOp) (a b : Expr) (l : SrcPos) : Expr := .mk (.arith o (.unsigned 32) a b false) tU .rvalue l

/-- An `unsigned long` operation. -/
abbrev opUL (o : ArithOp) (a b : Expr) (l : SrcPos) : Expr := .mk (.arith o (.unsigned 64) a b false) tUL .rvalue l

/-- `x = e;`, of type `t`. -/
abbrev asgS (x : String) (t : QualType) (e : Expr) (l₁ l₂ : SrcPos) : Stmt :=
  .expr (.mk (.assign (lvV x t l₁) e) t .rvalue l₂)

/-- `x < e`, for `x` of type `t` and an unsigned comparison of width `w`. -/
abbrev ltS (x : String) (t : QualType) (w : Nat) (e : Expr) (l : List SrcPos) : Expr :=
  .mk (.cmp .lt (.unsigned w) (rdV x t l[0]! l[1]!) e false) tI .rvalue l[2]!

/-- `x++`, for `x` of type `t` and an unsigned increment of width `w`. -/
abbrev incS (x : String) (t : QualType) (w : Nat) (l : List SrcPos) : Expr :=
  .mk (.incDec false true (lvV x t l[0]!) (.unsigned w) t false) t .rvalue l[1]!

/-- The global array `a` of type `t`, decayed to a pointer of type `pt`. -/
abbrev decayG (a : String) (t pt : QualType) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .arrayDecay (.mk (.var (.global a none)) t .lvalue l₁) false false) pt .rvalue l₂

/-- `table[e]`, the lvalue. -/
abbrev tblAt (e : Expr) (l : List SrcPos) : Expr :=
  .mk (.deref (.mk (.ptrAdd (decayG "table" tTbl tPU l[0]! l[1]!) e 4 false) tPU .rvalue l[2]!) true) tU .lvalue l[3]!

/-! ### `make_table` -/

/-- `c & 1u`. -/
abbrev odd (l : List SrcPos) : Expr := opU .bitAnd (rdV "c" tU l[0]! l[1]!) (cU 1 l[2]!) l[3]!

/-- `c >> 1`. -/
abbrev half (l : List SrcPos) : Expr := opU .shr (rdV "c" tU l[0]! l[1]!) (cI 1 l[2]!) l[3]!

/-- `0xedb88320u ^ (c >> 1)`. -/
abbrev polyE (l lh : List SrcPos) : Expr := opU .bitXor (cU 3988292384 l[0]!) (half lh) l[1]!

/-- `c & 1u ? 0xedb88320u ^ (c >> 1) : c >> 1`. -/
abbrev stepCE (lo lp lh lh' : List SrcPos) (l : SrcPos) : Expr :=
  .mk (.cond (odd lo) (polyE lp lh) (half lh')) tU .rvalue l

/-- The inner loop, `for (k = 0; k < 8; k++) c = …;`. -/
abbrev innerFor (lc li : List SrcPos) (lo lp lh lh' : List SrcPos) (l a b : SrcPos) : Stmt :=
  .for (some (ltS "k" tU 32 (cUA tU 8 lc[3]! lc[4]!) lc)) (some (incS "k" tU 32 li))
    (asgS "c" tU (stepCE lo lp lh lh' l) a b) .expr

/-- `table[i] = c;`. -/
abbrev tblSet (l : List SrcPos) : Stmt :=
  .expr (.mk (.assign (tblAt (rdV "i" tU l[4]! l[5]!) l) (rdV "c" tU l[6]! l[7]!)) tU .rvalue l[8]!)

/-- The outer loop's body. -/
abbrev outerBody (lci lk lc li lo lp lh lh' : List SrcPos) (l a b : SrcPos) (lt : List SrcPos) : Stmt :=
  .block #[] #[asgS "c" tU (rdV "i" tU lci[0]! lci[1]!) lci[2]! lci[3]!,
    .block #[] #[asgS "k" tU (cAs tU 0 lk[0]! lk[1]!) lk[2]! lk[3]!, innerFor lc li lo lp lh lh' l a b],
    tblSet lt]

/-- The outer loop, `for (i = 0; i < 256; i++) { … }`. -/
abbrev outerFor (lc li : List SrcPos) (lci lk lc' li' lo lp lh lh' : List SrcPos) (l a b : SrcPos)
    (lt : List SrcPos) : Stmt :=
  .for (some (ltS "i" tU 32 (cUA tU 256 lc[3]! lc[4]!) lc)) (some (incS "i" tU 32 li))
    (outerBody lci lk lc' li' lo lp lh lh' l a b lt) .expr

/-- **`make_table`'s body**: a block declaring `i`, `k` and `c`, then the
outer loop, its first clause `i = 0` a statement before it in a block. -/
theorem mtBody_body : ∃ (lz lc li lci lk lc' li' lo lp lh lh' : List SrcPos) (l a b : SrcPos) (lt : List SrcPos),
    mtBody.body = .block #["i", "k", "c"] #[.init "i" #[], .init "k" #[], .init "c" #[],
      .block #[] #[asgS "i" tU (cAs tU 0 lz[0]! lz[1]!) lz[2]! lz[3]!,
        outerFor lc li lci lk lc' li' lo lp lh lh' l a b lt]] :=
  ⟨[_, _, _, _], [_, _, _, _, _], [_, _], [_, _, _, _], [_, _, _, _], [_, _, _, _, _], [_, _], [_, _, _, _],
    [_, _], [_, _, _, _], [_, _, _, _], _, _, _, [_, _, _, _, _, _, _, _, _], rfl⟩

theorem mtBody_params : mtBody.params.toList = [] := by rfl

/-! ### `crc32` -/

/-- `p[i]`, read, promoted to `int`, then converted to `unsigned`. -/
abbrev byteE (l : List SrcPos) : Expr :=
  .mk (.conv .usualArith (.mk (.conv .intPromotion (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd
    (rdV "p" tPcUC l[0]! l[1]!) (rdV "i" tUL l[2]! l[3]!) 1 false) tPcUC .rvalue l[4]!) true) tcUC .lvalue l[5]!)
    false false) tUC .rvalue l[6]!) false false) tI .rvalue l[7]!) false false) tU .rvalue l[8]!

/-- `(c ^ p[i]) & 0xffu`. -/
abbrev idxE (l lb : List SrcPos) : Expr :=
  opU .bitAnd (opU .bitXor (rdV "c" tU l[0]! l[1]!) (byteE lb) l[2]!) (cU 255 l[3]!) l[4]!

/-- `table[(c ^ p[i]) & 0xffu] ^ (c >> 8)`. -/
abbrev crcStepE (lt li lb ls : List SrcPos) : Expr :=
  opU .bitXor (.mk (.conv .lvalue (tblAt (idxE li lb) lt) false false) tU .rvalue lt[4]!)
    (opU .shr (rdV "c" tU ls[0]! ls[1]!) (cI 8 ls[2]!) ls[3]!) ls[4]!

/-- `crc32`'s loop. -/
abbrev crcFor (lc li lt lx lb ls : List SrcPos) (a b : SrcPos) : Stmt :=
  .for (some (.mk (.cmp .lt (.unsigned 64) (rdV "i" tUL lc[0]! lc[1]!) (rdV "n" tUL lc[2]! lc[3]!) false) tI
      .rvalue lc[4]!)) (some (incS "i" tUL 64 li)) (asgS "c" tU (crcStepE lt lx lb ls) a b) .expr

/-- **`crc32`'s body**: a block declaring `c` (initialised by
`0xffffffffu`) and `i`, the loop, its first clause `i = 0` a statement
before it in a block, and the return of `c ^ 0xffffffffu`. -/
theorem crcBody_body : ∃ (l₀ : SrcPos) (lz lc li lt lx lb ls : List SrcPos) (a b : SrcPos) (lr : List SrcPos),
    crcBody.body = .block #["c", "i"] #[.init "c" #[.store #[] (cU 4294967295 l₀)], .init "i" #[],
      .block #[] #[asgS "i" tUL (cAs tUL 0 lz[0]! lz[1]!) lz[2]! lz[3]!, crcFor lc li lt lx lb ls a b],
      .ret (some (opU .bitXor (rdV "c" tU lr[0]! lr[1]!) (cU 4294967295 lr[2]!) lr[3]!))] :=
  ⟨_, [_, _, _, _], [_, _, _, _, _], [_, _], [_, _, _, _, _], [_, _, _, _, _], [_, _, _, _, _, _, _, _, _],
    [_, _, _, _, _], _, _, [_, _, _, _], rfl⟩

/-- `crc32`'s parameters, `p` and `n`. -/
theorem crcBody_params : ∃ p₁ p₂, crcBody.params.toList = [p₁, p₂] ∧ PtrParam Target.x86_64_linux p₁ ∧
    IntParam Target.x86_64_linux p₂ 8 false :=
  ⟨_, _, rfl, PtrParam.x86 rfl rfl (by intro _ _ _ h; cases h) rfl, IntParam.x86 rfl rfl rfl (by simp [x86Ints])⟩

theorem crcBody_names : crcBody.params.toList.map (·.var.name) = ["p", "n"] := by rfl

theorem crcBody_incoming : crcBody.params.toList.map (·.incoming.ty.nonAtomic) = [tPcUC.ty, .int .ulong] := by rfl

/-! ### `print_hex` -/

/-- **`print_hex`'s body**: a block declaring `k`, the loop, its first
clause `k = 28` a statement before it in a block, then `putchar('\n')`. -/
theorem phBody_body : ∃ (l₁ l₂ l₃ : SrcPos) (gnT gT : QualType) (lc ls ld : List SrcPos) (d e f : SrcPos)
    (nT nP : QualType) (n₁ n₂ n₃ n₄ : SrcPos),
    phBody.body = .block #["k"] #[.init "k" #[],
      .block #[] #[asgS "k" tI (cI 28 l₂) l₁ l₃, hxLoop "v" "k" gnT gT lc ls ld d e f],
      .expr (call1E (.global "putchar" none) nT n₁ nP n₂ (cI 10 n₃) hxPcFty false tI .rvalue n₄)] :=
  ⟨_, _, _, _, _, [_, _, _, _], [_, _, _], [_, _, _, _, _, _, _, _, _, _, _, _, _], _, _, _, _, _, _, _, _, _,
    rfl⟩

theorem phBody_names : phBody.params.toList.map (·.var.name) = ["v"] := by rfl

theorem phBody_incoming : phBody.params.toList.map (·.incoming.ty.nonAtomic) = [.int .uint] := by rfl

/-- `print_hex`'s parameter `v`. -/
def phParam : Param := phBody.params[0]!

theorem phBody_params : phBody.params.toList = [phParam] := by rfl

theorem phParam_int {L : Linked} (hT : L.target = Target.x86_64_linux) : IntParam L.target phParam 4 false := by
  rw [hT]; exact IntParam.x86 rfl rfl rfl (by simp [x86Ints])

/-! ### `main` -/

/-- `(const unsigned char *)check`. -/
abbrev ckArg (l : List SrcPos) (f₁ f₂ : Bool) : Expr :=
  .mk (.conv .pointerToPointer (decayG "check" tChk tPCC l[0]! l[1]!) f₁ f₂) tPcUC .rvalue l[2]!

/-- `buf`, converted to `const unsigned char *`. -/
abbrev bufArg (l : List SrcPos) (f₁ f₂ : Bool) : Expr :=
  .mk (.conv .pointerToPointer (decayG "buf" tBuf tPUC l[0]! l[1]!) f₁ f₂) tPcUC .rvalue l[2]!

/-- `sizeof buf`, folded. -/
abbrev sizeBuf (vm : Bool) (l : SrcPos) : Expr := .mk (.sizeofType tBuf 65536 vm) tUL .rvalue l

/-- `crc32(p, n)`. -/
abbrev crcCall (cT cP : QualType) (l₁ l₂ : SrcPos) (p n : Expr) (l : SrcPos) : Expr :=
  callNE (.global "crc32" none) cT l₁ cP l₂ #[p, n] crcFty false tU .rvalue l

/-- `print_hex(e)`. -/
abbrev phCall (pT pP : QualType) (l₁ l₂ : SrcPos) (e : Expr) (l : SrcPos) : Expr :=
  call1E (.global "print_hex" none) pT l₁ pP l₂ e phFty false tVoid .rvalue l

/-- `buf[i] = (unsigned char)(i * 7 + (i >> 8));`, the fill loop's body. -/
abbrev fillS (l : List SrcPos) (f₁ f₂ : Bool) : Stmt :=
  .expr (.mk (.assign
    (.mk (.deref (.mk (.ptrAdd (decayG "buf" tBuf tPUC l[0]! l[1]!) (rdV "i" tUL l[2]! l[3]!) 1 false) tPUC .rvalue
      l[4]!) true) tUC .lvalue l[5]!)
    (.mk (.conv .cast (opUL .add (opUL .mul (rdV "i" tUL l[6]! l[7]!) (cUA tUL 7 l[8]! l[9]!) l[10]!)
      (opUL .shr (rdV "i" tUL l[11]! l[12]!) (cI 8 l[13]!) l[14]!) l[15]!) f₁ f₂) tUC .rvalue l[16]!)) tUC .rvalue
    l[17]!)

/-- The fill loop. -/
abbrev fillFor (lc li lf : List SrcPos) (vm : Bool) (f₁ f₂ : Bool) : Stmt :=
  .for (some (.mk (.cmp .lt (.unsigned 64) (rdV "i" tUL lc[0]! lc[1]!) (sizeBuf vm lc[2]!) false) tI .rvalue lc[3]!))
    (some (incS "i" tUL 64 li)) (fillS lf f₁ f₂) .expr

/-- **`main`'s body**: a block declaring `i`, the call of `make_table`,
the first `print_hex(crc32(…))`, the fill loop (its first clause before
it, in a block), the second `print_hex(crc32(…))`, and the two
`return 0`s. -/
theorem mainBody_body : ∃ (mT mP : QualType) (m₁ m₂ m₃ : SrcPos) (pT pP cT cP : QualType) (q₁ q₂ q₃ c₁ c₂ c₃ : SrcPos)
    (lk : List SrcPos) (g₁ g₂ : Bool) (l₉ : List SrcPos) (lz lc li lf : List SrcPos) (vm f₁ f₂ : Bool)
    (r₁ r₂ r₃ s₁ s₂ s₃ : SrcPos) (lb : List SrcPos) (h₁ h₂ vm' : Bool) (ls : SrcPos) (t₁ t₂ : SrcPos),
    mainBody.body = .block #["i"] #[.init "i" #[],
      .expr (callNE (.global "make_table" none) mT m₁ mP m₂ #[] mtFty false tVoid .rvalue m₃),
      .expr (phCall pT pP q₁ q₂ (crcCall cT cP c₁ c₂ (ckArg lk g₁ g₂) (cAs tUL 9 l₉[0]! l₉[1]!) c₃) q₃),
      .block #[] #[asgS "i" tUL (cAs tUL 0 lz[0]! lz[1]!) lz[2]! lz[3]!, fillFor lc li lf vm f₁ f₂],
      .expr (phCall pT pP r₁ r₂ (crcCall cT cP s₁ s₂ (bufArg lb h₁ h₂) (sizeBuf vm' ls) s₃) r₃),
      .ret (some (cI 0 t₁)), .ret (some (cI 0 t₂))] :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, [_, _, _], _, _, [_, _], [_, _, _, _], [_, _, _, _], [_, _],
    [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, _, _, _, _, _, _, _, _, [_, _, _], _, _, _, _, _, _,
    rfl⟩

end TrackerTheorems.Crc32
