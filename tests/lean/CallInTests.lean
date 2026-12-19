/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CallIn
import VerifiedCC.C.SemTestsCallSpec
import LeanCFrontend.Frontend

/-! Tests of the call-in bridge (`TrackerTheorems/Logic/CallIn.lean`,
#729): `h_seven` reproved through it, and
`uint64_t lffi_xor(uint64_t x) { return x ^ 0x5555555555555555UL; }`
proved end to end, its body by `c_exec`. -/

namespace VerifiedCC.CallInTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.CallIn

section HSeven

open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR2 VerifiedCC.C.SemTestsCallSpec

/-- **`int h() { return 7; }` implements `retSpec seven`**
(`SemTestsCallSpec.h_seven`), through the bridge. -/
theorem h_seven' : CImplements LH EnvSpec.any hSym (retSpec seven) := by
  refine cImplements_of_exec_ret (n := 4) rfl rfl ⟨h_not_noreturn, _, rfl, rfl⟩ ?_
  intro stk m log fa args ops lo top m₁ m₂ vs a' m₃ bs _ _ _ _ _ _ hb
  cases hb
  exact exec_ret (x := 7) rfl (.done ⟨7, _, rfl, rfl, fun _ => rfl⟩)

end HSeven

namespace Xor

/-! ### The unit -/

/-- The C source. `<stdint.h>` is replaced by its typedef: the in-Lean
parse used to check the AST below has no preprocessor includes. -/
def src : String :=
  "typedef unsigned long uint64_t;\nuint64_t lffi_xor(uint64_t x) { return x ^ 0x5555555555555555UL; }\n"

def u64 : QualType := .mk (.int .ulong) {} (some "uint64_t")
def ulong : QualType := .mk (.int .ulong) {} none
/-- A source position on line 2 of `file`, whose line starts at offset `base`.
The AST below is generic in these, so that the proof covers both the
hand-built unit and the one `include_c` freezes (through `include_c`),
which differ only in their positions. -/
def pos (file : String) (base c : Nat) : SrcPos := { file := file, line := 2, col := c, offset := base + c }

section
variable (f : String) (b : Nat)

def xVarAt : LocalVar := { name := "x", source := "x", type := u64, align := 8, loc := pos f b 28 }
def xParamAt : Param := { var := xVarAt f b, incoming := u64, fenvAccess := false }

def rdXAt : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "x")) u64 .lvalue (pos f b 40)) false false) u64 .rvalue (pos f b 40)
def kConstAt : Expr := .mk (.intConst 6148914691236517205) ulong .rvalue (pos f b 44)
def xorEAt : Expr := .mk (.arith .bitXor (.unsigned 64) (rdXAt f b) (kConstAt f b) false) ulong .rvalue (pos f b 42)

def xBodyAt : FunctionBody :=
  { params := #[xParamAt f b], locals := #[], knr := false, body := .block #[] #[.ret (some (xorEAt f b))] }

def xType : FunType := .mk u64 [u64] false true

def xFAt : FunctionDecl :=
  { name := "lffi_xor", symbol := "lffi_xor", type := xType, linkage := .external, definition := .external,
    isInline := false, noreturn := false, body := some (xBodyAt f b), loc := pos f b 10 }

end

/-- The hand-built unit's positions: file `lffi.c`, line 2 at offset 31. -/
abbrev xBody : FunctionBody := xBodyAt "lffi.c" 31
abbrev xF : FunctionDecl := xFAt "lffi.c" 31

def unitX : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[xF]

/-- The link: the one unit, at x86-64, in the base profile. -/
def LX : Linked := { target := Target.x86_64_linux, profile := fun _ => Profile.base, units := [unitX] }

def xSym : Sym := ⟨none, "lffi_xor"⟩

/-! ### The frontend gives this AST -/

def parse (src : String) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "lffi.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

def frontendFn? : Option FunctionDecl :=
  match parse src with
  | .ok p => p.functions.toList.find? (·.name == "lffi_xor")
  | .error _ => none

-- The body, the type and the linkage are the frontend's.
#guard (frontendFn?.map fun f => (f.body == some xBody, f.type == xType, f.linkage == .external,
  f.definition == .external, f.noreturn, f.symbol == "lffi_xor")) == some (true, true, true, true, false, true)
-- It is the unit's only function, and the unit has no object.
#guard (match parse src with | .ok p => p.functions.size == 1 && p.globals.isEmpty | .error _ => false)

/-! ### The specification -/

def xorConst : BitVec 64 := 0x5555555555555555

/-- `lffi_xor` returns its argument xor `0x5555…`, and does not end the
process or trap. -/
def xorSpec : CallSpec where
  pre _ := True
  post e r _ _ := ∃ w : BitVec 64, e.args = [.mk 64 w] ∧ r = some (.mk 64 (w ^^^ xorConst))
  ends _ _ := False
  trap _ _ := False

/-! ### The proof -/

theorem xor_bits (w : BitVec 64) :
    BitVec.ofInt 64 ((BitVec.ofInt 64 (w.toNat : Int) ^^^ BitVec.ofInt 64 6148914691236517205).toNat : Int) =
      w ^^^ xorConst := by
  simp [xorConst]

/-- **The body of `lffi_xor`**, after its entry: the argument list is one
`uint64_t` `w`, and every execution from the bound frame returns the
integer whose ABI value is `w ^^^ xorConst`, in the memory just after
binding. -/
theorem xor_body (f : String) (b : Nat) (us : List Program) (pr : Nat → VerifiedCC.C.Profile) (E : EnvSpec)
    (d : FunctionDecl) (stk : List Frame) (log : List Event) (fa : Nat) (args : List AbiVal) (ops : List EnvOp) (lo top : Nat)
    (m₁ m₂ : Mem) (vs : List Val) (a' : Act) (m₃ : Mem) (bs : List BlockId)
    (hd : OfAbiList Target.x86_64_linux (Linked.comps ⟨Target.x86_64_linux, us, pr⟩ 0)
      (Linked.enums ⟨Target.x86_64_linux, us, pr⟩ 0) m₁
      ((xBodyAt f b).params.toList.map (·.incoming.ty.nonAtomic)) args m₂ vs)
    (hb : BindParams ⟨Target.x86_64_linux, us, pr⟩ (Act.start 0 d (xBodyAt f b)) m₂ (xBodyAt f b).params.toList vs
      a' m₃ bs) :
    ∃ w : BitVec 64, args = [.mk 64 w] ∧
      Exec ⟨Target.x86_64_linux, us, pr⟩ E (log ++ [.callIn fa args ops lo top])
        (fun st => ∃ (x : Int) (k : Cont), st = .ret (.int x) k a' (recordEv stk (.callIn fa args ops lo top)) m₃ ∧
          k.scopes = bs ∧ abiInt 8 x = .mk 64 (w ^^^ xorConst))
        (.stmt (xBodyAt f b).body (.endBlock bs .stop) a' (recordEv stk (.callIn fa args ops lo top)) m₃) := by
  -- Decoding the argument: one `uint64_t`, `w`.
  change OfAbiList _ _ _ m₁ [.int .ulong] args m₂ vs at hd
  obtain _ | ⟨h1, h2⟩ := hd
  cases h2
  obtain _ | _ | _ | _ | _ | _ | _ | _ := h1
  rename_i n w _ _ hsz
  cases hsz
  refine ⟨w, rfl, ?_⟩
  -- Binding the parameter: a cell of 8 bytes at `m₁.next` holding `w`.
  change BindParams _ _ m₁ [xParamAt f b] _ a' m₃ bs at hb
  cases hb
  case consFlt => exact absurd ‹(xParamAt f b).incoming.ty.nonAtomic = CType.float _› (fun h => by cases h)
  case cons hsz hacc _ hs hrest =>
    cases hsz
    cases hacc
    cases hrest
    have hc : CellAt (m₁.alloc 8 8 [] (.object true)).1 m₁.next 8 8 :=
      cellAt_alloc (by decide) (by decide) (by decide) (by decide)
    have hs' : (m₁.alloc 8 8 [] (.object true)).1.Initialise (.int 8 false) 8 (.blk m₁.next 0)
        (.int (convInt Target.x86_64_linux .ulong (w.toNat : Int))) m₁.next 0 m₃ := hs
    have hm := initialise_cell_inv hc hs'
    subst hm
    -- The memory and the activation after binding.
    generalize hM : storeMem (m₁.alloc 8 8 [] (.object true)).1 m₁.next 8
      (convInt Target.x86_64_linux .ulong (w.toNat : Int)) = M
    have hcv : cellVal M m₁.next 8 false 8 = some (w.toNat : Int) := by
      have e1 : Target.x86_64_linux.isSigned .ulong = false := rfl
      have e2 : Target.x86_64_linux.intWidth .ulong = 64 := rfl
      have hw : w.toNat < 2 ^ 64 := w.isLt
      rw [← hM, cellVal_storeMem' hc]
      simp only [wrapInt, convInt, wrapU, e1, e2]
      simp
      omega
    show Exec ⟨Target.x86_64_linux, us, pr⟩ E (log ++ [.callIn fa [.mk 64 w] ops lo top])
      (fun st => ∃ (x : Int) (k : Cont), st = .ret (.int x) k ((Act.start 0 d (xBodyAt f b)).bind "x" m₁.next)
        (recordEv stk (.callIn fa [.mk 64 w] ops lo top)) M ∧ k.scopes = [m₁.next] ∧
        abiInt 8 x = .mk 64 (@HXor.hXor (BitVec 64) (BitVec 64) (BitVec 64) _ w xorConst))
      (.stmt (xBodyAt f b).body (.endBlock [m₁.next] .stop) ((Act.start 0 d (xBodyAt f b)).bind "x" m₁.next)
        (recordEv stk (.callIn fa [.mk 64 w] ops lo top)) M)
    have hv : pureVal ⟨⟨Target.x86_64_linux, us, pr⟩, (Act.start 0 d (xBodyAt f b)).bind "x" m₁.next⟩
        M (xorEAt f b) =
        some ((BitVec.ofInt 64 (w.toNat : Int) ^^^ BitVec.ofInt 64 6148914691236517205).toNat : Int) := by
      have h1 : pureVal ⟨⟨Target.x86_64_linux, us, pr⟩, (Act.start 0 d (xBodyAt f b)).bind "x" m₁.next⟩
          M (rdXAt f b) = some (w.toNat : Int) := by
        show readVal _ M (.local "x") u64 = _
        rw [readVal_eq (b := m₁.next) (n := 8) (s := false) (al := 8) rfl rfl (by simp [refBlock, Act.bind]) rfl, hcv]
      simp only [pureVal, xorEAt]
      rw [h1]
      rfl
    rw [show (xBodyAt f b).body = .block #[] #[.ret (some (xorEAt f b))] from rfl]
    c_exec
    · refine .done ⟨_, _, rfl, rfl, ?_⟩
      rw [valOf_eq hv]
      show AbiVal.mk 64 _ = AbiVal.mk 64 _
      congr 1
      exact xor_bits w

theorem xor_not_noreturn (us : List Program) (pr : Nat → VerifiedCC.C.Profile) (d : FunctionDecl)
    (hsym : d.symbol = "lffi_xor") (hnoret : d.noreturn = false)
    (hdecls : Linked.funDecls ⟨Target.x86_64_linux, us, pr⟩ xSym = [(0, d)]) :
    ¬ Linked.NoreturnFn ⟨Target.x86_64_linux, us, pr⟩ d := by
  rintro (h | ⟨_, _, h, h'⟩)
  · rw [hnoret] at h; cases h
  · rw [hsym, show (⟨none, "lffi_xor"⟩ : Sym) = xSym from rfl, hdecls, List.mem_singleton] at h
    subst h; rw [hnoret] at h'; cases h'

/-- **`lffi_xor` implements every specification its xor result meets**,
in any x86-64 link whose only declaration of `lffi_xor` is a definition
`d` (unit 0) of type `xType`, not `_Noreturn`, with this body (at any
source positions `f`, `b`), with any other units and any profiles: a
`spec` whose `post` holds of the result `w ^^^ xorConst` for an entry
with the one argument `w` that meets `spec.pre`. -/
theorem xor_impl_at (f : String) (b : Nat) (us : List Program) (pr : Nat → VerifiedCC.C.Profile) (E : EnvSpec)
    (spec : CallSpec)
    (hpost : ∀ ent w, spec.pre ent → ent.args = [.mk 64 w] → ∀ mf tr, spec.post ent (some (.mk 64 (w ^^^ xorConst))) mf tr)
    (d : FunctionDecl) (hty : d.type = xType) (hsym : d.symbol = "lffi_xor") (hnoret : d.noreturn = false)
    (hdecls : Linked.funDecls ⟨Target.x86_64_linux, us, pr⟩ xSym = [(0, d)])
    (hdefs : Linked.funDefs ⟨Target.x86_64_linux, us, pr⟩ xSym = [(0, d, xBodyAt f b)]) :
    CImplements ⟨Target.x86_64_linux, us, pr⟩ E xSym spec := by
  refine cImplements_of_exec_ret (u := 0) (body := xBodyAt f b) (n := 8) hdefs rfl
    ⟨xor_not_noreturn us pr d hsym hnoret hdecls, .ulong, by simp only [Act.start, hty]; rfl, rfl⟩ ?_
  intro stk m log fa args ops lo top m₁ m₂ vs a' m₃ bs _ _ _ _ hpre hd hb
  obtain ⟨w, rfl, hE⟩ := xor_body f b us pr E d stk log fa args ops lo top m₁ m₂ vs a' m₃ bs hd hb
  refine hE.mono ?_
  rintro _ ⟨x, k, rfl, hk, hx⟩
  exact ⟨x, k, rfl, hk, fun _ => by rw [hx]; exact hpost _ w hpre rfl _ _⟩

/-- **`lffi_xor` implements `xorSpec`**, in any such link (`xor_impl_at`). -/
theorem xor_spec_at (f : String) (b : Nat) (us : List Program) (pr : Nat → VerifiedCC.C.Profile) (E : EnvSpec)
    (d : FunctionDecl) (hty : d.type = xType) (hsym : d.symbol = "lffi_xor") (hnoret : d.noreturn = false)
    (hdecls : Linked.funDecls ⟨Target.x86_64_linux, us, pr⟩ xSym = [(0, d)])
    (hdefs : Linked.funDefs ⟨Target.x86_64_linux, us, pr⟩ xSym = [(0, d, xBodyAt f b)]) :
    CImplements ⟨Target.x86_64_linux, us, pr⟩ E xSym xorSpec :=
  xor_impl_at f b us pr E xorSpec (fun _ w _ h _ _ => ⟨w, h, rfl⟩) d hty hsym hnoret hdecls hdefs

/-- **`lffi_xor` implements `xorSpec`**, in the hand-built link. -/
theorem lffi_xor_spec (E : EnvSpec) : CImplements LX E xSym xorSpec :=
  xor_spec_at "lffi.c" 31 [unitX] _ E xF rfl rfl rfl rfl rfl

end Xor

end VerifiedCC.CallInTests
