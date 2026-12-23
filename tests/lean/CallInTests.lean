/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CallIn
import VerifiedCC.C.SemTestsCallSpec
import LeanCFrontend.Frontend
import VerifiedCC.C.RevealSharedFacts

/-! Tests of the call-in bridge (`TrackerTheorems/Logic/CallIn.lean`,
#729): `h_seven` reproved through it, and
`uint64_t lffi_xor(uint64_t x) { return x ^ 0x5555555555555555UL; }`
proved end to end, its body by `c_exec`. -/

namespace VerifiedCC.CallInTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.CallIn

/-- No shared block is an object. -/
private def NoSharedObj (m : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → blk.shared = true → blk.isObject = false

private theorem noSharedObj_update {m : Mem} {b : BlockId} {blk : Block} (h : NoSharedObj m)
    (hb : blk.shared = true → blk.isObject = false) : NoSharedObj (m.update b blk) := by
  intro b' blk' hb'
  simp only [Mem.update] at hb'
  split at hb'
  · cases hb'; exact hb
  · exact h b' blk' hb'

private theorem commit_blocks (m : Mem) (p : Ptr) (s : Bool) : (m.commit p s).blocks = m.blocks := by
  cases p <;> simp only [Mem.commit] <;> split <;> rfl

private theorem noSharedObj_alloc {m : Mem} (h : NoSharedObj m) (n al : Nat) (ty : DeclTy)
    (k : BlockKind) (o : Owner) (rl : Bool) : NoSharedObj (m.alloc n al ty k o rl).1 :=
  noSharedObj_update (m := m) h (fun h => nomatch h)

private theorem noSharedObj_write {m : Mem} (h : NoSharedObj m) (p : Ptr) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (off : Nat) (bs : List AByte) :
    NoSharedObj ((m.commit p true).update b (Mem.setBytes blk off bs)) :=
  noSharedObj_update (by intro b' blk' hb'; rw [commit_blocks] at hb'; exact h b' blk' hb') (h b blk hb)

private theorem noSharedObj_bind {L : Linked} {a m ps vs a' m' bs} (hb : BindParams L a m ps vs a' m' bs)
    (h : NoSharedObj m) : NoSharedObj m' := by
  induction hb with
  | nil => exact h
  | cons _ _ _ hi _ ih =>
    cases hi with | mk _ hb _ => exact ih (noSharedObj_write (noSharedObj_alloc h _ _ _ _ _ _) _ hb _ _)
  | consFlt _ _ _ _ _ _ _ _ _ hi _ ih =>
    cases hi with | mk _ hb _ => exact ih (noSharedObj_write (noSharedObj_alloc h _ _ _ _ _ _) _ hb _ _)
  | consAgg _ _ _ _ _ _ hi _ ih =>
    cases hi with | mk _ hb _ => exact ih (noSharedObj_write (noSharedObj_alloc h _ _ _ _ _ _) _ hb _ _)

private theorem noSharedObj_freeAll {m : Mem} (bs : List BlockId) (h : NoSharedObj m) : NoSharedObj (m.freeAll bs) := by
  induction bs generalizing m with
  | nil => exact h
  | cons b bs ih =>
    simp only [Mem.freeAll]
    split
    · next blk hb => exact ih (noSharedObj_update h (h b blk hb))
    · exact ih h

private theorem NoSharedObj.resolved {m : Mem} (h : NoSharedObj m) : m.SharedResolved :=
  Mem.sharedResolved_of_noFrag fun _ ⟨_, b, blk, _, _, ⟨hb, _, ho, hs, _⟩, _⟩ => by
    rw [h b blk hb hs] at ho; cases ho

section HSeven

open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR2 VerifiedCC.C.SemTestsCallSpec

/-- **`int h() { return 7; }` implements `retSpec seven`**
(`SemTestsCallSpec.h_seven`), through the bridge. -/
theorem h_seven' : CImplements LH EnvSpec.any hSym (retSpec seven) := by
  refine cImplements_of_exec_ret (n := 4) rfl (by decide) rfl ⟨rfl, h_not_noreturn, _, rfl, rfl⟩ ?_
  intro stk m log fa args ops lo top m₁ m₂ vs a' m₃ bs _ _ _ _ _ _ _ _ _ _ _ _ hb
  cases hb
  exact exec_ret (x := 7) rfl (.done ⟨7, _, rfl, rfl, fun _ _ => .of_forall fun _ => rfl⟩)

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
  .mk (.conv .lvalue (.mk (.var (.local "x")) u64 .lvalue (pos f b 40)) false false []) u64 .rvalue (pos f b 40)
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
    (hd : OfAbiList Target.x86_64_linux (Linked.comps ({ target := Target.x86_64_linux, units := us, profile := pr } : Linked) 0)
      (Linked.enums ({ target := Target.x86_64_linux, units := us, profile := pr } : Linked) 0) m₁
      ((xBodyAt f b).params.toList.map (·.incoming.ty.nonAtomic)) args m₂ vs)
    (hb : BindParams ({ target := Target.x86_64_linux, units := us, profile := pr } : Linked) (Act.start 0 d (xBodyAt f b)) m₂ (xBodyAt f b).params.toList vs
      a' m₃ bs) :
    ∃ w : BitVec 64, args = [.mk 64 w] ∧
      Exec ({ target := Target.x86_64_linux, units := us, profile := pr } : Linked) E (log ++ [.callIn fa args ops lo top])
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
    have hc : CellAt (m₁.alloc 8 8 (Linked.declTy ({ target := Target.x86_64_linux, units := us, profile := pr } : Linked) 0 u64) (.object true) .unit false).1 m₁.next 8 8 :=
      cellAt_alloc (by decide) (by decide) (by decide) (by decide) (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl)
    have hs' : (m₁.alloc 8 8 (Linked.declTy ({ target := Target.x86_64_linux, units := us, profile := pr } : Linked) 0 u64) (.object true) .unit false).1.Initialise (.int 8 false) 8 (.blk m₁.next 0 .whole)
        (.int (convInt Target.x86_64_linux .ulong (w.toNat : Int))) m₁.next 0 m₃ := hs
    have hm := initialise_cell_inv hc hs'
    subst hm
    -- The memory and the activation after binding.
    generalize hM : storeMem (m₁.alloc 8 8 (Linked.declTy ({ target := Target.x86_64_linux, units := us, profile := pr } : Linked) 0 u64) (.object true) .unit false).1 m₁.next 8
      (convInt Target.x86_64_linux .ulong (w.toNat : Int)) = M
    have hcv : cellVal M m₁.next 8 false 8 = some (w.toNat : Int) := by
      have e1 : Target.x86_64_linux.isSigned .ulong = false := rfl
      have e2 : Target.x86_64_linux.intWidth .ulong = 64 := rfl
      have hw : w.toNat < 2 ^ 64 := w.isLt
      rw [← hM, cellVal_storeMem' hc]
      simp only [wrapInt, convInt, wrapU, e1, e2]
      simp
      omega
    show Exec ({ target := Target.x86_64_linux, units := us, profile := pr } : Linked) E (log ++ [.callIn fa [.mk 64 w] ops lo top])
      (fun st => ∃ (x : Int) (k : Cont), st = .ret (.int x) k ((Act.start 0 d (xBodyAt f b)).bind "x" m₁.next)
        (recordEv stk (.callIn fa [.mk 64 w] ops lo top)) M ∧ k.scopes = [m₁.next] ∧
        abiInt 8 x = .mk 64 (@HXor.hXor (BitVec 64) (BitVec 64) (BitVec 64) _ w xorConst))
      (.stmt (xBodyAt f b).body (.endBlock [m₁.next] .stop) ((Act.start 0 d (xBodyAt f b)).bind "x" m₁.next)
        (recordEv stk (.callIn fa [.mk 64 w] ops lo top)) M)
    have hv : pureVal ⟨({ target := Target.x86_64_linux, units := us, profile := pr } : Linked), (Act.start 0 d (xBodyAt f b)).bind "x" m₁.next⟩
        M (xorEAt f b) =
        some ((BitVec.ofInt 64 (w.toNat : Int) ^^^ BitVec.ofInt 64 6148914691236517205).toNat : Int) := by
      have h1 : pureVal ⟨({ target := Target.x86_64_linux, units := us, profile := pr } : Linked), (Act.start 0 d (xBodyAt f b)).bind "x" m₁.next⟩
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
    (hdecls : Linked.funDecls ({ target := Target.x86_64_linux, units := us, profile := pr } : Linked) xSym = [(0, d)]) :
    ¬ Linked.NoreturnFn ({ target := Target.x86_64_linux, units := us, profile := pr } : Linked) d := by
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
    (hdecls : Linked.funDecls ({ target := Target.x86_64_linux, units := us, profile := pr } : Linked) xSym = [(0, d)])
    (hdefs : Linked.funDefs ({ target := Target.x86_64_linux, units := us, profile := pr } : Linked) xSym = [(0, d, xBodyAt f b)]) :
    CImplements ({ target := Target.x86_64_linux, units := us, profile := pr } : Linked) E xSym spec := by
  refine cImplements_of_exec_ret (u := 0) (body := xBodyAt f b) (n := 8) hdefs (by rw [hty]; rfl) rfl
    ⟨rfl, xor_not_noreturn us pr d hsym hnoret hdecls, .ulong, by simp only [Act.start, hty]; rfl, rfl⟩ ?_
  intro stk m log fa args ops lo top m₁ m₂ vs a' m₃ bs _ _ _ _ _ _ _ _ _ hpre _ hd hb
  obtain ⟨w, rfl, hE⟩ := xor_body f b us pr E d stk log fa args ops lo top m₁ m₂ vs a' m₃ bs hd hb
  refine hE.mono ?_
  rintro _ ⟨x, k, rfl, hk, hx⟩
  exact ⟨x, k, rfl, hk, fun _ _ => .of_forall fun _ => by rw [hx]; exact hpost _ w hpre rfl _ _⟩

/-- **`lffi_xor` implements `xorSpec`**, in any such link (`xor_impl_at`). -/
theorem xor_spec_at (f : String) (b : Nat) (us : List Program) (pr : Nat → VerifiedCC.C.Profile) (E : EnvSpec)
    (d : FunctionDecl) (hty : d.type = xType) (hsym : d.symbol = "lffi_xor") (hnoret : d.noreturn = false)
    (hdecls : Linked.funDecls ({ target := Target.x86_64_linux, units := us, profile := pr } : Linked) xSym = [(0, d)])
    (hdefs : Linked.funDefs ({ target := Target.x86_64_linux, units := us, profile := pr } : Linked) xSym = [(0, d, xBodyAt f b)]) :
    CImplements ({ target := Target.x86_64_linux, units := us, profile := pr } : Linked) E xSym xorSpec :=
  xor_impl_at f b us pr E xorSpec (fun _ w _ h _ _ => ⟨w, h, rfl⟩) d hty hsym hnoret hdecls hdefs

/-- **`lffi_xor` implements `xorSpec`**, in the hand-built link. -/
theorem lffi_xor_spec (E : EnvSpec) : CImplements LX E xSym xorSpec :=
  xor_spec_at "lffi.c" 31 [unitX] _ E xF rfl rfl rfl rfl rfl

/-! ### Non-vacuity

A concrete call in at 64, with the argument 0, in a memory holding only
`lffi_xor`'s function block, meets every premise of `CImplements`, and
it runs: the call in, the body (`xor_body`), and the return of
`0 ^^^ xorConst`. So a wrong specification, the identity, is rejected. -/

section NonVacuity

open VerifiedCC.Sem VerifiedCC.C.SemTests VerifiedCC.C.SemTestsCallSpec

/-- The identity, which `lffi_xor` does not implement. -/
def idSpec : CallSpec where
  pre _ := True
  post e r _ _ := ∃ w : BitVec 64, e.args = [.mk 64 w] ∧ r = some (.mk 64 w)
  ends _ _ := False
  trap _ _ := False

/-- The memory: `lffi_xor`'s function block, shared, at 64. -/
abbrev m0 : Mem := fnMem "lffi_xor"

theorem hdef : LX.funDefIn 0 "lffi_xor" = some (xF, xBody) := rfl

theorem symAddr : SymAddr LX EnvSpec.any m0 [] xSym 64 :=
  fn_symAddr rfl hdef rfl

/-- The decoding of the argument 0. -/
theorem decode : OfAbiList LX.target (LX.comps 0) (LX.enums 0) m0
    (xBody.params.toList.map (·.incoming.ty.nonAtomic)) [.mk 64 0] m0 [.int 0] :=
  .cons (OfAbi.int (k := .ulong) (n := 8) (v := 0) (by decide) rfl rfl) .nil

theorem decode_unique {m₂ vs} (h : OfAbiList LX.target (LX.comps 0) (LX.enums 0) m0
    (xBody.params.toList.map (·.incoming.ty.nonAtomic)) [.mk 64 0] m₂ vs) : m₂ = m0 ∧ vs = [.int 0] := by
  cases h with
  | cons h hs =>
    cases hs
    generalize hx : AbiVal.mk 64 0 = x at h
    cases h with
    | int _ _ hn =>
      cases hn
      cases hx
      exact ⟨rfl, rfl⟩

/-- `x`'s cell (block 1, 8 bytes) can be placed at 128. -/
theorem consistent :
    Mem.Consistent (m0.alloc 8 8 (LX.declTy 0 u64) (.object true) .unit false).1 (fun b => if b = 0 then 64 else 128) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, by simp [Mem.alloc, Mem.update, fnMem, mem1]⟩
  · by_cases h0 : b = 0
    · subst h0; simp [Mem.alloc, Mem.update, fnMem, mem1] at hb; subst hb; simp [blk0, Block.Fits, Mem.addrBound]
    · by_cases h1 : b = 1
      · subst h1; simp [Mem.alloc, Mem.update, fnMem, mem1] at hb; subst hb; simp [Block.Fits, Mem.addrBound]
      · simp [Mem.alloc, Mem.update, fnMem, mem1, h0, h1] at hb
  · by_cases h0 : b = 0
    · subst h0
      have h1 : b' = 1 := by
        by_cases h1 : b' = 1
        · exact h1
        · simp [Mem.alloc, Mem.update, fnMem, mem1, Ne.symm hne, h1] at hb'
      subst h1
      simp [Mem.alloc, Mem.update, fnMem, mem1] at hb hb'; subst hb hb'; simp [blk0]
    · have h1 : b = 1 := by
        by_cases h1 : b = 1
        · exact h1
        · simp [Mem.alloc, Mem.update, fnMem, mem1, h0, h1] at hb
      subst h1
      have h0' : b' = 0 := by
        by_cases h0' : b' = 0
        · exact h0'
        · simp [Mem.alloc, Mem.update, fnMem, mem1, Ne.symm hne, h0'] at hb'
      subst h0'
      simp [Mem.alloc, Mem.update, fnMem, mem1] at hb hb'; subst hb hb'; simp [blk0]

/-- The binding of `x` to 0. -/
theorem bind : ∃ a' m₃ bs, BindParams LX (Act.start 0 xF xBody) m0 xBody.params.toList [.int 0] a' m₃ bs :=
  ⟨_, _, _, .cons (v := .int 0) rfl rfl ⟨_, consistent⟩
    (.mk (.blk rfl rfl rfl (by decide) (SemTestsVarargs.aligned_of rfl (by decide) (by decide))) rfl rfl) .nil⟩

theorem admits : CallAdmits LX EnvSpec.any m0 64 [.mk 64 0] [] := by
  intro u d body m₁ m₂ vs dest ht _ hops ha
  cases hops
  obtain ⟨rfl, rfl, rfl⟩ := fn_target hdef ht
  obtain ⟨hof, rfl⟩ := ha.scalar_of_retInMem rfl
  obtain ⟨rfl, rfl⟩ := decode_unique hof
  obtain ⟨a', m₃, bs, hb⟩ := bind
  exact ⟨_, _, a', m₃, bs, .none, hb⟩

/-- A finite run of an `Exec` proof: every execution reaches `Q`, so one
does. -/
theorem exec_star {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {s : State}
    (h : Exec L E log Q s) : ∃ s', Q s' ∧ Star (openLTS L E) (s, log) [] (s', log) := by
  induction h with
  | done hq => exact ⟨_, hq, .refl _⟩
  | step hp _ _ ih =>
    obtain ⟨s', hs⟩ := hp
    obtain ⟨s'', hq, hst⟩ := ih s' hs
    have h1 : (openLTS L E).step (_, log) none (s', log) := ⟨hs, by simp⟩
    exact ⟨s'', hq, by simpa using Star.step h1 hst⟩

/-- **The call in at 64 with the argument 0 returns `0 ^^^ xorConst`.** -/
theorem runs : ∃ sn c, Star (openLTS LX EnvSpec.any) (.wait [] m0, [])
    [.callIn 64 [.mk 64 0] [] 0 0, .retOut (some (.mk 64 (0 ^^^ xorConst))) sn] c ∧
      ∃ stk' m', c.1 = .wait stk' m' := by
  obtain ⟨a', m₃, bs, hb⟩ := bind
  have h1 : (openLTS LX EnvSpec.any).step (.wait [] m0, []) (some (.callIn 64 [.mk 64 0] [] 0 0))
      (.stmt xBody.body (.endBlock bs .stop) a' (recordEv [] (.callIn 64 [.mk 64 0] [] 0 0)) m₃,
        [.callIn 64 [.mk 64 0] [] 0 0]) :=
    ⟨Step.callIn (rs := []) trivial ⟨0, _, "lffi_xor", rfl, rfl, rfl, rfl, rfl, hdef, rfl⟩ (by decide) .nil (.scalar rfl decode) .none rfl hb (Mem.not_envMeets_zero _ _), rfl⟩
  obtain ⟨w, hw, hE⟩ := xor_body "lffi.c" 31 _ _ EnvSpec.any xF [] [] 64 [.mk 64 0] [] 0 0 m0 m0 [.int 0] a' m₃ bs
    decode hb
  simp only [List.cons.injEq, VerifiedCC.C.AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at hw
  subst hw
  obtain ⟨s₂, ⟨x, k, rfl, hk, hx⟩, h2⟩ := exec_star hE
  have hf : RetFacts LX a' 8 := by
    obtain ⟨hfn, -, hrd⟩ := bindParams_act hb
    unfold RetFacts
    rw [hfn, hrd]
    exact ⟨rfl, xor_not_noreturn _ _ xF rfl rfl rfl, .ulong, rfl, rfl⟩
  obtain ⟨hw₃, hc₃⟩ := bindParams_freeAll hb (fnMem_minv _) (fnMem_closed _)
  rw [← hk] at hw₃ hc₃
  have hs : CallerStack (recordEv [] (.callIn 64 [.mk 64 0] [] 0 0)) := CallIn.callerStack_recordEv (stk := []) trivial _
  obtain ⟨l, s', h3⟩ := ret_has_step (log := [] ++ [.callIn 64 [.mk 64 0] [] 0 0]) (E := EnvSpec.any) (x := x)
    hs hf hw₃ ⟨_, expose_int_done hc₃⟩
  have hres : (m₃.freeAll k.scopes).SharedResolved :=
    (noSharedObj_freeAll _ (noSharedObj_bind hb fun b blk hb' _ => by
      obtain ⟨rfl, rfl⟩ := fnMem_block hb'; rfl)).resolved
  obtain ⟨-, rfl⟩ | ⟨sn, m₃', m₄, rfl, hx', hr, -, rfl⟩ := ret_step hs hf ⟨_, expose_int_done hc₃⟩ h3
  · exfalso
    cases h3 with
    | retOutMemRefused _ hd' => exact nomatch hf.1.symm.trans hd'
    | retOutRefused _ _ _ _ hr'' =>
      obtain ⟨-, -, rk, hret, hsz⟩ := hf
      exact hr'' ⟨_, _, _, _, by rw [hret]; exact .val (.int hsz), expose_int_done hc₃, .done hres⟩
  rw [expose_int_eq hc₃ hx'] at hr
  obtain rfl := hr.eq_of_resolved hres
  rw [hx] at h3
  have h3' : (openLTS LX EnvSpec.any).step (.ret (.int x) k a' (recordEv [] (.callIn 64 [.mk 64 0] [] 0 0)) m₃,
      [] ++ [.callIn 64 [.mk 64 0] [] 0 0]) (some (.retOut (some (.mk 64 (0 ^^^ xorConst))) sn))
      (_, [.callIn 64 [.mk 64 0] [] 0 0, .retOut (some (.mk 64 (0 ^^^ xorConst))) sn]) := ⟨h3, rfl⟩
  have hstar := Star.step h1 (Star.trans h2 (Star.single h3'))
  simp only [Option.toList_some, List.nil_append, List.cons_append] at hstar
  exact ⟨sn, _, hstar, _, _, rfl⟩

/-- **A wrong specification is rejected**: `lffi_xor` does not implement
the identity, so `lffi_xor_spec` is not vacuous. -/
theorem lffi_xor_not_id : ¬ CImplements LX EnvSpec.any xSym idSpec := by
  intro hI
  obtain ⟨hT, -⟩ := hI [] m0 [] 64 [.mk 64 0] [] 0 0 trivial (fnMem_minv _)
    (fun _ h => by cases h; exact fnMem_closed _) symAddr ⟨_, .nil, trivial⟩ trivial admits
  obtain ⟨sn, c, hst, stk', m', hc⟩ := runs
  obtain ⟨w, hw, hr⟩ := hT.ret [] _ sn c stk' m' hst rfl hc
  simp only [List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at hw
  subst hw
  simp [xorConst] at hr

end NonVacuity

end Xor

end VerifiedCC.CallInTests
