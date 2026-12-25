/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCCSpec.C.Step
import VerifiedCC.C.SemTestsR4
import VerifiedCC.C.SemTestsVolRMW
import VerifiedCC.C.VolChecks

/-!
# Semantics tests of GNU inline assembly

One or more tests per rule of docs/C-SEMANTICS.md, *Inline assembly*
(`Step.asmS`, `Step.asmNext`, `Step.asmEnter`, `Step.asmS0`,
`Step.asmConflictUB`, `Step.asmVolRMWConflictUB` (and their `Tmps` forms under a call's temporaries), `Step.asmUB`, `Step.asmS0UB`, `Step.asmRet`,
`Step.asmStoreUB`, `Step.asmStep`, `Step.asmIdle`, `Step.asmBad`,
`AsmViolation`, `Mem.AsmOps`, `Mem.AsmBadOps`, `AsmArgs`, `recordEv`,
`ContractOK`). Like `SemTests.lean`, they import only the definitions
(and the earlier tests' fixtures: `asm_callback_linked` reuses
`SemTestsR4`'s two units); `SemTestsAsmFrontend.lean` checks the AST the
pinned frontend gives.

The memory has three `int` objects: `x` (block 0, at 16, holding 7), `y`
(block 1, at 32, holding 5), both private, and `g` (block 2, at 48),
shared with the environment and exposed.
-/

namespace VerifiedCC.C.SemTestsAsm

open LeanCFrontend LeanCFrontend.Ast

abbrev T : Target := Target.x86_64_linux

def L : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [] }

def intTy : QualType := .mk (.int .int) {} none
def boolTy : QualType := .mk (.int .bool) {} none
def cintTy : QualType := .mk (.int .int) { const := true } none

/-- An lvalue and an rvalue of type `t` (their nodes do not matter to the
rules: operands are given evaluated). -/
def lv (t : QualType) : Ast.Expr := .mk (.var (.global "x")) t .lvalue default
def rv (t : QualType) : Ast.Expr := .mk (.intConst 0) t .rvalue default

/-- The little-endian bytes of the `int` `v`. -/
def intBytes (v : Nat) : Nat → AByte := fun i => if i < 4 then .int ((BitVec.ofNat 32 v).extractLsb' (8 * i) 8) else .undef

/-- The declared type of a four-byte object of kind `k`: `int`, `const int`
for a read-only one. -/
def intOf : BlockKind → DeclTy
  | .object w => SemTests.fixTy (SemTests.fxQ .int { const := !w })
  | _ => .untyped

/-- A four-byte object at `addr`, of declared type `ty` (by default the
`int` of its kind). -/
def blkAt (addr : Nat) (contents : Nat → AByte) (shared : Bool := false) (alive : Bool := true)
    (kind : BlockKind := .object true) (ty : DeclTy := intOf kind) : Block :=
  { size := 4, align := 4, contents, alive, addr := some addr, exposed := shared, born := 0,
    died := if alive then none else some 0, shared, kind, owner := .unit, ty }

/-- `x` (block 0), `y` (block 1), `g` (block 2, shared). `x` may be dead
or read-only for the undefined cases. -/
def mem (xAlive : Bool := true) (xKind : BlockKind := .object true) : Mem :=
  { blocks := fun b => if b = 0 then some (blkAt 16 (intBytes 7) false xAlive xKind)
      else if b = 1 then some (blkAt 32 (intBytes 5))
      else if b = 2 then some (blkAt 48 (intBytes 0) true) else none,
    next := 3, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- Revealing addresses keeps every block's declared type, so its
volatile bits. -/
theorem revealMore_ty {m m₀ : Mem} (h : Mem.RevealMore m m₀) :
    ∀ {b blk}, m₀.blocks b = some blk → ∃ blk', m.blocks b = some blk' ∧ blk'.ty = blk.ty := by
  induction h with
  | refl => exact fun hb => ⟨_, hb, rfl⟩
  | @step _ _ _ b' _ hr _ ih =>
    intro b blk hb
    obtain ⟨blk'', h1, h2⟩ := ih hb
    cases hr with
    | known => exact ⟨_, h1, h2⟩
    | fresh hb' =>
      by_cases hbb : b = b'
      · subst hbb; simp only [Mem.update, ↓reduceIte, Option.some.injEq] at h1; subst h1; exact ⟨_, hb', h2⟩
      · exact ⟨blk'', by simpa [Mem.update, hbb] using h1, h2⟩
  | dead hr _ ih =>
    intro b blk hb
    obtain ⟨blk'', h1, h2⟩ := ih hb
    cases hr with
    | @fresh b' _ _ _ _ hb' =>
      by_cases hbb : b = b'
      · subst hbb; simp only [Mem.update, ↓reduceIte, Option.some.injEq] at h1; subst h1; exact ⟨_, hb', h2⟩
      · exact ⟨blk'', by simpa [Mem.update, hbb] using h1, h2⟩
    | _ => exact ⟨_, h1, h2⟩

/-- No block of `mem` has a volatile bit (each is a plain `int`), and an
operand `lv t` names no object of `L` (no unit): no access touches, with
more addresses revealed, a volatile bit (`Step.asmVolUB`). -/
theorem lv_no_touch {a : Act} {t : QualType} {x : Bool} {kd : BlockKind} {m₀ : Mem} {b : BlockId} {blk : Block}
    {off n : Nat} (hm : Mem.RevealMore (mem x kd) m₀) (hb : m₀.blocks b = some blk) :
    ¬ VolTouch ⟨L, a⟩ (some (lv t)) blk off n (fun _ => 255) := by
  intro hv
  have hv' : blk.VolBits off n (fun _ => 255) := hv
  obtain ⟨blk', hb', hty⟩ := revealMore_ty hm hb
  have h0 : blk'.volFree = true := by
    rcases b with _ | _ | _ | b <;> simp [mem] at hb' <;> subst hb' <;>
      first | rfl | (cases kd with | object w => cases w <;> rfl | function => rfl)
  have h1 : blk.volFree = true := by rw [← h0]; simp only [Block.volFree, hty]
  exact Block.not_volBits_of_volFree h1 _ _ _ hv'

/-- Constraints and operands. -/
def cR : AsmConstraint := { places := [.reg .r] }
def cM : AsmConstraint := { places := [.mem] }
def oR (mode : AsmOutputMode) : AsmOutput := { mode, constraint := cR }
def oM : AsmOutput := { mode := .write, constraint := cM }
def iR : AsmInput := { constraint := cR }
def iM : AsmInput := { constraint := cM }

def mkInfo (outs : Array AsmOutput) (ins : Array AsmInput) (clobbers : Array String := #[]) : AsmInfo :=
  { template := "", volatile := true, outputs := outs, inputs := ins, clobbers }

/-- Two blocks: `asm ("addl %1, %0" : "+r"(x) : "r"(y))`, and the same
with a `"memory"` clobber. -/
def addInfo : AsmInfo := mkInfo #[oR .readWrite] #[iR]
def addMemInfo : AsmInfo := mkInfo #[oR .readWrite] #[iR] #["memory"]

theorem placed {m : Mem} {b : BlockId} {bk : Block} {a : Nat} {pl : BlockId → Nat} (hb : m.blocks b = some bk)
    (ha : bk.addr = some a) (h : m.Consistent pl) : pl b = a :=
  (h.1 b bk hb).2.2.2 a ha

theorem aligned {m : Mem} {b : BlockId} {bk : Block} {a al : Nat} (hb : m.blocks b = some bk) (ha : bk.addr = some a)
    (hal : a % al = 0) : m.Aligned (.blk b 0 .whole) al := fun _ hc => by
  simp only [Mem.locOf, Ptr.loc, placed hb ha hc.1]; exact hal

theorem exposeInts (m : Mem) : ∀ l : List (BitVec 8), Mem.ExposeFrags m (l.map .int) m
  | [] => .nil
  | _ :: l => .other (fun _ _ h => by cases h) (exposeInts m l)

theorem resolveX : (mem).Resolve (.blk 0 0 .whole) 4 4 0 0 := .blk rfl rfl rfl (by decide) (aligned rfl rfl (by decide))
theorem resolveY : (mem).Resolve (.blk 1 0 .whole) 4 4 1 0 := .blk rfl rfl rfl (by decide) (aligned rfl rfl (by decide))

/-- Every block of `mem` is placed. -/
theorem mem_placed (x : Bool) (kd : BlockKind) : (mem x kd).AllPlaced := by
  intro b blk hb
  rcases b with _ | _ | _ | b <;> simp [mem] at hb <;> (subst hb; rfl)

theorem bytesX : Mem.getBytes (blkAt 16 (intBytes 7)) 0 (Chunk.int 4 true).size =
    ([7, 0, 0, 0] : List (BitVec 8)).map .int := by decide

theorem loadX : (mem).Load (.int 4 true) 4 (.blk 0 0 .whole) 0 0 mem (.int 7) :=
  .mk resolveX rfl (by rw [show (mem).commit (.blk 0 0 .whole) true = mem from rfl]; simp only [mem]
                       rw [bytesX]; exact .int (exposeInts _ [7, 0, 0, 0]) rfl)

theorem share_none {info : AsmInfo} {roots : List Val} {m : Mem} (h : asmMemory info = false) :
    AsmShare (asmMemory info) roots m m := h ▸ .none

/-- Reads alone never conflict. -/
theorem nc_reads {fs : List Footprint} (h : ∀ f ∈ fs, ∀ t ∈ f, t.write = false) : NoConflict fs := by
  intro i j f g _ hi hj ⟨x, hx, y, hy, _, hw⟩
  have hf := h f (List.mem_of_getElem? hi) x hx
  have hg := h g (List.mem_of_getElem? hj) y hy
  rcases hw with hw | hw <;> simp_all

theorem disj_nil : AsmDisjoint [] := fun _ _ _ _ _ h => by simp at h

/-- At most one output stored to: nothing can overlap. -/
theorem disj_le1 {ws : List Touch} (h : ws.length ≤ 1) : AsmDisjoint ws := by
  intro i j _ _ hij hi hj
  have := (List.getElem?_eq_some_iff.1 hi).1; have := (List.getElem?_eq_some_iff.1 hj).1
  omega

/-- A block stores at most once per output. -/
theorem asmArgs_ws_len {T cs es m items m' ins vals rs ds xs ws roots}
    (h : AsmArgs T cs es m items m' ins vals rs ds xs ws roots) : ws.length ≤ (items.filter (·.output)).length := by
  induction h with
  | nil => simp
  | @outW _ it items _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr _ _ _ _ _ _ ih
  | @outRW _ it items _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr _ _ _ _ _ _ _ ih =>
    have ho : it.output = true := by simp only [AsmItem.regOut, Bool.and_eq_true] at hr; exact hr.1.1
    simp only [List.filter_cons, ho, if_true, List.length_cons]; omega
  | @outMem _ it items _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih
  | @inVal _ it items _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih
  | @inMem _ it items _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [List.filter_cons, List.length_cons]; split <;> (try simp only [List.length_cons]) <;> omega

/-- Blocks with at most one output have no overlapping outputs. -/
theorem disj_one {T cs es m items} (h : (items.filter (·.output)).length ≤ 1) :
    ∀ m₁ args vals regs ds xs ws roots, AsmArgs T cs es m items m₁ args vals regs ds xs ws roots → AsmDisjoint ws :=
  fun _ _ _ _ _ _ _ _ ha => disj_le1 (Nat.le_trans (asmArgs_ws_len ha) h)

theorem disj_single (t : Touch) : AsmDisjoint [t] := by
  intro i j _ _ hij hi hj
  match i, j, hi, hj with
  | 0, 0, _, _ => exact absurd rfl hij

/-- Nothing evaluated before: no conflict to check. -/
theorem nc_none (n : Nat) (r : RExpr) :
    ∀ (j : Nat) (r' : RExpr), (List.replicate n (none : Option RExpr))[j]? = some (some r') →
      ¬ Conflict r.touched r'.touched := by
  intro j r' h; have := List.mem_of_getElem? h; simp at this

/-- Revealing more addresses keeps every block already placed. -/
theorem revealMore_keep {m m₀ : Mem} (h : Mem.RevealMore m m₀) :
    ∀ {b blk}, m.blocks b = some blk → blk.addr.isSome = true → m₀.blocks b = some blk := by
  induction h with
  | refl => exact fun hb _ => hb
  | step hr _ ih =>
    intro b blk hb ha
    apply ih _ ha
    cases hr with
    | known => exact hb
    | fresh hb' _ hn _ =>
      simp only [Mem.update]
      split
      · subst_vars; rw [hb] at hb'; cases hb'; simp [hn] at ha
      · exact hb
  | dead hr _ ih =>
    intro b blk hb ha
    apply ih _ ha
    cases hr with
    | fresh hb' _ hn _ =>
      simp only [Mem.update]
      split
      · subst_vars; rw [hb] at hb'; cases hb'; simp [hn] at ha
      · exact hb
    | _ => exact hb

/-- Two outputs at different positions make two outputs. -/
theorem two_outputs : ∀ (items : List AsmItem) (i j : Nat) (it jt : AsmItem), i ≠ j → items[i]? = some it →
    items[j]? = some jt → it.output = true → jt.output = true → 2 ≤ (items.filter (·.output)).length := by
  have one : ∀ (xs : List AsmItem) (j : Nat) (jt : AsmItem), xs[j]? = some jt → jt.output = true →
      1 ≤ (xs.filter (·.output)).length := fun xs _ _ hj ho =>
    List.length_pos_of_mem (List.mem_filter.2 ⟨List.mem_of_getElem? hj, ho⟩)
  intro items
  induction items with
  | nil => intro i _ _ _ _ hi; simp at hi
  | cons x xs ih =>
    intro i j it jt hij hi hj hoi hoj
    rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hij
    · simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj; subst hi
      have := one xs j jt hj hoj; simp only [List.filter_cons, hoi, if_true, List.length_cons]; omega
    · simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj; subst hj
      have := one xs i it hi hoi; simp only [List.filter_cons, hoj, if_true, List.length_cons]; omega
    · simp only [List.getElem?_cons_succ] at hi hj
      have := ih i j it jt (fun h => hij (by rw [h])) hi hj hoi hoj
      simp only [List.filter_cons]; split <;> (try simp only [List.length_cons]) <;> omega

/-- Blocks with at most one output have no overlapping register outputs. -/
theorem outsDisj_le1 {T es m items} (h : (items.filter (·.output)).length ≤ 1) : AsmOutsDisjoint T es m items := by
  intro i j it jt _ _ _ _ _ _ _ _ _ _ _ _ hij hi hj hri hrj
  have hoi : it.output = true := by simp only [AsmItem.regOut, Bool.and_eq_true] at hri; exact hri.1.1
  have hoj : jt.output = true := by simp only [AsmItem.regOut, Bool.and_eq_true] at hrj; exact hrj.1.1
  have := two_outputs items i j it jt hij hi hj hoi hoj; omega

theorem nc_single (f : Footprint) : NoConflict [f] := by
  intro i j _ _ hij hi hj
  match i, j, hi, hj with
  | 0, 0, _, _ => exact absurd rfl hij

/-- The operands of `addInfo` have a meaning. -/
theorem addInfo_ok (p : Ptr) (fp : Footprint) (v : Val) (fp' : Footprint) :
    AsmItemsOK T #[] #[] (asmItems addInfo #[lv intTy] #[rv intTy] [.loc p fp, .val v fp']) := by
  intro it hit
  simp [asmItems, addInfo, mkInfo, oR] at hit
  rcases hit with rfl | rfl
  · exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ⟨h, _⟩ => by simp at h,
      fun ⟨h, _⟩ => by simp only [AsmItem.regOut] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by simp [AsmItem.regOut] at h, fun _ => rfl, fun ⟨_, h⟩ => by simp at h⟩

/-! ### Starting a block: its operands, in any order -/

/-- **Any operand may be evaluated first** (they are unsequenced): the
output `x`, or the input `y`. -/
theorem asm_start_any (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L E log (.stmt (.asm addInfo #[lv intTy] #[rv intTy]) k a stk mem) none
      (.expr (.src (lv intTy)) (.asmOp addInfo #[lv intTy] #[rv intTy] [none, none] 0) k a stk mem) ∧
    Step L E log (.stmt (.asm addInfo #[lv intTy] #[rv intTy]) k a stk mem) none
      (.expr (.src (rv intTy)) (.asmOp addInfo #[lv intTy] #[rv intTy] [none, none] 1) k a stk mem) :=
  ⟨.asmS rfl, .asmS rfl⟩

/-- **The next operand**: once `x` designates its object, `y` is
evaluated, and the evaluation of `x` is kept with its footprint. -/
theorem asm_next (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L E log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp addInfo #[lv intTy] #[rv intTy] [none, none] 0) k a stk mem) none
      (.expr (.src (rv intTy))
        (.asmOp addInfo #[lv intTy] #[rv intTy] [some (.loc (.blk 0 0 .whole) []), none] 1) k a stk mem) :=
  .asmNext rfl (nc_none 2 _) rfl rfl

/-- **The block starts**, every operand evaluated: it receives `x`'s
current value 7 (a read-write register output) and `y`'s value 5, as
32-bit ABI values; nothing is shared (no `"memory"` clobber); its
register output will be stored to `x`. The event is recorded for the
nearest pending frame below it (`recordEv`), here an external call. -/
theorem asm_rw_enter (log : List Event) (k : Cont) (a : Act) (f : String) (args : List AbiVal)
    (rt : QualType) (e : RExpr) (c : ExprCont) (k' : Cont) (a' : Act) :
    Step L .any log (.expr (.val (.int 5) [])
        (.asmOp addInfo #[lv intTy] #[rv intTy] [some (.loc (.blk 0 0 .whole) []), none] 1) k a
        [.pending f args [] rt e c k' a'] mem)
      (some (.asm addInfo [some (.mk 32 7), some (.mk 32 5)]))
      (.wait [.asm addInfo [some (.mk 32 7), some (.mk 32 5)] [] [] [(.blk 0 0 .whole, intTy)] k a,
        .pending f args [.asm addInfo [some (.mk 32 7), some (.mk 32 5)]] rt e c k' a'] (asmKill [] mem).pushView) :=
  .asmEnter (rs := [.loc (.blk 0 0 .whole) [], .val (.int 5) []]) rfl rfl (addInfo_ok _ _ _ _) .refl (mem_placed _ _)
    (.outRW rfl rfl rfl rfl rfl loadX (.int rfl) (.inVal rfl rfl (.int rfl) .nil))
    (nc_reads (by simp [asmFootprints, asmItems, addInfo, mkInfo, RExpr.touched]))
    (disj_single _) (share_none (by simp [asmMemory, addInfo, mkInfo])) trivial

/-! ### The end of a block: register outputs are stored -/

/-- **The register output is stored after the block**: `asmRet` with the
value 12 stores it to `x`, whose bytes are then 12's, and the statement
after the `asm` runs. -/
theorem asm_ret_stores (log : List Event) (k : Cont) (a : Act) (ins : List (Option AbiVal)) :
    ∃ m', Step L .any log (.wait [.asm addInfo ins [] [] [(.blk 0 0 .whole, intTy)] k a] mem)
      (some (.asmRet [.mk 32 12] [] none)) (.stmt .null k a [] m') ∧
      (m'.blocks 0).map (fun b => Mem.getBytes b 0 4) = some (([12, 0, 0, 0] : List (BitVec 8)).map .int) :=
  ⟨_, .asmRet trivial .nil (.cons (OfAbi.int (n := 4) (by decide) rfl rfl) .nil)
    (.cons rfl (.mk resolveX rfl (by writable_bytes) rfl) .nil), by decide⟩

/-- `asm ("" : "=r"(b))` for a `_Bool b`. -/
def boolInfo : AsmInfo := mkInfo #[oR .write] #[]

/-- **An output value that is not one of its type is the environment's
violation**: a `_Bool` output of 2 (the ABI asks 0 or 1) steps only to
`envWrong`. -/
theorem asm_bool_out_bad (log : List Event) (k : Cont) (a : Act) :
    Step L .any log (.wait [.asm boolInfo [none] [] [] [(.blk 0 0 .whole, boolTy)] k a] mem)
      (some (.asmRet [.mk 8 2] [] none)) .envWrong ∧
    ∀ s', Step L .any log (.wait [.asm boolInfo [none] [] [] [(.blk 0 0 .whole, boolTy)] k a] mem)
      (some (.asmRet [.mk 8 2] [] none)) s' → s' = .envWrong := by
  have hno : ∀ cs es m m₂ vs, ¬ OfAbiList T cs es m [boolTy.ty] [.mk 8 2] m₂ vs := by
    intro cs es m m₂ vs h
    cases h with
    | cons h _ =>
      generalize hav : AbiVal.mk 8 2 = av at h
      cases h with
      | int hk => exact hk rfl
      | bool hv => cases hav; exact absurd hv (by decide)
  refine ⟨.asmBad ⟨by simp [AbiVal.isUnread], .inr ⟨_, .nil, .inr (.inr fun ⟨m₂, vs, h⟩ => hno _ _ _ m₂ vs h)⟩⟩, fun s' h => ?_⟩
  cases h with
  | envPlaceUB h => cases h
  | asmRet _ _ hv => exact (hno _ _ _ _ _ hv).elim
  | asmStoreUB _ _ hv => exact (hno _ _ _ _ _ hv).elim
  | asmRetVolUB _ _ hv => exact (hno _ _ _ _ _ hv).elim
  | asmBad => rfl
  | envBad h => exact h.elim

/-- **No block has labels** (`asm goto` is rejected by the frontend): an
end that continues at a label is a violation, and nothing else. -/
theorem asm_label_bad (log : List Event) (k : Cont) (a : Act) :
    Step L .any log (.wait [.asm addInfo [] [] [] [(.blk 0 0 .whole, intTy)] k a] mem)
      (some (.asmRet [.mk 32 1] [] (some 0))) .envWrong ∧
    ∀ s', Step L .any log (.wait [.asm addInfo [] [] [] [(.blk 0 0 .whole, intTy)] k a] mem)
      (some (.asmRet [.mk 32 1] [] (some 0))) s' → s' = .envWrong := by
  refine ⟨.asmBad ⟨by simp [AbiVal.isUnread], .inr ⟨_, .nil, .inr (.inl (by simp))⟩⟩, fun s' h => ?_⟩
  cases h with
  | envPlaceUB h => cases h
  | asmBad => rfl
  | envBad h => exact h.elim

/-! ### The memory a block may access -/

/-- The memory after a write of `v` to `x`'s byte 0. -/
def memX (v : BitVec 8) : Mem := (mem).update 0 (Mem.setBytes (blkAt 16 (intBytes 7)) 0 [.int v])

/-- **A memory output's object may be written**: `asm ("" : "=m"(x))`
writes `x`'s first byte, inside its region. -/
theorem asm_mem_out_write_ok :
    Mem.AsmOps (fun _ => False) false [⟨0, 0, 4, true, false⟩] mem [.write 16 1] (memX 1) :=
  .write (b := 0) (blk := blkAt 16 (intBytes 7)) (base := 16)
    (.inl ⟨_, List.mem_singleton_self _, rfl, fun _ => rfl, rfl, rfl, rfl, by decide, by decide⟩) .nil

/-- **A memory input's object is read-only to the block**: writing it is
outside its permissions, a violation. -/
theorem asm_mem_in_write_bad :
    Mem.AsmBadOps (fun _ => False) false [⟨0, 0, 4, false, false⟩] mem [.write 16 1] :=
  .writeBad fun b blk base h => by
    rcases h with ⟨r, hr, -, hw, -⟩ | ⟨h, -⟩
    · simp at hr; subst hr; exact absurd (hw rfl) (by decide)
    · cases h

/-- Nothing is reachable from no root but the shared `g`. -/
theorem closure_mem : Mem.ExposeClosure [] mem mem := .done fun b blk hr hb => by
  obtain ⟨-, ⟨blk', hb', he⟩ | ⟨v, hv, -⟩ | ⟨b', blk', i, hb', -, hsh, hi, ⟨p, hw, -⟩⟩⟩ := hr
  · rw [hb] at hb'; cases hb'
    by_cases h0 : b = 0
    · subst h0; simp [mem, blkAt] at hb; subst hb; simp at he
    by_cases h1 : b = 1
    · subst h1; simp [mem, blkAt] at hb; subst hb; simp at he
    by_cases h2 : b = 2
    · subst h2; simp [mem, blkAt] at hb; subst hb; rfl
    · simp [mem, h0, h1, h2] at hb
  · cases hv
  · by_cases h2 : b' = 2
    · subst h2; simp [mem, blkAt] at hb'; subst hb'
      exact absurd hi (by simp)
    · by_cases h0 : b' = 0
      · subst h0; simp [mem, blkAt] at hb'; subst hb'; simp at hsh
      by_cases h1 : b' = 1
      · subst h1; simp [mem, blkAt] at hb'; subst hb'; simp at hsh
      · simp [mem, h0, h1, h2] at hb'

/-- **A memory input's object may be read**: the block sees `x`'s byte 7. -/
theorem asm_mem_in_read_ok :
    Mem.AsmOps (fun _ => False) false [⟨0, 0, 4, false, false⟩] mem [.read 16 7] mem :=
  .read (b := 0) (blk := blkAt 16 (intBytes 7)) (base := 16)
    (.inl ⟨_, List.mem_singleton_self _, rfl, nofun, rfl, rfl, rfl, by decide, by decide⟩)
    (exposeInts _ [7]) (.inl rfl) .none .nil

theorem sharedG : Mem.SharedAt mem 48 2 (blkAt 48 (intBytes 0) true) 48 :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

/-- **Without `"memory"`, shared memory is out of reach**: a block with
no memory operand writing `g`, shared with the environment, breaks its
permissions. -/
theorem asm_nomem_write_shared_bad : Mem.AsmBadOps (fun _ => False) false [] mem [.write 48 1] :=
  .writeBad fun b blk base h => by
    rcases h with ⟨r, hr, -⟩ | ⟨h, -⟩
    · cases hr
    · cases h

/-- **With `"memory"`, it is not**: the same write is permitted. -/
theorem asm_memory_write_shared_ok :
    ∃ m', Mem.AsmOps (fun _ => False) (asmMemory addMemInfo) [] mem [.write 48 1] m' :=
  ⟨_, .write (.inr ⟨by simp [asmMemory, addMemInfo, mkInfo], sharedG, fun _ => (by writable_bytes)⟩) .nil⟩

/-- **Without `"memory"`, no allocation**: a block without the clobber
cannot allocate (a system call that maps memory), and doing so is a
violation. -/
theorem asm_nomem_alloc_bad (m' : Mem) :
    ¬ Mem.AsmOps (fun _ => False) false [] mem [.alloc 4096 8] m' ∧
    Mem.AsmBadOps (fun _ => False) false [] mem [.alloc 4096 8] :=
  by
    refine ⟨fun h => ?_, .allocBad (.inl rfl)⟩
    cases h with
    | alloc h => cases h

/-- **Input and output touch no memory**: a block without `"memory"` may
write a byte to a file (a `write` system call), which is in the trace. -/
theorem asm_output_io_ok : Mem.AsmOps (fun _ => False) false [] mem [.output 1 65] mem := .output .nil

/-! ### Undefined behaviour -/

/-- **Conflicting operands** (C11 6.5p2): an input that writes `x`
(`"r"(x = 1)`) while the output `x` was read (a read touch in its
footprint) is undefined as soon as both are made. -/
theorem asm_conflict_ub (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L E log (.expr (.val (.int 1) [⟨true, 0, 0, 4, false, false, false, .plain⟩])
      (.asmOp addInfo #[lv intTy] #[rv intTy] [some (.loc (.blk 0 0 .whole) [⟨false, 0, 0, 4, false, false, false, .plain⟩]), none] 1) k a stk mem)
      none .wrong :=
  .asmConflictUB (j := 0) (r' := .loc (.blk 0 0 .whole) [⟨false, 0, 0, 4, false, false, false, .plain⟩]) rfl
    ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, Iff.rfl⟩⟩, .inl rfl⟩

/-- **The same conflict under a call's temporaries** (C2-int): in an
operand holding a call whose result is returned in memory, the operand's
evaluation runs under the call's temporaries (`ExprCont.tmps`), and the
conflict is undefined there too, before the operand's evaluation ends
(`Step.asmConflictTmpsUB`). -/
theorem asm_conflict_tmps_ub (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (stk : List Frame)
    (bs : List BlockId) :
    Step L E log (.expr (.val (.int 1) [⟨true, 0, 0, 4, false, false, false, .plain⟩])
      (.tmps bs (.asmOp addInfo #[lv intTy] #[rv intTy]
        [some (.loc (.blk 0 0 .whole) [⟨false, 0, 0, 4, false, false, false, .plain⟩]), none] 1)) k a stk mem)
      none .wrong :=
  .asmConflictTmpsUB ⟨0, .loc (.blk 0 0 .whole) [⟨false, 0, 0, 4, false, false, false, .plain⟩], rfl,
    ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, Iff.rfl⟩⟩, .inl rfl⟩⟩

/-- **And under nested temporaries**: `ExprCont.asmConflict` looks
through every layer of `ExprCont.tmps` to the operand's continuation. -/
theorem asm_conflict_tmps_nested_ub (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (stk : List Frame)
    (bs bs' : List BlockId) :
    Step L E log (.expr (.val (.int 1) [⟨true, 0, 0, 4, false, false, false, .plain⟩])
      (.tmps bs (.tmps bs' (.asmOp addInfo #[lv intTy] #[rv intTy]
        [some (.loc (.blk 0 0 .whole) [⟨false, 0, 0, 4, false, false, false, .plain⟩]), none] 1))) k a stk mem)
      none .wrong :=
  .asmConflictTmpsUB ⟨0, .loc (.blk 0 0 .whole) [⟨false, 0, 0, 4, false, false, false, .plain⟩], rfl,
    ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, Iff.rfl⟩⟩, .inl rfl⟩⟩

/-- `asm ("" : "+r"(x) : "r"(...), "r"(...))`. -/
def add3Info : AsmInfo := mkInfo #[oR .readWrite] #[iR, iR]

/-- **No operand starts after a conflict**: once the input that writes
`x` conflicts with the output read before it, the third operand is not
evaluated (`asmNext` asks for no conflict); the state is undefined
(`asmConflictUB`). -/
theorem asm_conflict_no_next (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (stk : List Frame)
    (j : Nat) (e : Ast.Expr) :
    ¬ Step L E log (.expr (.val (.int 1) [⟨true, 0, 0, 4, false, false, false, .plain⟩])
      (.asmOp add3Info #[lv intTy] #[rv intTy, rv intTy]
        [some (.loc (.blk 0 0 .whole) [⟨false, 0, 0, 4, false, false, false, .plain⟩]), none, none] 1) k a stk mem) none
      (.expr (.src e) (.asmOp add3Info #[lv intTy] #[rv intTy, rv intTy]
        [some (.loc (.blk 0 0 .whole) [⟨false, 0, 0, 4, false, false, false, .plain⟩]), some (.val (.int 1) [⟨true, 0, 0, 4, false, false, false, .plain⟩]), none]
        j) k a stk mem) := by
  intro h
  cases h with
  | asmNext _ hn =>
    exact hn 0 _ rfl (by
      exact ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, Iff.rfl⟩⟩, .inl rfl⟩)
  | call _ hc => cases hc <;> (have hp := ‹Plug _ _ _ _›; cases hp)

/-- `asm ("" : "=r"(x))`. -/
def outInfo : AsmInfo := mkInfo #[oR .write] #[]

theorem outInfo_ok : AsmItemsOK T #[] #[] (asmItems outInfo #[lv intTy] #[] [.loc (.blk 0 0 .whole) []]) := by
  intro it hit
  simp [asmItems, outInfo, mkInfo, oR] at hit
  subst hit
  exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide)⟩

/-- `x` of GCC's 40-bit integer type (`__typeof__((0, s.a))` for a
40-bit field `a`). -/
def bitsTy : QualType := .mk (.int (.bits true 40)) {} none

/-- **A register output of a `bits` type is refused**: the block could
never give back its value (`OfAbi` reads no `bits` type), so every end
would be a violation; the block has no meaning instead (stuck). -/
theorem asm_bits_out_refused : ¬ AsmItemsOK T #[] #[] (asmItems outInfo #[lv bitsTy] #[] [.loc (.blk 0 0 .whole) []]) := by
  intro h
  have := (h _ (List.mem_singleton_self _)).1 (by decide)
  exact absurd this.2.2 (by decide)

/-- **So a block with a `bits` register output is stuck**: it neither
starts nor is undefined (`Step.asmEnter` and `Step.asmUB` ask
`AsmItemsOK`). -/
theorem asm_bits_out_stuck (log : List Event) (k : Cont) (a : Act) (stk : List Frame) (l : Option Event)
    (s' : State) :
    ¬ Step L .any log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp outInfo #[lv bitsTy] #[] [none] 0) k a stk mem) l s' := by
  intro h
  have hbad : ∀ {rs : List RExpr}, [none].set 0 (some (RExpr.loc (.blk 0 0 .whole) [])) = rs.map some →
      ¬ AsmItemsOK T #[] #[] (asmItems outInfo #[lv bitsTy] #[] rs) := by
    intro rs hh hok
    rcases rs with _ | ⟨_, _ | _⟩ <;> simp at hh
    subst hh
    have := (hok _ (List.mem_singleton_self _)).1 (by decide)
    exact absurd this.2.2 (by decide)
  cases h with
  | asmPlaceUB _ _ _ _ hn => exact hn ⟨_, .refl, mem_placed _ _⟩
  | asmVolUB _ _ he _ _ _ _ _ _ _ hb hv _ _ hrm =>
    have he' := Array.mem_of_getElem? he
    simp at he' <;> first | (subst he'; exact lv_no_touch hrm hb hv) | (rcases he' with rfl | rfl <;> exact lv_no_touch hrm hb hv)
  | alloca _ _ _ hp _ => cases hp
  | allocaUB _ hp _ _ _ => cases hp
  | exprStep _ hp hr => obtain ⟨_, hp⟩ := hp.plug; cases hp; cases hr
  | exprUB hp hr => cases hp; cases hr
  | exprUBSome hp hr => cases hp; cases hr <;> (try cases ‹BFRedex _ _ _›) <;> simp [RedInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed] at *
  | exprConflictUB hx => obtain ⟨_, _, _, _, _, hp, -⟩ := hx; cases hp
  | call _ hc => cases hc <;> (have hp := ‹Plug _ _ _ _›; cases hp)
  | trap _ hp => cases hp
  | vol _ hp hr => cases hp; cases hr
  | volUB hp hr => cases hp; cases hr
  | volRMW _ hp hv _ => cases hp; cases hv
  | asmVolRMWConflictUB _ hp hv => cases hp; cases hv
  | volRMWReadConflictUB _ hp hv _ => cases hp; cases hv
  | volRMWUB _ hp hr => cases hp; cases hr
  | callUB hp => cases hp
  | callPreUB hp | callPreCompUB hp => cases hp
  | stmtExprS _ hp => cases hp
  | stmtExprUB _ hp => cases hp
  | exprAggUB hp => cases hp
  | asmNext _ _ hj => have := List.mem_of_getElem? hj; simp [List.set] at this
  | asmConflictUB hj => have := List.mem_of_getElem? hj; simp at this
  | asmEnter _ hrs hok => exact hbad hrs hok
  | asmUB _ hrs hok => exact hbad hrs hok
  | atomic _ hp _ ha => cases hp; cases ha
  | atomicVol _ hp hv => cases hp; cases hv
  | atomicUB hp har | atomicVolUB hp har | atomicHitUB hp har => cases hp; cases har
  | atomicUBSome hp hu => cases hp; cases hu

/-- **An output whose object is dead** (C11 6.2.4p2, 6.3.2.1p1) is
undefined when the block would start. -/
theorem asm_dead_output_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L .any log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp outInfo #[lv intTy] #[] [none] 0) k a stk (mem false))
      none .wrong := by
  refine .asmUB (rs := [.loc (.blk 0 0 .whole) []]) rfl rfl outInfo_ok .refl (mem_placed _ _) (outsDisj_le1 (by decide)) ?_
  rintro ⟨m₁, args, vals, regs, ds, xs, ws, roots, m₂, ha, -⟩
  cases ha with
  | outW _ _ hres _ _ hr =>
    simp only [RExpr.loc.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    cases hr with
    | blk hb hal => simp only [mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [blkAt] at hal
  | outRW _ h => exact absurd h (by decide)
  | outMem _ h => exact absurd h (by vdecide)
  | inVal h => exact absurd h (by decide)
  | inMem h => exact absurd h (by decide)

/-- `asm ("" :: "r"(v))`. -/
def inInfo : AsmInfo := mkInfo #[] #[iR]

theorem inInfo_ok (v : Val) : AsmItemsOK T #[] #[] (asmItems inInfo #[] #[rv intTy] [.val v []]) := by
  intro it hit
  simp [asmItems, inInfo, mkInfo] at hit
  subst hit
  exact ⟨fun h => by simp [AsmItem.regOut] at h, fun _ => rfl, fun ⟨_, h⟩ => by simp at h⟩

/-- **An indeterminate input** has no ABI value: undefined
(restriction 2, as for an argument). -/
theorem asm_indet_input_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L .any log (.expr (.val .undef []) (.asmOp inInfo #[] #[rv intTy] [none] 0) k a stk mem) none .wrong := by
  refine .asmUB (rs := [.val .undef []]) rfl rfl (inInfo_ok _) .refl (mem_placed _ _) (outsDisj_le1 (by decide)) ?_
  rintro ⟨m₁, args, vals, regs, ds, xs, ws, roots, m₂, ha, -⟩
  cases ha with
  | outW h => exact absurd h (by vdecide)
  | outRW h => exact absurd h (by vdecide)
  | outMem h => exact absurd h (by decide)
  | inVal _ hres ht =>
    simp only [RExpr.val.injEq] at hres; obtain ⟨rfl, -⟩ := hres
    cases ht
  | inMem _ h => simp at h

/-- A contract whose precondition never holds (a block that needs what
the units never give it). -/
def neverSpec : EnvSpec := { asm := fun _ => { pre := fun _ _ _ => False } }

/-- **A block whose contract's precondition fails** is undefined
behaviour of the units, also with operands that could be passed. -/
theorem asm_pre_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L neverSpec log (.expr (.val (.int 5) []) (.asmOp inInfo #[] #[rv intTy] [none] 0) k a stk mem) none .wrong :=
  .asmUB (rs := [.val (.int 5) []]) rfl rfl (inInfo_ok _) .refl (mem_placed _ _) (outsDisj_le1 (by decide)) fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ => h

/-- **The same block without operands**: undefined at once. -/
theorem asm_s0_pre_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L neverSpec log (.stmt (.asm (mkInfo #[] #[]) #[] #[]) k a stk mem) none .wrong :=
  .asmS0UB rfl .refl (mem_placed _ _) fun ⟨_, _, h⟩ => h

/-- `mem` with one recorded mask, the address 96 (`Mem.retMasks`, #699).
A fixture of the projection, not a memory a return of `mem` reaches:
that return's mask would be `mem`'s shared bytes, 48 to 51. -/
def memM : Mem := { mem with retMasks := [fun a => a = 96] }

theorem memM_placed : memM.AllPlaced := by
  intro b blk hb
  rcases b with _ | _ | _ | b <;> simp [memM, mem] at hb <;> (subst hb; rfl)

/-- A trace whose past return's snapshot holds 0 at the shared address 96
and 5 at the private address 32. -/
def logPriv : List Event := [.callIn 64 [] [] 0 0, .retOut none fun a => if a = 96 then some 0 else if a = 32 then some 5 else none]

/-- A block whose precondition asks for a past return that showed 5 at 32. -/
def peekSpec : EnvSpec := { asm := fun _ => { pre := fun log _ _ => ∃ r s, Event.retOut r s ∈ log ∧ s 32 = some 5 } }

/-- **The precondition sees the projected history** (`Mem.histView`,
#699): the past return's private byte at 32 is masked, so the
precondition that asks for it fails, and the block is undefined. -/
theorem asm_pre_past_private_unseen (k : Cont) (a : Act) (stk : List Frame) :
    Step L peekSpec logPriv (.stmt (.asm (mkInfo #[] #[]) #[] #[]) k a stk memM) none .wrong := by
  refine .asmS0UB rfl .refl memM_placed ?_
  rintro ⟨m₂, hs, r, sn, hm, h32⟩
  have hs' : AsmShare false [] memM m₂ := hs
  cases hs'
  simp [Mem.histView, memM, logPriv, histViewOf, Event.eraseLog] at hm
  obtain ⟨-, rfl⟩ := hm
  simp [Snapshot.restrict] at h32

/-- `asm ("" : "=m"(x))`. -/
def memOutInfo : AsmInfo := mkInfo #[oM] #[]

/-- **A memory output that is read-only** (C11 6.7.3p6: `x` defined
`const`, its address cast) is undefined. -/
theorem asm_readonly_output_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L .any log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp memOutInfo #[lv intTy] #[] [none] 0) k a stk
      (mem true (.object false))) none .wrong := by
  refine .asmUB (rs := [.loc (.blk 0 0 .whole) []]) rfl rfl ?_ .refl (mem_placed _ _) (outsDisj_le1 (by decide)) ?_
  · intro it hit
    simp [asmItems, memOutInfo, mkInfo, oM] at hit
    subst hit
    exact ⟨fun h => absurd h (by vdecide), fun ⟨h, _⟩ => absurd h (by vdecide), fun _ => ⟨⟨_, rfl, by vdecide⟩, rfl⟩⟩
  · rintro ⟨m₁, args, vals, regs, ds, xs, ws, roots, m₂, ha, -⟩
    cases ha with
    | outW h => exact absurd h (by vdecide)
    | outRW h => exact absurd h (by vdecide)
    | outMem _ _ hres _ _ hr hb hw =>
      simp only [RExpr.loc.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
      cases hr
      simp only [mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [blkAt, Block.WritableBytes, Block.WritableAt, Block.isWritable] at hw
    | inVal h => exact absurd h (by decide)
    | inMem h => exact absurd h (by decide)

theorem resolveRO : (mem true (.object false)).Resolve (.blk 0 0 .whole) 4 4 0 0 :=
  .blk rfl rfl rfl (by decide) (aligned rfl rfl (by decide))

/-- **A read-only register output is undefined when it is stored**, not
before (C11 6.7.3p6: the modification is undefined): `asm ("" :
"=r"(*(int *)&x))` with `x` defined `const` starts, a return that stores
to `x` is undefined, and a trap, which stores nothing, is not. -/
theorem asm_readonly_reg_output_late (log : List Event) (k : Cont) (a : Act) :
    (∃ m', Step L .any log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp outInfo #[lv intTy] #[] [none] 0) k a []
        (mem true (.object false))) (some (.asm outInfo [none]))
        (.wait [.asm outInfo [none] [] [] [(.blk 0 0 .whole, intTy)] k a] m')) ∧
    Step L .any log (.wait [.asm outInfo [none] [] [] [(.blk 0 0 .whole, intTy)] k a] (mem true (.object false)))
      (some (.asmRet [.mk 32 1] [] none)) .wrong ∧
    Step L .any log (.wait [.asm outInfo [none] [] [] [(.blk 0 0 .whole, intTy)] k a] (mem true (.object false)))
      none .trapped := by
  refine ⟨⟨_, .asmEnter (rs := [.loc (.blk 0 0 .whole) []]) (xs := [[]]) rfl rfl outInfo_ok .refl (mem_placed _ _)
    (.outW (b := 0) (off := 0) rfl rfl rfl rfl rfl resolveRO .nil)
    (nc_reads (by simp [asmFootprints, asmItems, outInfo, mkInfo, RExpr.touched])) (disj_single _)
    (share_none (by simp [asmMemory, outInfo, mkInfo])) trivial⟩,
    .asmStoreUB trivial .nil (.cons (OfAbi.int (n := 4) (by decide) rfl rfl) .nil) ?_, .asmTrap trivial⟩
  rintro ⟨m₃, hs⟩
  cases hs with
  | cons _ hst =>
    cases hst with
    | mk hr hb hw =>
      cases hr with
      | blk hb' _ =>
        simp only [mem, ↓reduceIte, Option.some.injEq] at hb hb'; subst hb; simp [blkAt, Block.WritableBytes, Block.WritableAt, Block.isWritable] at hw

/-- **The read of a read-write output is one of its operand's accesses**
(6.5p2): `asm ("" : "+r"(x) : "r"(x = 1))` is undefined, the input
writing `x` unsequenced with the block's read of it. -/
theorem asm_rw_read_conflict_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L .any log (.expr (.val (.int 1) [⟨true, 0, 0, 4, false, false, false, .plain⟩])
      (.asmOp addInfo #[lv intTy] #[rv intTy] [some (.loc (.blk 0 0 .whole) []), none] 1) k a stk mem) none .wrong := by
  refine .asmUB (rs := [.loc (.blk 0 0 .whole) [], .val (.int 1) [⟨true, 0, 0, 4, false, false, false, .plain⟩]]) rfl rfl (addInfo_ok _ _ _ _) .refl (mem_placed _ _) (outsDisj_le1 (by decide)) ?_
  · rintro ⟨m₁, args, vals, regs, ds, xs, ws, roots, m₂, ha, hnc, -⟩
    cases ha with
    | outW _ h => exact absurd h (by decide)
    | outRW _ _ hres _ hacc hl _ ha =>
      simp only [RExpr.loc.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
      have hacc2 : accessOf T #[] intTy = some (.int 4 true, 4) := rfl
      change accessOf T #[] intTy = _ at hacc; rw [hacc2] at hacc; cases hacc
      cases hl with
      | mk hr =>
        cases hr
        cases ha with
        | inVal _ _ _ ha =>
          cases ha
          refine hnc 0 1 _ _ (by decide) rfl rfl
            ⟨⟨false, 0, 0, 4, false, false, false, .plain⟩, ?_, ⟨true, 0, 0, 4, false, false, false, .plain⟩, ?_, ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, Iff.rfl⟩⟩, .inr rfl⟩ <;>
            simp [asmFootprints, asmItems, RExpr.touched, Chunk.size, lv, lvRepr, asmKindAt, rootedLv]
        | outW h => exact absurd h (by vdecide)
        | outRW h => exact absurd h (by vdecide)
        | outMem h => exact absurd h (by decide)
        | inMem _ h => cases h
    | outMem _ h => exact absurd h (by vdecide)
    | inVal h => exact absurd h (by decide)
    | inMem h => exact absurd h (by decide)


/-- **A memory input's object is the block's to read**: `asm ("" ::
"m"(y))` starts with the address of `y` (32) and a read-only region of
its 4 bytes. The address has escaped, so `y` is exposed (a block that
gives it back as a pointer output gives a pointer to `y`), but not
shared. -/
theorem asm_mem_in_enter (log : List Event) (k : Cont) (a : Act) :
    ∃ m', Step L .any log (.expr (.loc (.blk 1 0 .whole) []) (.asmOp (mkInfo #[] #[iM]) #[] #[lv intTy] [none] 0) k a [] mem)
      (some (.asm (mkInfo #[] #[iM]) [some (.mk 64 32)]))
      (.wait [.asm (mkInfo #[] #[iM]) [some (.mk 64 32)] [] [⟨1, 0, 4, false, false⟩] [] k a] m') ∧
      (m'.blocks 1).map (fun b => (b.exposed, b.shared)) = some (true, false) :=
  ⟨_, .asmEnter (rs := [.loc (.blk 1 0 .whole) []]) (xs := [[]]) (ws := []) rfl rfl
    (fun it hit => by
      simp [asmItems, mkInfo] at hit; subst hit
      exact ⟨fun h => by simp [AsmItem.regOut] at h, fun ⟨_, h⟩ => by simp at h, fun _ => ⟨⟨_, rfl, by decide⟩, rfl⟩⟩) .refl (mem_placed _ _)
    (.inMem (p := .blk 1 0 .whole) (fp := []) (n := 4) (al := 4) (b := 1) (off := 0) (base := 32) rfl rfl rfl rfl resolveY
      (.mk (.known rfl rfl rfl) rfl) .nil)
    (nc_reads (by simp [asmFootprints, asmItems, mkInfo, RExpr.touched])) disj_nil
    (share_none (by simp [asmMemory, mkInfo])) trivial, by decide⟩

/-! ### Blocks without operands -/

/-- **A basic `asm`** (`asm ("nop")`) is an event at once, with nothing
received, and the environment has control. -/
theorem asm_s0_event (log : List Event) (k : Cont) (a : Act) :
    Step L .any log (.stmt (.asm (mkInfo #[] #[]) #[] #[]) k a [] mem) (some (.asm (mkInfo #[] #[]) []))
      (.wait [.asm (mkInfo #[] #[]) [] [] [] [] k a] mem.pushView) :=
  .asmS0 rfl .refl (mem_placed _ _) (share_none (by simp [asmMemory, mkInfo])) trivial

/-- **`asm volatile ("" ::: "memory")`**: what the environment can reach
is shared first (here, `g`, already). -/
theorem asm_s0_memory (log : List Event) (k : Cont) (a : Act) :
    Step L .any log (.stmt (.asm (mkInfo #[] #[] #["memory"]) #[] #[]) k a [] mem)
      (some (.asm (mkInfo #[] #[] #["memory"]) []))
      (.wait [.asm (mkInfo #[] #[] #["memory"]) [] [] [] [] k a] mem.pushView) :=
  .asmS0 rfl .refl (mem_placed _ _) ((show asmMemory (mkInfo #[] #[] #["memory"]) = true by simp [asmMemory, mkInfo]) ▸
    .memory closure_mem) trivial

/-! ### While a block runs -/

/-- **A register output whose object died during the block** (a
`"memory"` block may free what the environment allocated) cannot be
stored: undefined, after the block's end. -/
theorem asm_store_ub (log : List Event) (k : Cont) (a : Act) :
    Step L .any log (.wait [.asm addInfo [] [] [] [(.blk 0 0 .whole, intTy)] k a] (mem false))
      (some (.asmRet [.mk 32 1] [] none)) .wrong := by
  refine .asmStoreUB trivial .nil (.cons (OfAbi.int (n := 4) (by decide) rfl rfl) .nil) ?_
  rintro ⟨m₃, hs⟩
  cases hs with
  | cons _ hst =>
    cases hst with
    | mk hr => cases hr with | blk hb hal => simp only [mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [blkAt] at hal

/-- **Operations during a block** (a system call that writes a byte) are
in the trace and in the block's history; the block is still running. -/
theorem asm_step_ops (log : List Event) (k : Cont) (a : Act) (ins : List (Option AbiVal)) :
    Step L .any log (.wait [.asm addInfo ins [] [] [] k a] mem) (some (.asmStep [.output 1 65]))
      (.wait [.asm addInfo ins [.asmStep [.output 1 65]] [] [] k a] mem) :=
  .asmStep trivial (.output .nil)

/-- **A block may run for a while, or for ever**, silently. -/
theorem asm_idle (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (ins : List (Option AbiVal)) :
    Step L E log (.wait [.asm addInfo ins [] [] [] k a] mem) none (.wait [.asm addInfo ins [] [] [] k a] mem) :=
  .asmIdle

/-- **A callback's return during a block** is recorded in the history of
the block at the head, for its contract (`recordEv`), and not in any
pending frame below it (here an external call). -/
theorem asm_record (ins : List (Option AbiVal)) (k : Cont) (a : Act) (f : String) (args : List AbiVal) (rt : QualType)
    (e : RExpr) (c : ExprCont) (k' : Cont) (a' : Act) (sn : Snapshot) :
    recordEv [.asm addInfo ins [] [] [] k a, .pending f args [] rt e c k' a'] (.retOut none sn) =
      [.asm addInfo ins [.retOut none sn] [] [] k a, .pending f args [] rt e c k' a'] := rfl

/-- A block that may not end the process. -/
def noExitSpec : EnvSpec := { asm := fun _ => { allowed := fun _ _ _ ev => ∀ s ops, ev ≠ .exit s ops } }

/-- **The block's contract governs every response while it runs**: an
`exit` it forbids (`ContractOK`, for an `asm` frame) is a violation, and
nothing else. -/
theorem asm_contract_exit (log : List Event) (k : Cont) (a : Act) :
    Step L noExitSpec log (.wait [.asm addInfo [] [] [] [] k a] mem) (some (.exit 0 [])) .envWrong ∧
    ∀ s', Step L noExitSpec log (.wait [.asm addInfo [] [] [] [] k a] mem) (some (.exit 0 [])) s' →
      s' = .envWrong := by
  have hc : ¬ ContractOK L noExitSpec log mem [.asm addInfo [] [] [] [] k a] (.exit 0 []) := fun h => h.1 0 [] rfl
  refine ⟨.envBad (.inr ⟨mem, .nil, hc⟩), fun s' h => ?_⟩
  cases h with
  | envPlaceUB _ h => exact absurd h hc
  | exit h => exact absurd h hc
  | envBad => rfl
  | asmBad => rfl

/-- **A callback needs `"memory"`**: during a block without it, a call
into the units is a violation, even with no operations (the function
called may access any shared memory), and it is no step but that one:
no callback starts. -/
theorem asm_nomem_callIn_bad (log : List Event) (k : Cont) (a : Act) (f : Nat) (hs : CallInShape L mem f []) :
    Step L EnvSpec.any log (.wait [.asm addInfo [] [] [] [] k a] mem) (some (.callIn f [] [] 0 0)) .envWrong ∧
    ∀ s', Step L EnvSpec.any log (.wait [.asm addInfo [] [] [] [] k a] mem) (some (.callIn f [] [] 0 0)) s' →
      s' = .envWrong := by
  have hc : ¬ ContractOK L EnvSpec.any log mem [.asm addInfo [] [] [] [] k a] (.callIn f [] [] 0 0) := fun h =>
    absurd h.2.1 (by simp [asmMemory, addInfo, mkInfo])
  refine ⟨.envBad (.inr ⟨mem, .nil, hs, .inl hc⟩), fun s' h => ?_⟩
  cases h with
  | envPlaceUB _ h => exact absurd h hc
  | callIn h => exact absurd h hc
  | callInVol h => exact absurd h hc
  | callInUB h => exact absurd h hc
  | envBad => rfl
  | asmBad => rfl

/-- **A callback carries no memory operations**: during a `"memory"`
block, a callback whose operations write the shared `g` is a violation
and does not start; the block makes the write in an `asmStep` first.
The shape rule is judged after the write (issue #487). -/
theorem asm_callIn_mem_ops_bad (log : List Event) (k : Cont) (a : Act) (f : Nat)
    (hs : ∀ m₁, mem.EnvOps EnvSpec.any.imageArea [.write 48 1] m₁ → CallInShape L m₁ f []) :
    ¬ ContractOK L EnvSpec.any log mem [.asm addMemInfo [] [] [] [] k a] (.callIn f [] [.write 48 1] 0 0) ∧
    Step L EnvSpec.any log (.wait [.asm addMemInfo [] [] [] [] k a] mem) (some (.callIn f [] [.write 48 1] 0 0))
      .envWrong := by
  have hc : ¬ ContractOK L EnvSpec.any log mem [.asm addMemInfo [] [] [] [] k a] (.callIn f [] [.write 48 1] 0 0) :=
    fun h => absurd (h.2.2 _ (List.mem_singleton_self _)) (by decide)
  exact ⟨hc, .envBad (.inr ⟨_, .write sharedG (by env_writable) .nil, hs _ (.write sharedG (by env_writable) .nil), .inl hc⟩)⟩

/-- **An end of the process during a block carries input and output
only** (`asmRespOK`): under `EnvSpec.any`, even with `"memory"`, an
`exit` or `abort` that writes the shared `g` is not allowed, and one
with only output is. -/
theorem asm_exit_abort_io_only (log : List Event) (k : Cont) (a : Act) :
    ¬ ContractOK L EnvSpec.any log mem [.asm addMemInfo [] [] [] [] k a] (.exit 0 [.write 48 1]) ∧
    ¬ ContractOK L EnvSpec.any log mem [.asm addMemInfo [] [] [] [] k a] (.abort [.write 48 1]) ∧
    ContractOK L EnvSpec.any log mem [.asm addMemInfo [] [] [] [] k a] (.exit 0 [.output 1 65]) ∧
    ContractOK L EnvSpec.any log mem [.asm addMemInfo [] [] [] [] k a] (.abort [.output 1 65]) :=
  ⟨fun h => absurd (h.2 _ (List.mem_singleton_self _)) (by decide),
    fun h => absurd (h.2 _ (List.mem_singleton_self _)) (by decide),
    ⟨trivial, by simp [asmRespOK, EnvOp.isIO]⟩, ⟨trivial, by simp [asmRespOK, EnvOp.isIO]⟩⟩

/-- **With `"memory"`, a callback with input and output only is
allowed**. -/
theorem asm_memory_callIn_ok (log : List Event) (k : Cont) (a : Act) (f : Nat) :
    ContractOK L EnvSpec.any log mem [.asm addMemInfo [] [] [] [] k a] (.callIn f [] [.output 1 65] 0 0) :=
  ⟨trivial, by simp [asmMemory, addMemInfo, mkInfo], by simp [EnvOp.isIO]⟩

/-- **A basic `asm` may access shared memory** (GCC manual, *Basic Asm*):
it has the permissions of a `"memory"` block. -/
theorem asm_basic_memory :
    ∃ m', Mem.AsmOps (fun _ => False) (asmMemory { template := "nop", basic := true, volatile := true }) [] mem
      [.write 48 1] m' :=
  ⟨_, .write (.inr ⟨rfl, sharedG, fun _ => (by writable_bytes)⟩) .nil⟩

/-- **An empty basic `asm ("")` may not access shared memory**: GCC's
manual (*Basic Asm*) gives the permission to a non-empty template only,
and GCC folds loads across `asm ("")`. Its write to `g` is a violation,
and a callback from it is too. -/
theorem asm_basic_empty_no_memory (log : List Event) (k : Cont) (a : Act) (f : Nat) :
    Mem.AsmBadOps (fun _ => False) (asmMemory { template := "", basic := true, volatile := true }) [] mem
      [.write 48 1] ∧
    ¬ ContractOK L EnvSpec.any log mem [.asm { template := "", basic := true, volatile := true } [] [] [] [] k a]
      (.callIn f [] [] 0 0) :=
  ⟨(show asmMemory { template := "", basic := true, volatile := true } = false by simp [asmMemory]) ▸
      asm_nomem_write_shared_bad,
    fun h => absurd h.2.1 (by simp [asmMemory, asmRespOK])⟩

/-- **`"%memory"` is not a memory clobber**: GCC accepts the spelling but
keeps memory values in registers across it, so the block has the
permissions of one without `"memory"` (`AsmInfo.percentClobbers`): its
write to the shared `g` is a violation. -/
theorem asm_percent_memory_not_memory :
    asmMemory { mkInfo #[] #[] #["memory"] with percentClobbers := #[0] } = false ∧
    Mem.AsmBadOps (fun _ => False) (asmMemory { mkInfo #[] #[] #["memory"] with percentClobbers := #[0] }) [] mem
      [.write 48 1] := by
  have h : asmMemory { mkInfo #[] #[] #["memory"] with percentClobbers := #[0] } = false := by
    simp [asmMemory, mkInfo]
  exact ⟨h, h ▸ asm_nomem_write_shared_bad⟩

/-- **A `"memory"` block may allocate**: outside the image's area, as
the environment may (`Mem.AsmOps.alloc`, `Mem.EnvOps.alloc`), and then
access the new object, which is the environment's and shared. -/
theorem asm_memory_alloc_ok :
    ∃ m', Mem.AsmOps (fun _ => False) true [] Mem.empty [.alloc 0x1000 4, .write 0x1000 1] m' := by
  have hc : Mem.Consistent (Mem.empty.alloc 4 1 .unknown (.object true) .envHeap false).1 (fun _ => 0x1000) := by
    refine ⟨fun b blk hb => ?_, fun b b' _ _ hne hb hb' _ _ => ?_,
      fun c hc => by simp [Mem.alloc, Mem.update, Mem.empty] at hc⟩
    · simp only [Mem.alloc, Mem.update, Mem.empty] at hb
      by_cases h : b = 0
      · simp [h] at hb; subst hb; simp [Mem.addrBound, Block.Fits]
      · simp [h] at hb
    · simp only [Mem.alloc, Mem.update, Mem.empty] at hb hb'
      by_cases h : b = 0 <;> by_cases h' : b' = 0 <;> simp_all
  have hbd : Mem.Bounded (Mem.empty.alloc 4 1 .unknown (.object true) .envHeap false).1 (fun _ => 0x1000) := by
    intro b blk hb
    simp only [Mem.alloc, Mem.update, Mem.empty] at hb
    by_cases h : b = 0
    · simp [h] at hb; subst hb; simp [Mem.addrBound]
    · simp [h] at hb
  refine ⟨_, .alloc rfl (.alloc (by decide) (fun _ _ h => h) rfl
    ⟨by decide, by decide, by simp [Mem.addrBound], fun b' _ _ hne hb' _ _ => ?_,
      fun _ => 0x1000, Mem.placement_of_bounded hc hbd, rfl⟩
    (VerifiedCC.C.SemTestsR4.keeps_of_reveal rfl hc hbd rfl) .nil)
    (.write (b := 0) (base := 0x1000) (.inr ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩, fun _ => (by writable_bytes)⟩)
      .nil)⟩
  simp only [Mem.alloc, Mem.update, Mem.empty] at hne hb'
  by_cases h : b' = 0
  · exact absurd h hne
  · simp [h] at hb'

/-- After `ExposeClosure`, everything reachable is shared. -/
theorem exposeClosure_shared {roots : List Val} {m m' : Mem} (h : Mem.ExposeClosure roots m m') :
    ∀ b blk, Mem.Reachable m' roots b → m'.blocks b = some blk → blk.shared = true := by
  induction h with
  | done h => exact h
  | step _ _ ih => exact ih

/-- **`"memory"` shares what a register input reaches**: a block with the
clobber given `&x` (private) makes `x` shared before it runs; without the
clobber nothing is shared, and `x` stays private. -/
theorem asm_memory_shares_input :
    (∀ m', AsmShare (asmMemory addMemInfo) [.ptr (.blk 0 0 .whole)] mem m' →
      ∀ blk, m'.blocks 0 = some blk → Mem.Reachable m' [.ptr (.blk 0 0 .whole)] 0 → blk.shared = true) ∧
    (∀ m', AsmShare (asmMemory addInfo) [.ptr (.blk 0 0 .whole)] mem m' → (m'.blocks 0).map (·.shared) = some false) := by
  have h1 : asmMemory addMemInfo = true := by simp [asmMemory, addMemInfo, mkInfo]
  have h0 : asmMemory addInfo = false := by simp [asmMemory, addInfo, mkInfo]
  refine ⟨fun m' h blk hb hr => ?_, fun m' h => ?_⟩
  · rw [h1] at h; cases h with
    | memory hc => exact exposeClosure_shared hc 0 blk hr hb
  · rw [h0] at h; cases h; rfl

/-! ### Refusals -/

/-- Two register outputs of `x`, as the first two operands of a block,
are refused: they overlap in every placement. -/
theorem overlap_refused {m₀ : Mem} {items : List AsmItem} (hrm : Mem.RevealMore mem m₀)
    (hd : AsmOutsDisjoint T #[] m₀ items)
    (h0 : items[0]? = some { output := true, rw := false, reg := true, ty := intTy, res := .loc (.blk 0 0 .whole) [], repr := false, rooted := true })
    (h1 : items[1]? = some { output := true, rw := false, reg := true, ty := intTy, res := .loc (.blk 0 0 .whole) [], repr := false, rooted := true }) :
    False := by
  have hb0 := revealMore_keep hrm (b := 0) rfl rfl
  have hr0 : Mem.Resolve m₀ (.blk 0 0 .whole) 4 4 0 0 := .blk hb0 rfl rfl (by decide) (aligned hb0 rfl (by decide))
  have := hd 0 1 _ _ (.blk 0 0 .whole) [] (.blk 0 0 .whole) [] _ _ _ _ 0 0 0 0 (by decide) h0 h1 rfl rfl rfl rfl rfl rfl hr0 hr0
  simp [Chunk.size] at this; exact absurd this (by decide)

/-- `asm ("" : "=r"(x), "=r"(x))`: two register outputs of one object. -/
def ovInfo : AsmInfo := mkInfo #[oR .write, oR .write] #[]

/-- **Two register outputs of one object are refused**: with both
evaluated, the block neither starts (their stores after it would
conflict) nor is undefined, whatever the contract (an overlap is refused
before any precondition is consulted): the state is stuck. -/
theorem asm_overlap_stuck (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (stk : List Frame) (l : Option Event)
    (s' : State) :
    ¬ Step L E log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp ovInfo #[lv intTy, lv intTy] #[]
      [some (.loc (.blk 0 0 .whole) []), none] 1) k a stk mem) l s' := by
  intro h
  have hrs2 : ∀ {rs : List RExpr}, [some (RExpr.loc (.blk 0 0 .whole) []), none].set 1 (some (.loc (.blk 0 0 .whole) [])) =
      rs.map some → rs = [.loc (.blk 0 0 .whole) [], .loc (.blk 0 0 .whole) []] := by
    intro rs hh; rcases rs with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp at hh
    obtain ⟨rfl, rfl⟩ := hh; rfl
  cases h with
  | asmPlaceUB _ _ _ _ hn => exact hn ⟨_, .refl, mem_placed _ _⟩
  | asmVolUB _ _ he _ _ _ _ _ _ _ hb hv _ _ hrm =>
    have he' := Array.mem_of_getElem? he
    simp at he' <;> first | (subst he'; exact lv_no_touch hrm hb hv) | (rcases he' with rfl | rfl <;> exact lv_no_touch hrm hb hv)
  | alloca _ _ _ hp _ => cases hp
  | allocaUB _ hp _ _ _ => cases hp
  | atomic _ hp _ ha => cases hp; cases ha
  | atomicVol _ hp hv => cases hp; cases hv
  | atomicUB hp har => cases hp; cases har
  | atomicVolUB hp har => cases hp; cases har
  | atomicHitUB hp har => cases hp; cases har
  | atomicUBSome hp hu => cases hp; cases hu
  | exprStep _ hp hr => obtain ⟨_, hp⟩ := hp.plug; cases hp; cases hr
  | exprUB hp hr => cases hp; cases hr
  | exprUBSome hp hr => cases hp; cases hr <;> (try cases ‹BFRedex _ _ _›) <;> simp [RedInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed] at *
  | exprConflictUB hx => obtain ⟨_, _, _, _, _, hp, -⟩ := hx; cases hp
  | call _ hc => cases hc <;> (have hp := ‹Plug _ _ _ _›; cases hp)
  | trap _ hp => cases hp
  | vol _ hp hr => cases hp; cases hr
  | volUB hp hr => cases hp; cases hr
  | volRMW _ hp hv _ => cases hp; cases hv
  | asmVolRMWConflictUB _ hp hv => cases hp; cases hv
  | volRMWReadConflictUB _ hp hv _ => cases hp; cases hv
  | volRMWUB _ hp hr => cases hp; cases hr
  | callUB hp => cases hp
  | callPreUB hp | callPreCompUB hp => cases hp
  | stmtExprS _ hp => cases hp
  | stmtExprUB _ hp => cases hp
  | exprAggUB hp => cases hp
  | asmNext _ _ hj => have := List.mem_of_getElem? hj; simp [List.set] at this
  | asmConflictUB _ hc => obtain ⟨_, hx, -⟩ := hc; simp [RExpr.touched] at hx
  | asmEnter _ hrs _ _ _ ha _ hw =>
    obtain rfl := hrs2 hrs
    cases ha with
    | outW _ _ hres _ hacc hr ha =>
      simp only [RExpr.loc.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
      cases hr
      cases ha with
      | outW _ _ hres' _ hacc' hr' _ =>
        simp only [RExpr.loc.injEq] at hres'; obtain ⟨rfl, rfl⟩ := hres'
        cases hr'
        rw [hacc] at hacc'; cases hacc'
        change accessOf T #[] intTy = _ at hacc
        rw [show accessOf T #[] intTy = some (.int 4 true, 4) from rfl] at hacc; cases hacc
        have := hw 0 1 _ _ (by decide) rfl rfl
        simp [Chunk.size] at this
      | outRW _ h => exact absurd h (by decide)
      | outMem _ h => exact absurd h (by vdecide)
      | inVal h => exact absurd h (by decide)
      | inMem h => exact absurd h (by decide)
    | outRW _ h => exact absurd h (by decide)
    | outMem _ h => exact absurd h (by vdecide)
    | inVal h => exact absurd h (by decide)
    | inMem h => exact absurd h (by decide)
  | asmUB _ hrs _ hrm _ hdis _ =>
    obtain rfl := hrs2 hrs
    exact overlap_refused hrm hdis rfl rfl

/-- `asm ("" : "=r"(x), "=r"(x) : "r"(u))`. -/
def ovuInfo : AsmInfo := mkInfo #[oR .write, oR .write] #[iR]

/-- **The refusal does not depend on the other operands**: with an
indeterminate input `u` (which has no ABI value, so the operands cannot
be prepared), two register outputs of `x` still make the block refused,
not undefined (`AsmOutsDisjoint`, checked on the items alone). -/
theorem asm_overlap_indet_not_ub (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    ¬ Step L E log (.expr (.val .undef []) (.asmOp ovuInfo #[lv intTy, lv intTy] #[rv intTy]
      [some (.loc (.blk 0 0 .whole) []), some (.loc (.blk 0 0 .whole) []), none] 2) k a stk mem) none .wrong := by
  intro h
  have hrs3 : ∀ {rs : List RExpr}, [some (RExpr.loc (.blk 0 0 .whole) []), some (.loc (.blk 0 0 .whole) []), none].set 2
      (some (.val .undef [])) = rs.map some → rs = [.loc (.blk 0 0 .whole) [], .loc (.blk 0 0 .whole) [], .val .undef []] := by
    intro rs hh; rcases rs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp at hh
    obtain ⟨rfl, rfl, rfl⟩ := hh; rfl
  cases h with
  | asmPlaceUB _ _ _ _ hn => exact hn ⟨_, .refl, mem_placed _ _⟩
  | asmVolUB _ _ he _ _ _ _ _ _ _ hb hv _ _ hrm =>
    have he' := Array.mem_of_getElem? he
    simp at he' <;> first | (subst he'; exact lv_no_touch hrm hb hv) | (rcases he' with rfl | rfl <;> exact lv_no_touch hrm hb hv)
  | allocaUB _ hp _ _ _ => cases hp
  | atomicUB hp har => cases hp; cases har
  | atomicVolUB hp har => cases hp; cases har
  | atomicHitUB hp har => cases hp; cases har
  | atomicUBSome hp hu => cases hp; cases hu
  | exprUB hp hr => cases hp; cases hr
  | exprUBSome hp hr => cases hp; cases hr <;> (try cases ‹BFRedex _ _ _›) <;> simp [RedInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed] at *
  | exprConflictUB hx => obtain ⟨_, _, _, _, _, hp, -⟩ := hx; cases hp
  | callUB hp => cases hp
  | callPreUB hp | callPreCompUB hp => cases hp
  | stmtExprUB _ hp => cases hp
  | exprAggUB hp => cases hp
  | call _ hc => cases hc <;> (have hp := ‹Plug _ _ _ _›; cases hp)
  | condUB hc => rcases hc with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  | volUB hp hr => cases hp; cases hr
  | asmConflictUB _ hc => obtain ⟨_, hx, -⟩ := hc; simp [RExpr.touched] at hx
  | asmUB _ hrs _ hrm _ hdis _ =>
    obtain rfl := hrs3 hrs
    exact overlap_refused hrm hdis rfl rfl

/-- **Overlap is by bytes, whatever the widths**: an `int` and a `short`
in its upper half (two members of a union) overlap; two `short`s side
by side do not. -/
theorem asm_disjoint_widths :
    ¬ AsmDisjoint [⟨true, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 2, 2, false, false, false, .plain⟩] ∧
    AsmDisjoint [⟨true, 0, 0, 2, false, false, false, .plain⟩, ⟨true, 0, 2, 2, false, false, false, .plain⟩] := by
  refine ⟨fun h => by have := h 0 1 _ _ (by decide) rfl rfl; simp at this, ?_⟩
  intro i j t u hij hi hj
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at hi hj hij <;> subst hi hj <;> simp

/-- `asm ("" : "=x"(f))` for a `float f`. -/
def fltInfo : AsmInfo := mkInfo #[{ mode := .write, constraint := { places := [.reg .x] } }] #[]
def fltTy : QualType := .mk (.float .float) {} none

/-- **A `float` register output** (`"=x"`, which the frontend accepts)
crosses as its bit pattern, an SSE value (`AbiVal.sse`): the block
starts with `f`, and its end stores the 32 bits it gives back. -/
theorem asm_float_out_ok (log : List Event) (k : Cont) (a : Act) (bits : BitVec 32) :
    (∃ m', Step L .any log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp fltInfo #[lv fltTy] #[] [none] 0) k a [] mem)
      (some (.asm fltInfo [none])) (.wait [.asm fltInfo [none] [] [] [(.blk 0 0 .whole, fltTy)] k a] m')) ∧
    ∃ m', Step L .any log (.wait [.asm fltInfo [none] [] [] [(.blk 0 0 .whole, fltTy)] k a] mem)
      (some (.asmRet [.sse 32 bits] [] none)) (.stmt .null k a [] m') :=
  ⟨⟨_, .asmEnter (rs := [.loc (.blk 0 0 .whole) []]) (xs := [[]]) rfl rfl
      (fun it hit => by
        simp [asmItems, fltInfo, mkInfo] at hit; subst hit
        exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ⟨h, _⟩ => absurd h (by vdecide), fun ⟨h, _⟩ => absurd h (by vdecide)⟩)
      .refl (mem_placed _ _)
      (.outW (b := 0) (off := 0) rfl rfl rfl rfl rfl resolveX .nil)
      (nc_reads (by simp [asmFootprints, asmItems, fltInfo, mkInfo, RExpr.touched])) (disj_single _)
      (share_none (by simp [asmMemory, fltInfo, mkInfo])) trivial⟩,
    ⟨_, .asmRet trivial .nil (.cons (OfAbi.f32 rfl) .nil) (.cons rfl (.mk resolveX rfl (by writable_bytes) rfl) .nil)⟩⟩

/-- **The tag is the type's, not the register's**: `asm ("" : "=r"(f))`
for a `float f` (GCC puts the bits in a general-purpose register) ends
with the same SSE value as under `"x"`. -/
theorem asm_float_gpr_tag (log : List Event) (k : Cont) (a : Act) (bits : BitVec 32) :
    (∃ m', Step L .any log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp outInfo #[lv fltTy] #[] [none] 0) k a [] mem)
      (some (.asm outInfo [none])) (.wait [.asm outInfo [none] [] [] [(.blk 0 0 .whole, fltTy)] k a] m')) ∧
    ∃ m', Step L .any log (.wait [.asm outInfo [none] [] [] [(.blk 0 0 .whole, fltTy)] k a] mem)
      (some (.asmRet [.sse 32 bits] [] none)) (.stmt .null k a [] m') :=
  ⟨⟨_, .asmEnter (rs := [.loc (.blk 0 0 .whole) []]) (xs := [[]]) rfl rfl
      (fun it hit => by
        simp [asmItems, outInfo, mkInfo, oR] at hit; subst hit
        exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ⟨h, _⟩ => absurd h (by vdecide), fun ⟨h, _⟩ => absurd h (by vdecide)⟩)
      .refl (mem_placed _ _)
      (.outW (b := 0) (off := 0) rfl rfl rfl rfl rfl resolveX .nil)
      (nc_reads (by simp [asmFootprints, asmItems, outInfo, mkInfo, RExpr.touched])) (disj_single _)
      (share_none (by simp [asmMemory, outInfo, mkInfo])) trivial⟩,
    ⟨_, .asmRet trivial .nil (.cons (OfAbi.f32 rfl) .nil) (.cons rfl (.mk resolveX rfl (by writable_bytes) rfl) .nil)⟩⟩

/-- `asm ("" :: "x"(d))` for a `double d`. -/
def dblInInfo : AsmInfo := mkInfo #[] #[{ constraint := { places := [.reg .x] } }]
def dblTy : QualType := .mk (.float .double) {} none

/-- **A `double` register input** is received as its bit pattern, an SSE
value. -/
theorem asm_float_in_ok (log : List Event) (k : Cont) (a : Act) (bits : BitVec 64) :
    ∃ m', Step L .any log (.expr (.val (.f64 bits) []) (.asmOp dblInInfo #[] #[rv dblTy] [none] 0) k a [] mem)
      (some (.asm dblInInfo [some (.sse 64 bits)])) (.wait [.asm dblInInfo [some (.sse 64 bits)] [] [] [] k a] m') :=
  ⟨_, .asmEnter (rs := [.val (.f64 bits) []]) (xs := [[]]) (ws := []) rfl rfl
    (fun it hit => by
      simp [asmItems, dblInInfo, mkInfo] at hit; subst hit
      exact ⟨fun h => by simp [AsmItem.regOut] at h, fun _ => rfl, fun ⟨_, h⟩ => by simp at h⟩)
    .refl (mem_placed _ _) (.inVal rfl rfl (.f64 rfl) .nil)
    (nc_reads (by simp [asmFootprints, asmItems, dblInInfo, mkInfo, RExpr.touched])) disj_nil
    (share_none (by simp [asmMemory, dblInInfo, mkInfo])) trivial⟩

/-- **A `long double` register input is refused**: it has no ABI format
(`abiFmt`), so the block has no meaning (stuck). -/
theorem asm_ldouble_in_refused :
    ¬ AsmItemsOK T #[] #[] (asmItems dblInInfo #[] #[rv (.mk (.float .longDouble) {} none)] [.val (.int 0) []]) := by
  intro h
  exact absurd ((h _ (List.mem_singleton_self _)).2.1 ⟨rfl, _, _, rfl⟩) (by decide)

/-- **A read that disagrees with memory is impossible, not a
violation**: a block that reads 9 from `y` (which holds 5), then writes
`y` (a read-only memory input), has no step at all, not even to
`envWrong`: the target never makes that read, so the write after it
cannot excuse anything. -/
theorem asm_read_mismatch_no_step (log : List Event) (k : Cont) (a : Act) (s' : State) :
    ¬ Step L .any log (.wait [.asm addInfo [] [] [⟨1, 0, 4, false, false⟩] [] k a] mem)
      (some (.asmStep [.read 32 9, .write 32 1])) s' := by
  have hacc : ∀ {b blk base}, Mem.AsmAccess false [⟨1, 0, 4, false, false⟩] mem false 32 b blk base →
      b = 1 ∧ blk = blkAt 32 (intBytes 5) ∧ base = 32 := by
    intro b blk base h
    rcases h with ⟨r, hr, hb, -, hbk, -, hba, -⟩ | ⟨h, -⟩
    · simp at hr; subst hr; simp at hb; subst hb
      simp [mem] at hbk; subst hbk; simp [blkAt] at hba; exact ⟨rfl, rfl, hba.symm⟩
    · cases h
  have hrd : ∀ {b blk base m₁}, Mem.AsmAccess false [⟨1, 0, 4, false, false⟩] mem false 32 b blk base →
      Mem.ExposeFrags mem [blk.contents (32 - base)] m₁ →
      ¬ (Mem.intByte m₁ (blk.contents (32 - base)) = some 9 ∨ Mem.intByte m₁ (blk.contents (32 - base)) = none) := by
    intro b blk base m₁ h _ hv
    obtain ⟨rfl, rfl, rfl⟩ := hacc h
    simp [blkAt, intBytes, Mem.intByte] at hv
  have hmem : asmMemory addInfo = false := by simp [asmMemory, addInfo, mkInfo]
  intro h
  cases h with
  | envPlaceUB h => cases h
  | asmStep _ hops =>
    rw [hmem] at hops
    cases hops with
    | read h hf hv => exact hrd h hf hv
  | asmBad hv =>
    simp only [AsmViolation] at hv
    rw [hmem] at hv
    rcases hv with hb | ⟨_, hops, -⟩
    · cases hb with
      | readBad hn => exact hn _ _ _ (.inl ⟨_, List.mem_singleton_self _, rfl, nofun, rfl, rfl, rfl, by decide, by decide⟩)
      | read h hf hv => exact hrd h hf hv
    · cases hops with
      | read h hf hv => exact hrd h hf hv
  | envBad hv => simp [EnvViolation] at hv

theorem memOutInfo_ok : AsmItemsOK T #[] #[] (asmItems memOutInfo #[lv intTy] #[] [.loc (.blk 0 0 .whole) []]) := by
  intro it hit
  simp [asmItems, memOutInfo, mkInfo, oM] at hit
  subst hit
  exact ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide), fun _ => ⟨⟨_, rfl, by decide⟩, rfl⟩⟩

/-- **A write-only memory output's previous value is dead**: `asm ("" :
"=m"(x))` starts with `x`'s bytes indeterminate (GCC drops a store to
`x` before such a block), so a block that does not write `x` leaves it
indeterminate. -/
theorem asm_mem_out_dead (log : List Event) (k : Cont) (a : Act) :
    ∃ m', Step L .any log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp memOutInfo #[lv intTy] #[] [none] 0) k a [] mem)
      (some (.asm memOutInfo [some (.mk 64 16)]))
      (.wait [.asm memOutInfo [some (.mk 64 16)] [] [⟨0, 0, 4, true, true⟩] [] k a] m') ∧
      (m'.blocks 0).map (fun b => b.contents 0) = some .undef :=
  ⟨_, .asmEnter (rs := [.loc (.blk 0 0 .whole) []]) (xs := [[]]) (ws := []) rfl rfl memOutInfo_ok .refl (mem_placed _ _)
    (.outMem (p := .blk 0 0 .whole) (fp := []) (n := 4) (al := 4) (b := 0) (off := 0) (base := 16) rfl rfl rfl rfl rfl
      resolveX rfl (by writable_bytes) (.mk (.known rfl rfl rfl) rfl) .nil)
    (nc_reads (by simp [asmFootprints, asmItems, memOutInfo, mkInfo, RExpr.touched])) disj_nil
    (share_none (by simp [asmMemory, memOutInfo, mkInfo])) trivial, by decide⟩

def memRWInfo : AsmInfo := mkInfo #[{ mode := .readWrite, constraint := cM }] #[]

theorem memRWInfo_ok : AsmItemsOK T #[] #[] (asmItems memRWInfo #[lv intTy] #[] [.loc (.blk 0 0 .whole) []]) := by
  intro it hit
  simp [asmItems, memRWInfo, mkInfo] at hit
  subst hit
  exact ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide), fun _ => ⟨⟨_, rfl, by decide⟩, rfl⟩⟩

/-- **A read-write memory output keeps its value**: `asm ("" : "+m"(x))`
gives the block a writable region of `x` that is not dead, and `x`'s
bytes at entry are those before it (GCC manual, *Extended Asm*, `+`:
the operand is both read and written). -/
theorem asm_mem_rw_keeps (log : List Event) (k : Cont) (a : Act) :
    ∃ m', Step L .any log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp memRWInfo #[lv intTy] #[] [none] 0) k a [] mem)
      (some (.asm memRWInfo [some (.mk 64 16)]))
      (.wait [.asm memRWInfo [some (.mk 64 16)] [] [⟨0, 0, 4, true, false⟩] [] k a] m') ∧
      (m'.blocks 0).map (fun b => b.contents 0) = (mem.blocks 0).map (fun b => b.contents 0) :=
  ⟨_, .asmEnter (rs := [.loc (.blk 0 0 .whole) []]) (xs := [[]]) (ws := []) rfl rfl memRWInfo_ok .refl (mem_placed _ _)
    (.outMem (p := .blk 0 0 .whole) (fp := []) (n := 4) (al := 4) (b := 0) (off := 0) (base := 16) rfl rfl rfl rfl rfl
      resolveX rfl (by writable_bytes) (.mk (.known rfl rfl rfl) rfl) .nil)
    (nc_reads (by simp [asmFootprints, asmItems, memRWInfo, mkInfo, RExpr.touched])) disj_nil
    (share_none (by simp [asmMemory, memRWInfo, mkInfo])) trivial, by decide⟩

/-- **A bit-field output operand is stuck**: an output whose lvalue is a
bit-field (`"=r"(p->a)`; `SemTestsAsmFrontend.frontend_bitfield_operand`)
evaluates its structure operand (`kidsOf`), to the designator `.op
(.bitField e c i) ty [.loc p fp]`, which only the bit-field rules of its
parent consume (docs/C-SEMANTICS.md, *Bit-fields*). An operand is no
such parent: the designator has no step of its own, and it is not a
redex of the slice, so neither is it undefined (`Step.exprUB`). An input
`"r"(p->a)` is the lvalue conversion of the field, which reads it
(`Red.bfLoad`). -/
theorem asm_bitfield_output_stuck (X : Ctx) (e : Ast.Expr) (c : CompositeId) (i : Nat) (ty : QualType)
    (p : Ptr) (fp : Footprint) (m m' : Mem) (r : RExpr) :
    kidsOf (.bitField e c i) = some [e] ∧ ¬ RedInSlice T #[] (.op (.bitField e c i) ty [.loc p fp]) ∧
      ¬ Red X (.op (.bitField e c i) ty [.loc p fp]) m r m' := by
  refine ⟨rfl, fun h => by simp [RedInSlice, NodeInSlice] at h, ?_⟩
  intro h
  cases h with
  | defer hs => cases hs
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => cases ‹vmKids _ = some _›

/-- **An array of arrays is a memory operand**: `"m"(*p)` for
`int (*p)[2][2]` has a layout (16 bytes), so the block's operands have
a meaning. -/
theorem asm_mem_2d_ok :
    let arr2 : QualType := .mk (.array intTy (.fixed 2)) {} none
    let arr22 : QualType := .mk (.array arr2 (.fixed 2)) {} none
    objSize T #[] #[] arr22.ty = some 16 ∧
    AsmItemsOK T #[] #[] (asmItems (mkInfo #[] #[iM]) #[] #[lv arr22] [.loc (.blk 0 0 .whole) []]) := by
  intro arr2 arr22
  refine ⟨rfl, fun it hit => ?_⟩
  simp [asmItems, mkInfo] at hit; subst hit
  exact ⟨fun h => by simp [AsmItem.regOut] at h, fun ⟨_, _, _, h⟩ => by simp at h, fun _ => ⟨⟨_, rfl, by decide⟩, rfl⟩⟩

/-- **A memory operand needs a layout**: `"m"(*p)` for `int (*p)[]`, an
incomplete array type, has no extent the block may access, so the block
has no meaning and is refused (stuck). -/
theorem asm_mem_layout_refused :
    let arrI : QualType := .mk (.array intTy .incomplete) {} none
    objSize T #[] #[] arrI.ty = none ∧
    ¬ AsmItemsOK T #[] #[] (asmItems (mkInfo #[] #[iM]) #[] #[lv arrI] [.loc (.blk 0 0 .whole) []]) := by
  intro arrI
  refine ⟨rfl, fun h => ?_⟩
  have := (h _ (List.mem_singleton_self _)).2.2 ⟨by decide, .inr ⟨_, _, rfl⟩⟩
  simp [arrI] at this
  exact absurd this.1 (by decide)

/-- **A zero-size memory operand is refused**: `"m"(*(char (*)[0])(&x + 1))`
is of a GNU zero-length array type, of size 0, so it would be one past
`x` as readily as an object; the block has no meaning (stuck). -/
theorem asm_mem_zero_refused :
    let arr0 : QualType := .mk (.array (.mk (.int .char) {} none) (.fixed 0)) {} none
    objSize T #[] #[] arr0.ty = some 0 ∧
    ¬ AsmItemsOK T #[] #[] (asmItems (mkInfo #[] #[iM]) #[] #[lv arr0] [.loc (.blk 0 4 .whole) []]) := by
  intro arr0
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨⟨n, hn, hpos⟩, -⟩ := (h _ (List.mem_singleton_self _)).2.2 ⟨by decide, .inr ⟨_, _, rfl⟩⟩
  have h0 : objSize T #[] #[] arr0.ty = some 0 := rfl
  have := hn.symm.trans h0; cases this; omega

/-- **An input that aliases a write-only memory output keeps its
value**: with `"=m"(x)` and `"m"(x)`, `x`'s bytes are not made
indeterminate (GCC keeps the initialiser), whereas with `"=m"(x)` alone
they are. -/
theorem asm_kill_spares_inputs :
    ((asmKill [⟨0, 0, 4, true, true⟩, ⟨0, 0, 4, false, false⟩] mem).blocks 0).map (fun b => b.contents 0) =
      some (.int 7) ∧
    ((asmKill [⟨0, 0, 4, true, true⟩] mem).blocks 0).map (fun b => b.contents 0) = some .undef := by
  decide

/-- A memory of one private 4-byte object, `z` (block 0), not placed yet. -/
def pmem : Mem :=
  { blocks := fun b => if b = 0 then some { blkAt 0 (intBytes 0) with addr := none } else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem pmem_valid : pmem.ValidAddr 0 { blkAt 0 (intBytes 0) with addr := none } 0x1008 := by
  refine ⟨by decide, by decide, by simp [blkAt, Mem.addrBound], fun b' _ _ hne hb' _ _ => ?_, fun _ => 0x1008, ?_, rfl⟩
  · simp [pmem, hne] at hb'
  · refine Mem.placement_of_bounded ⟨fun b blk hb => ?_, fun b b' _ _ hne hb hb' _ _ => ?_,
      fun c hc => by simp [pmem] at hc⟩ (fun b blk hb => ?_)
    · simp only [pmem] at hb; split at hb
      · cases hb; simp [blkAt, Mem.addrBound, Block.Fits]
      · cases hb
    · simp only [pmem] at hb hb'; split at hb <;> split at hb' <;> simp_all
    · simp only [pmem] at hb; split at hb
      · cases hb; simp [blkAt, Mem.addrBound]
      · cases hb

/-- `0x1010` is a valid address for `z` too. -/
theorem pmem_valid2 : pmem.ValidAddr 0 { blkAt 0 (intBytes 0) with addr := none } 0x1010 := by
  refine ⟨by decide, by decide, by simp [blkAt, Mem.addrBound], fun b' _ _ hne hb' _ _ => ?_, fun _ => 0x1010, ?_, rfl⟩
  · simp [pmem, hne] at hb'
  · refine Mem.placement_of_bounded ⟨fun b blk hb => ?_, fun b b' _ _ hne hb hb' _ _ => ?_,
      fun c hc => by simp [pmem] at hc⟩ (fun b blk hb => ?_)
    · simp only [pmem] at hb; split at hb
      · cases hb; simp [blkAt, Mem.addrBound, Block.Fits]
      · cases hb
    · simp only [pmem] at hb hb'; split at hb <;> split at hb' <;> simp_all
    · simp only [pmem] at hb; split at hb
      · cases hb; simp [blkAt, Mem.addrBound]
      · cases hb

/-- Once `z` is placed, every block of `pmem` is placed. -/
theorem pmem_placed (a : Nat) : (pmem.update 0 { blkAt 0 (intBytes 0) with addr := some a }).AllPlaced := by
  intro b blk hb
  simp only [Mem.update, pmem] at hb
  by_cases h0 : b = 0
  · simp only [h0, ↓reduceIte, Option.some.injEq] at hb; subst hb; rfl
  · simp [h0] at hb

/-- `z` can be placed, so every block of `pmem` can (see
`Step.asmPlaceUB`). -/
theorem pmem_reveal : ∃ m₀, Mem.RevealMore pmem m₀ ∧ m₀.AllPlaced :=
  ⟨_, .step (.fresh rfl rfl rfl pmem_valid) .refl, pmem_placed _⟩

/-- A block whose contract asks `z` not to be at `0x1008`. -/
def notAtSpec : EnvSpec :=
  { asm := fun _ => { pre := fun _ _ m => ∀ blk, m.blocks 0 = some blk → blk.addr ≠ some 0x1008 } }

/-- **A precondition that depends on the placement**: `z` is not placed
yet, so the block may start, but in the executions that place `z` at
`0x1008` (a valid address) its precondition fails: undefined there
(`asmS0UB` with `Mem.RevealMore`). -/
theorem asm_pre_placement (log : List Event) (k : Cont) (a : Act) :
    Step L notAtSpec log (.stmt (.asm (mkInfo #[] #[]) #[] #[]) k a [] pmem) (some (.asm (mkInfo #[] #[]) []))
      (.wait [.asm (mkInfo #[] #[]) [] [] [] [] k a]
        (pmem.update 0 { blkAt 0 (intBytes 0) with addr := some 0x1010 }).pushView) ∧
    Step L notAtSpec log (.stmt (.asm (mkInfo #[] #[]) #[] #[]) k a [] pmem) none .wrong := by
  have h0 : asmMemory (mkInfo #[] #[]) = false := by simp [asmMemory, mkInfo]
  refine ⟨.asmS0 rfl (.step (.fresh rfl rfl rfl pmem_valid2) .refl) (pmem_placed _) (share_none h0) fun blk hb => ?_,
    .asmS0UB rfl (.step (.fresh rfl rfl rfl pmem_valid) .refl) (pmem_placed _) fun ⟨m₂, hs, hp⟩ => ?_⟩
  · simp [Mem.update, Mem.envView] at hb; subst hb; simp
  · rw [h0] at hs; cases hs
    exact hp _ rfl rfl

/-- **A block starts in a complete placement**: with `z` not placed,
the block cannot start in the memory as it is (`asmS0` fixes every live
block's address first, `Mem.AllPlaced`), so no later reveal can falsify
its precondition. -/
theorem asm_s0_needs_placement (log : List Event) (k : Cont) (a : Act) :
    ¬ Step L .any log (.stmt (.asm (mkInfo #[] #[]) #[] #[]) k a [] pmem) (some (.asm (mkInfo #[] #[]) []))
      (.wait [.asm (mkInfo #[] #[]) [] [] [] [] k a] pmem.pushView) := by
  have h0 : asmMemory (mkInfo #[] #[]) = false := by simp [asmMemory, mkInfo]
  intro h
  generalize hM : pmem.pushView = M at h
  cases h with
  | asmS0 _ _ hpl hsh _ =>
    rw [h0] at hsh; cases hsh
    have hm := congrArg Mem.popView hM
    simp only [Mem.popView_pushView] at hm
    subst hm
    exact absurd (hpl 0 _ rfl) (by decide)

/-- A block whose contract asks `z` to be at `0x1008`. -/
def atSpec : EnvSpec :=
  { asm := fun _ => { pre := fun _ _ m => ∃ blk, m.blocks 0 = some blk ∧ blk.addr = some 0x1008 } }

/-- The operand of `asm ("" :: "m"(*p))` has a meaning. -/
theorem inMemOK (p : Ptr) : AsmItemsOK T #[] #[] (asmItems (mkInfo #[] #[iM]) #[] #[lv intTy] [.loc p []]) := by
  intro it hit
  simp [asmItems, mkInfo] at hit; subst hit
  exact ⟨fun h => by simp [AsmItem.regOut] at h, fun ⟨_, h⟩ => by simp at h, fun _ => ⟨⟨_, rfl, by decide⟩, rfl⟩⟩

/-- **A precondition on an operand's placement, met**: `asm ("" ::
"m"(z))` under a contract asking `z` to be at `0x1008` starts in the
executions that place it there, and the block receives that address. -/
theorem asm_pre_placement_operand_enter (log : List Event) (k : Cont) (a : Act) :
    ∃ m', Step L atSpec log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp (mkInfo #[] #[iM]) #[] #[lv intTy] [none] 0) k a [] pmem)
      (some (.asm (mkInfo #[] #[iM]) [some (.mk 64 0x1008)]))
      (.wait [.asm (mkInfo #[] #[iM]) [some (.mk 64 0x1008)] [] [⟨0, 0, 4, false, false⟩] [] k a] m') :=
  ⟨_, .asmEnter (rs := [.loc (.blk 0 0 .whole) []]) (xs := [[]]) (ws := []) rfl rfl (inMemOK _)
    (.step (.fresh rfl rfl rfl pmem_valid) .refl) (pmem_placed _)
    (.inMem (p := .blk 0 0 .whole) (fp := []) (n := 4) (al := 4) (b := 0) (off := 0) (base := 0x1008) rfl rfl rfl rfl
      (.blk rfl rfl rfl (by decide) (aligned rfl rfl (by decide))) (.mk (.known rfl rfl rfl) rfl) .nil)
    (nc_reads (by simp [asmFootprints, asmItems, mkInfo, RExpr.touched])) disj_nil
    (share_none (by simp [asmMemory, mkInfo])) ⟨_, rfl, rfl⟩⟩

/-- **And failed**: in the executions that place `z` at `0x1010`, the
same block is undefined (`asmUB`, in a complete placement). -/
theorem asm_pre_placement_operand_ub (log : List Event) (k : Cont) (a : Act) :
    Step L atSpec log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp (mkInfo #[] #[iM]) #[] #[lv intTy] [none] 0) k a [] pmem)
      none .wrong := by
  refine .asmUB (rs := [.loc (.blk 0 0 .whole) []]) rfl rfl (inMemOK _) (.step (.fresh rfl rfl rfl pmem_valid2) .refl)
    (pmem_placed _) (outsDisj_le1 (by decide)) ?_
  rintro ⟨m₁, args, vals, regs, ds, xs, ws, roots, m₂, ha, -, hsh, blk, hb, hadr⟩
  have h0 : asmMemory (mkInfo #[] #[iM]) = false := by simp [asmMemory, mkInfo]
  rw [h0] at hsh; cases hsh
  cases ha with
  | inMem _ hres _ _ hrv hex hrest =>
    simp only [RExpr.loc.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    cases hrv
    cases hrest
    cases hex with
    | mk hr hbx =>
      cases hr with
      | known hb' _ ha' =>
        simp only [Mem.commit, Mem.update, ↓reduceIte, Option.some.injEq] at hb' hbx
        subst hb' hbx
        simp only [asmKill, Mem.envView, Mem.update, ↓reduceIte, Option.map_some, Option.some.injEq] at hb
        subst hb; simp at hadr
      | fresh hb' _ hn =>
        simp only [Mem.commit, Mem.update, ↓reduceIte, Option.some.injEq] at hb'
        subst hb'; simp at hn
  | outW h => exact absurd h (by vdecide)
  | outRW h => exact absurd h (by vdecide)
  | outMem h => exact absurd h (by decide)
  | inVal _ h => cases h

/-- A block of the environment's view (`Mem.envView`) is a block of the
memory, its kind projected (`Block.viewKind`) and its declared type and
effective-type tags and its `envNoWrite` mark erased. -/
theorem envView_blocks {m : Mem} {b : BlockId} {blk : Block} (h : m.envView.blocks b = some blk) :
    ∃ blk₀, m.blocks b = some blk₀ ∧
      blk = { blk₀ with kind := blk₀.viewKind, ty := .unknown, eff := fun _ => none, envNoWrite := false } := by
  simp only [Mem.envView, Option.map_eq_some_iff] at h
  obtain ⟨blk₀, h, rfl⟩ := h
  exact ⟨blk₀, h, rfl⟩

/-- **A precondition met by some placement**: `z` is not placed yet,
and the executions that place it at `0x1008` may start the block
(`asmS0` with `Mem.RevealMore`), in the memory with that placement. -/
theorem asm_pre_placement_enter (log : List Event) (k : Cont) (a : Act) :
    Step L atSpec log (.stmt (.asm (mkInfo #[] #[]) #[] #[]) k a [] pmem) (some (.asm (mkInfo #[] #[]) []))
      (.wait [.asm (mkInfo #[] #[]) [] [] [] [] k a]
        (pmem.update 0 { blkAt 0 (intBytes 0) with addr := some 0x1008 }).pushView) :=
  .asmS0 rfl (.step (.fresh rfl rfl rfl pmem_valid) .refl) (pmem_placed _) (share_none (by simp [asmMemory, mkInfo]))
    ⟨{ blkAt 0 (intBytes 0) with
        addr := some 0x1008, kind := (blkAt 0 (intBytes 0)).viewKind, ty := .unknown, eff := fun _ => none, envNoWrite := false },
      by simp [Mem.envView, Mem.update]; rfl, rfl⟩

/-- `c` (block 0): a placed object defined `const int`. Its kind is
`object true`, as every object the program defines; its constness is
its declared type's (`Block.ConstAt`). -/
def cmem : Mem :=
  { blocks := fun b => if b = 0 then some (blkAt 16 (intBytes 7) (ty := intOf (.object false))) else none,
    next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem cmem_placed : cmem.AllPlaced := by
  intro b blk hb
  simp only [cmem] at hb
  split at hb
  · cases hb; rfl
  · cases hb

/-- A block whose contract asks that `c` be read-only storage. -/
def roSpec : EnvSpec :=
  { asm := fun _ => { pre := fun _ _ m => ∀ blk, m.blocks 0 = some blk → blk.kind = .object false } }

/-- A block whose contract asks that `c` be writable storage. -/
def rwSpec : EnvSpec :=
  { asm := fun _ => { pre := fun _ _ m => ∀ blk, m.blocks 0 = some blk → blk.kind = .object true } }

/-- **An `asm` block's contract sees a `const` object as read-only**
(`Mem.envView`, `Block.viewKind`): with `c` defined `const int`, a
precondition asking for read-only storage holds, so the block starts
(`asmS0`), and one asking for writable storage fails, undefined
(`asmS0UB`), though `c`'s kind is `object true` and the view erases its
declared type. -/
theorem asm_view_const (log : List Event) (k : Cont) (a : Act) :
    Step L roSpec log (.stmt (.asm (mkInfo #[] #[]) #[] #[]) k a [] cmem) (some (.asm (mkInfo #[] #[]) []))
      (.wait [.asm (mkInfo #[] #[]) [] [] [] [] k a] cmem.pushView) ∧
    Step L rwSpec log (.stmt (.asm (mkInfo #[] #[]) #[] #[]) k a [] cmem) none .wrong := by
  have h0 : asmMemory (mkInfo #[] #[]) = false := by simp [asmMemory, mkInfo]
  refine ⟨.asmS0 rfl .refl cmem_placed (share_none h0) fun blk hb => ?_,
    .asmS0UB rfl .refl cmem_placed fun ⟨m₂, hs, hp⟩ => ?_⟩
  · simp only [cmem, Mem.envView, ↓reduceIte, Option.map_some, Option.some.injEq] at hb
    subst hb; rfl
  · rw [h0] at hs; cases hs
    exact absurd (hp _ rfl) (by decide)

/-- **Read-only storage stays read-only in the view**: an untyped block
of kind `object false` (a string literal's, C17 6.4.5p7) is read-only
to an `asm` block's contract and to an external one (`Block.viewKind`,
`Block.shKind`), though it has no `const` declared type. -/
theorem view_readonly_storage :
    (blkAt 16 (intBytes 7) (kind := .object false) (ty := .untyped)).viewKind = .object false ∧
    (blkAt 16 (intBytes 7) (kind := .object false) (ty := .untyped)).shKind = .object false .unit :=
  ⟨rfl, rfl⟩

/-- `x` holds the first byte of a pointer to `y` (block 1, private and
not exposed). -/
def fmem : Mem :=
  { blocks := fun b => if b = 0 then some (blkAt 16 fun i => if i = 0 then .frag (.blk 1 0 .whole) 0 else .undef)
      else if b = 1 then some (blkAt 32 (intBytes 5)) else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- **Reading a pointer's byte exposes without sharing**: a block
without `"memory"` that reads, through the memory input `x`, a byte of
a pointer to `y` sees that byte of `y`'s address (32) and exposes `y`
(as converting the pointer to an integer would), but `y` is not shared:
the block's permissions are still only its operands. -/
theorem asm_frag_read_exposes :
    ∃ m', Mem.AsmOps (fun _ => False) false [⟨0, 0, 4, false, false⟩] fmem [.read 16 32] m' ∧
      (m'.blocks 1).map (fun b => (b.exposed, b.shared)) = some (true, false) :=
  ⟨_, .read (b := 0) (base := 16) (.inl ⟨_, List.mem_singleton_self _, rfl, nofun, rfl, rfl, rfl, by decide, by decide⟩)
    (.fragLive (by simp [Mem.LivePtr, Mem.isAlive, fmem, blkAt, Mem.norm])
      (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil)
    (.inl (by decide)) .none .nil, by decide⟩

/-- **With `"memory"`, reading a pointer's byte shares its pointee**:
the read exposes `y` (as without the clobber), and what the environment
may then reach is shared (`AsmShare` in `Mem.AsmOps.read`), so the block
may write `y`, which was private and is no operand. -/
theorem asm_frag_read_shares :
    ∃ m', Mem.AsmOps (fun _ => False) true [⟨0, 0, 4, false, false⟩] fmem [.read 16 32, .write 32 1] m' := by
  refine ⟨_, .read (b := 0) (base := 16)
    (.inl ⟨_, List.mem_singleton_self _, rfl, nofun, rfl, rfl, rfl, by decide, by decide⟩)
    (.fragLive (by simp [Mem.LivePtr, Mem.isAlive, fmem, blkAt, Mem.norm])
      (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil)
    (.inl (by decide))
    (.memory (.step (.mk (b := 1) ?_ rfl rfl (.mk (.known rfl rfl rfl) rfl)) (.done ?_)))
    (.write (b := 1) (base := 32) (.inr ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩, fun _ => (by writable_bytes)⟩) .nil)⟩
  · exact ⟨by simp [Mem.isAlive, Mem.update, fmem, blkAt],
      .inl ⟨_, rfl, rfl⟩⟩
  · rintro b blk ⟨-, ⟨blk', hb', he⟩ | ⟨_, hv, -⟩ | ⟨b', blk'', i, hb'', -, -, hi, -⟩⟩ hb
    · rcases b with _ | _ | b <;> simp [Mem.update, fmem, blkAt] at hb hb' <;> subst hb hb' <;> simp_all
    · simp at hv
    · rcases b' with _ | _ | b' <;> simp [Mem.update, fmem, blkAt] at hb'' <;> subst hb'' <;> simp at hi

/-- A block whose contract asks that `z`, if live, have an address. -/
def placedSpec : EnvSpec :=
  { asm := fun _ => { pre := fun _ _ m => ∀ blk, m.blocks 0 = some blk → blk.alive = true → blk.addr.isSome = true } }

/-- **No undefined behaviour from an unfixed address**: `z` has no
address yet, but every execution places it, so the precondition holds in
each, and the block is not undefined (`asmS0UB` checks it in a complete
placement, `Mem.AllPlaced`). -/
theorem asm_unplaced_not_ub (log : List Event) (k : Cont) (a : Act) :
    ¬ Step L placedSpec log (.stmt (.asm (mkInfo #[] #[]) #[] #[]) k a [] pmem) none .wrong := by
  have h0 : asmMemory (mkInfo #[] #[]) = false := by simp [asmMemory, mkInfo]
  intro h
  cases h with
  | asmS0PlaceUB _ hn => exact hn pmem_reveal
  | asmS0UB _ _ hpl hn =>
    exact hn ⟨_, share_none h0, fun blk hb _ => by
      obtain ⟨blk₀, hb₀, rfl⟩ := envView_blocks hb; exact hpl 0 blk₀ hb₀⟩

/-- A memory whose one block, `z`, is dead and died with no address
(allocated at clock 0, freed at clock 1). -/
def dmem : Mem :=
  { blocks := fun b => if b = 0 then
        some { blkAt 0 (intBytes 0) (alive := false) with addr := none, born := 0, died := some 1 } else none,
    next := 1, clock := 2, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- A block whose contract asks that `z` have no recorded address. -/
def unrecSpec : EnvSpec :=
  { asm := fun _ => { pre := fun _ _ m => ∀ blk, m.blocks 0 = some blk → blk.addr = none } }

/-- Revealing more addresses keeps every block, and whether it is alive. -/
theorem revealMore_alive {m m₀ : Mem} (h : Mem.RevealMore m m₀) :
    ∀ {b blk}, m.blocks b = some blk → ∃ blk', m₀.blocks b = some blk' ∧ blk'.alive = blk.alive := by
  induction h with
  | refl => exact fun hb => ⟨_, hb, rfl⟩
  | @step _ _ _ b' _ hr _ ih =>
    intro b blk hb
    cases hr with
    | known => exact ih hb
    | fresh hb' =>
      by_cases hbb : b = b'
      · subst hbb; rw [hb] at hb'; cases hb'
        have h1 := @ih b _ (by simp only [Mem.update, ↓reduceIte]; try exact rfl)
        exact h1
      · exact ih (by simp [Mem.update, hbb, hb])
  | dead hr _ ih =>
    intro b blk hb
    cases hr with
    | @fresh b' _ _ _ _ hb' =>
      by_cases hbb : b = b'
      · subst hbb; rw [hb] at hb'; cases hb'
        have h1 := @ih b _ (by simp only [Mem.update, ↓reduceIte]; try exact rfl)
        exact h1
      · exact ih (by simp [Mem.update, hbb, hb])
    | _ => exact ih hb

/-- **An operand-free `asm` entry fixes a dead block's address too**
(`Step.asmS0`, `Mem.AllPlaced`): `z` died with no address, and the
precondition asks that it have none, so no entry satisfies it. Were
`AllPlaced` to ask only the live blocks, `dmem` itself would be placed
and the block would start. -/
theorem asm_entry_places_dead (log : List Event) (k : Cont) (a : Act) (s' : State) :
    ¬ Step L unrecSpec log (.stmt (.asm (mkInfo #[] #[]) #[] #[]) k a [] dmem) (some (.asm (mkInfo #[] #[]) [])) s' := by
  have h0 : asmMemory (mkInfo #[] #[]) = false := by simp [asmMemory, mkInfo]
  intro h
  cases h with
  | asmS0 _ hrm hpl hsh hpre =>
    rw [h0] at hsh; cases hsh
    obtain ⟨blk, hb, -⟩ := revealMore_alive hrm (b := 0) rfl
    have h1 := hpl 0 blk hb
    have h2 : blk.addr = none := hpre { blk with kind := blk.viewKind, ty := .unknown, eff := fun _ => none, envNoWrite := false } (by simp [Mem.envView, hb])
    simp [h2] at h1

/-- Killing dead bytes keeps every block, and whether it is alive. -/
theorem kill_blocks {m : Mem} {b : BlockId} {blk : Block} (rs : List AsmRegion) (h : m.blocks b = some blk) :
    ∃ blk', (asmKill rs m).blocks b = some blk' ∧ blk'.alive = blk.alive := by
  exact ⟨{ blk with contents := fun j => if asmCovers rs true b j && !asmCovers rs false b j then .undef
      else blk.contents j }, by simp only [asmKill, h, Option.map_some], rfl⟩

/-- Killing dead bytes keeps every address. -/
theorem allPlaced_kill {m : Mem} (rs : List AsmRegion) (h : m.AllPlaced) : (asmKill rs m).AllPlaced := by
  intro b blk hb
  simp only [asmKill] at hb
  cases hm : m.blocks b with
  | none => simp [hm] at hb
  | some blk' => simp only [hm, Option.map_some, Option.some.injEq] at hb; subst hb; exact h b blk' hm

/-- An `asm` block with one register input (`iR`) naming no object. -/
def immInfo : AsmInfo := mkInfo #[] #[iR]

theorem hrs1 : ∀ {rs : List RExpr}, [some (RExpr.val (.int 0) [])] = rs.map some → rs = [.val (.int 0) []] := by
  intro rs hh; rcases rs with _ | ⟨_, _ | _⟩ <;> simp at hh; subst hh; rfl

/-- **With `z` not placed, an `asm` block with one register input
(`immInfo`) under a contract asking that `z` have an address is not
`.wrong`** (see `Step.asmUB`, `Step.asmPlaceUB` and `pmem_reveal`). -/
theorem asm_unplaced_operand_not_ub (log : List Event) (k : Cont) (a : Act) :
    ¬ Step L placedSpec log (.expr (.val (.int 0) []) (.asmOp immInfo #[] #[rv intTy] [none] 0) k a [] pmem)
      none .wrong := by
  have h0 : asmMemory immInfo = false := by simp [asmMemory, immInfo, mkInfo]
  intro h
  cases h with
  | asmPlaceUB _ _ _ _ hn => exact hn pmem_reveal
  | asmVolUB _ _ he _ _ _ _ _ _ _ hb hv _ _ hrm =>
    have he' := Array.mem_of_getElem? he
    simp at he' <;> first | (subst he'; exact lv_no_touch hrm hb hv) | (rcases he' with rfl | rfl <;> exact lv_no_touch hrm hb hv)
  | allocaUB _ hp _ _ _ => cases hp
  | atomicUB hp har => cases hp; cases har
  | atomicVolUB hp har => cases hp; cases har
  | atomicHitUB hp har => cases hp; cases har
  | atomicUBSome hp hu => cases hp; cases hu
  | exprUB hp hr => cases hp; cases hr
  | exprUBSome hp hr => cases hp; cases hr <;> (try cases ‹BFRedex _ _ _›) <;> simp [RedInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed] at *
  | exprConflictUB hx => obtain ⟨_, _, _, _, _, hp, -⟩ := hx; cases hp
  | callUB hp => cases hp
  | callPreUB hp | callPreCompUB hp => cases hp
  | stmtExprUB _ hp => cases hp
  | exprAggUB hp => cases hp
  | call _ hc => cases hc <;> (have hp := ‹Plug _ _ _ _›; cases hp)
  | condUB hc => rcases hc with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  | volUB hp hr => cases hp; cases hr
  | asmConflictUB hj => have := List.mem_of_getElem? hj; simp at this
  | asmUB _ hrs _ _ hpl _ hn =>
    obtain rfl := hrs1 hrs
    exact hn ⟨_, _, _, _, _, _, _, _, _, .inVal rfl rfl (.int rfl) .nil,
      (nc_reads (by simp [asmFootprints, asmItems, immInfo, mkInfo, RExpr.touched])), share_none h0,
      fun blk hb _ => by obtain ⟨blk₀, hb₀, rfl⟩ := envView_blocks hb; exact allPlaced_kill [] hpl 0 blk₀ hb₀⟩

/-- A block whose contract asks that `z` have no address. -/
def unplacedSpec : EnvSpec :=
  { asm := fun _ => { pre := fun _ _ m => ∀ blk, m.blocks 0 = some blk → blk.addr = none } }

/-- **And entry places them**: the same block under a contract asking
that `z` have no address cannot start at all (`asmEnter` fixes every
live block's address first). -/
theorem asm_operand_entry_places (log : List Event) (k : Cont) (a : Act) (ev : Event) (s' : State) :
    ¬ Step L unplacedSpec log (.expr (.val (.int 0) []) (.asmOp immInfo #[] #[rv intTy] [none] 0) k a [] pmem)
      (some ev) s' := by
  have h0 : asmMemory immInfo = false := by simp [asmMemory, immInfo, mkInfo]
  intro h
  cases h with
  | atomicVol _ hp hv => cases hp; cases hv
  | call _ hc => cases hc <;> (have hp := ‹Plug _ _ _ _›; cases hp)
  | vol _ hp hr => cases hp; cases hr
  | asmEnter _ hrs _ hrm hpl ha _ _ hsh hpre =>
    obtain rfl := hrs1 hrs
    rw [h0] at hsh; cases hsh
    cases ha with
    | inVal _ _ hta hrest =>
      cases hrest; cases hta
      obtain ⟨blk, hb, -⟩ := revealMore_alive hrm (b := 0) rfl
      obtain ⟨blk', hk, -⟩ := kill_blocks [] hb
      have := allPlaced_kill [] hpl 0 _ hk
      have hz : blk'.addr = none :=
        hpre { blk' with kind := blk'.viewKind, ty := .unknown, eff := fun _ => none, envNoWrite := false } (by simp [Mem.envView, hk])
      rw [hz] at this; cases this
    | outW h => exact absurd h (by vdecide)
    | outRW h => exact absurd h (by vdecide)
    | outMem h => exact absurd h (by decide)
    | inMem _ h => cases h

/-- **A callback from a block runs above it**: its event goes to the
block's history, and the block stays pending under the callee. -/
theorem asm_callback_frames {E : EnvSpec} {log : List Event} {ins rs ds k a stk m f args ops lo top s'}
    (h : Step L E log (.wait (.asm addMemInfo ins [] rs ds k a :: stk) m) (some (.callIn f args ops lo top)) s') :
    (∃ body k' a' m', s' = .stmt body k' a' (.asm addMemInfo ins [.callIn f args ops lo top] rs ds k a :: stk) m') ∨
      s' = .wrong ∨ s' = .envWrong := by
  cases h with
  | envPlaceUB => exact .inr (.inl rfl)
  | callIn => exact .inl ⟨_, _, _, _, rfl⟩
  | callInVol => exact .inl ⟨_, _, _, _, rfl⟩
  | callInUB => exact .inr (.inl rfl)
  | envBad => exact .inr (.inr rfl)
  | asmBad => exact .inr (.inr rfl)

/-- **The callback's return goes back to the block**: the environment has
control again with the block pending, the return in its history, its
snapshot restricted to the addresses then shared (`Mem.sharedMask`). -/
theorem asm_callback_return {E : EnvSpec} {log : List Event} {v k' a' ins hist rs ds k a stk m r sn s'}
    (h : Step L E log (.ret v k' a' (.asm addMemInfo ins hist rs ds k a :: stk) m) (some (.retOut r sn)) s') :
    ∃ m' : Mem, s' = .wait (.asm addMemInfo ins (hist ++ [.retOut r (Snapshot.restrict sn m'.sharedMask)]) rs ds k a :: stk)
      m'.recordRet := by
  cases h with
  | retOut | retOutMem | retOutMemMissing => exact ⟨_, rfl⟩

/-- **A callback into a linked function**: two units each define a
`static void f(void)`, escaped at 64 and 128; a `"memory"` block that
calls the function at 64 starts unit 0's `f` (`Step.callIn`) above the
block, which records the call in its history. -/
theorem asm_callback_linked (log : List Event) (ins : List (Option AbiVal)) (rs : List AsmRegion)
    (ds : List (Ptr × QualType)) (k : Cont) (a : Act) :
    Step SemTestsR4.LS .any log (.wait [.asm addMemInfo ins [] rs ds k a] SemTestsR4.mS) (some (.callIn 64 [] [] 0 0))
      (.stmt SemTestsR1.mainRet0.body (.endBlock [] .stop) (Act.start 0 SemTestsR4.sF SemTestsR1.mainRet0)
        [.asm addMemInfo ins [.callIn 64 [] [] 0 0] rs ds k a] SemTestsR4.mS) :=
  .callIn ⟨trivial, by simp [asmMemory, addMemInfo, mkInfo], nofun⟩ ⟨0, _, "f", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by decide) .nil (.scalar rfl .nil) rfl .nil (Mem.not_envMeets_zero _ _)

/-- **A block may trap** (`asm volatile ("ud2")`): the process ends
abnormally, as at `__builtin_trap()`, when the contract allows it
(`AsmContract.any` does). -/
theorem asm_trap (log : List Event) (ins : List (Option AbiVal)) (hist : List Event) (k : Cont) (a : Act) :
    Step L .any log (.wait [.asm addInfo ins hist [] [] k a] mem) none .trapped :=
  .asmTrap trivial

/-- A block whose contract says it never traps. -/
def noTrapSpec : EnvSpec := { asm := fun _ => { trap := fun _ _ _ => False } }

/-- **A trap the contract rules out is no behaviour**, not even a
violation of the environment: the block has no step to either. -/
theorem asm_trap_forbidden (log : List Event) (ins : List (Option AbiVal)) (hist : List Event) (k : Cont) (a : Act) :
    ¬ Step L noTrapSpec log (.wait [.asm addInfo ins hist [] [] k a] mem) none .trapped ∧
    ¬ Step L noTrapSpec log (.wait [.asm addInfo ins hist [] [] k a] mem) none .envWrong := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> cases h
  rename_i h; exact h

/-- `h` (block 0, at 64), four bytes holding an `int` the environment
allocated, shared: no declared type (`.unknown`, as the environment
allocation rule gives it). -/
def hmem : Mem :=
  { blocks := fun b => if b = 0 then some { blkAt 64 (intBytes 3) true with owner := .envHeap, ty := .unknown } else none,
    next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- **An output freed during the block**: a `"memory"` block whose
register output is the live heap object `h` frees it (`Mem.AsmOps.free`)
and ends; the store of the output after the block is undefined
(`Step.asmStoreUB`), with the block's end in the trace. -/
theorem asm_free_output_ub (log : List Event) (ins : List (Option AbiVal)) (k : Cont) (a : Act) :
    Step L .any log (.wait [.asm addMemInfo ins [] [] [(.blk 0 0 .whole, intTy)] k a] hmem)
      (some (.asmRet [.mk 32 1] [.free 64] none)) .wrong := by
  refine .asmStoreUB trivial (.free (by simp [asmMemory, addMemInfo, mkInfo]) (.free (b := 0) rfl rfl rfl rfl .nil) .nil)
    (.cons (OfAbi.int (n := 4) (by decide) rfl rfl) .nil) ?_
  rintro ⟨m₃, hs⟩
  cases hs with
  | cons _ hst =>
    cases hst with
    | mk hr => cases hr with
      | blk hb hal => simp only [hmem, Mem.free, Mem.update, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp at hal

/-! ### Ambiguous pointers (TS 6010)

`x` (block 0, at 16) and `y` (block 1, at 20) are adjacent, so
`.amb 0 1 0 .whole` is one past `x` and at `y` alike, not resolved yet. -/

def amem : Mem :=
  { blocks := fun b => if b = 0 then some (blkAt 16 (intBytes 7)) else if b = 1 then some (blkAt 20 (intBytes 5))
      else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem amem_placed : amem.AllPlaced := by
  intro b blk hb
  rcases b with _ | _ | b <;> simp [amem] at hb <;> (subst hb; rfl)

/-- The operand designates `y`: a 4-byte access cannot be one past `x`. -/
theorem resolveAmb : amem.Resolve (amem.norm (.amb 0 1 0 .whole)) 4 4 1 0 :=
  show amem.Resolve (.amb 0 1 0 .whole) 4 4 1 0 from .amb rfl rfl rfl (by decide) (aligned rfl rfl (by decide))

/-- **A memory input resolves an ambiguous pointer**: `"m"(*p)` with `p`
both one past `x` and at `y` passes `y`'s address (20), and the choice
is kept: later C code resolves `p` to `y`, never to one past `x`. -/
theorem asm_amb_in_commits (log : List Event) (k : Cont) (a : Act) :
    ∃ m', Step L .any log (.expr (.loc (.amb 0 1 0 .whole) []) (.asmOp (mkInfo #[] #[iM]) #[] #[lv intTy] [none] 0) k a [] amem)
      (some (.asm (mkInfo #[] #[iM]) [some (.mk 64 20)]))
      (.wait [.asm (mkInfo #[] #[iM]) [some (.mk 64 20)] [] [⟨1, 0, 4, false, false⟩] [] k a] m') ∧
      m'.norm (.amb 0 1 0 .whole) = .blk 1 0 .whole :=
  ⟨_, .asmEnter (rs := [.loc (.amb 0 1 0 .whole) []]) (xs := [[]]) (ws := []) rfl rfl
    (fun it hit => by
      simp [asmItems, mkInfo] at hit; subst hit
      exact ⟨fun h => by simp [AsmItem.regOut] at h, fun ⟨_, h⟩ => by simp at h, fun _ => ⟨⟨_, rfl, by decide⟩, rfl⟩⟩)
    .refl amem_placed
    (.inMem (p := .amb 0 1 0 .whole) (fp := []) (n := 4) (al := 4) (b := 1) (off := 0) (base := 20) rfl rfl rfl rfl
      resolveAmb (.mk (.known rfl rfl rfl) rfl) .nil)
    (nc_reads (by simp [asmFootprints, asmItems, mkInfo, RExpr.touched])) disj_nil
    (share_none (by simp [asmMemory, mkInfo])) trivial, by decide⟩

/-- **So does a register output**: `"=r"(*p)` stores after the block to
the object chosen when the block starts, `y`. -/
theorem asm_amb_out_commits (log : List Event) (k : Cont) (a : Act) :
    ∃ m', Step L .any log (.expr (.loc (.amb 0 1 0 .whole) []) (.asmOp outInfo #[lv intTy] #[] [none] 0) k a [] amem)
      (some (.asm outInfo [none]))
      (.wait [.asm outInfo [none] [] [] [(.amb 0 1 0 .whole, intTy)] k a] m') ∧
      m'.norm (.amb 0 1 0 .whole) = .blk 1 0 .whole :=
  ⟨_, .asmEnter (rs := [.loc (.amb 0 1 0 .whole) []]) (xs := [[]]) rfl rfl
    (fun it hit => by
      simp [asmItems, outInfo, mkInfo, oR] at hit; subst hit
      exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ⟨h, _⟩ => absurd h (by vdecide), fun ⟨h, _⟩ => absurd h (by vdecide)⟩)
    .refl amem_placed
    (.outW (b := 1) (off := 0) rfl rfl rfl rfl rfl resolveAmb .nil)
    (nc_reads (by simp [asmFootprints, asmItems, outInfo, mkInfo, RExpr.touched])) (disj_single _)
    (share_none (by simp [asmMemory, outInfo, mkInfo])) trivial, by decide⟩

/-- **And a memory output**: `"=m"(*p)` passes `y`'s address and keeps
the choice. -/
theorem asm_amb_mem_out_commits (log : List Event) (k : Cont) (a : Act) :
    ∃ m', Step L .any log (.expr (.loc (.amb 0 1 0 .whole) []) (.asmOp memOutInfo #[lv intTy] #[] [none] 0) k a [] amem)
      (some (.asm memOutInfo [some (.mk 64 20)]))
      (.wait [.asm memOutInfo [some (.mk 64 20)] [] [⟨1, 0, 4, true, true⟩] [] k a] m') ∧
      m'.norm (.amb 0 1 0 .whole) = .blk 1 0 .whole :=
  ⟨_, .asmEnter (rs := [.loc (.amb 0 1 0 .whole) []]) (xs := [[]]) (ws := []) rfl rfl
    (fun it hit => by
      simp [asmItems, memOutInfo, mkInfo, oM] at hit; subst hit
      exact ⟨fun h => absurd h (by vdecide), fun ⟨h, _⟩ => absurd h (by vdecide), fun _ => ⟨⟨_, rfl, by vdecide⟩, rfl⟩⟩)
    .refl amem_placed
    (.outMem (p := .amb 0 1 0 .whole) (fp := []) (n := 4) (al := 4) (b := 1) (off := 0) (base := 20) rfl rfl rfl rfl rfl
      resolveAmb rfl (by writable_bytes) (.mk (.known rfl rfl rfl) rfl) .nil)
    (nc_reads (by simp [asmFootprints, asmItems, memOutInfo, mkInfo, RExpr.touched])) disj_nil
    (share_none (by simp [asmMemory, memOutInfo, mkInfo])) trivial, by decide⟩

theorem share_mem {info : AsmInfo} {roots : List Val} {m m' : Mem} (h : asmMemory info = true)
    (hc : Mem.ExposeClosure roots m m') : AsmShare (asmMemory info) roots m m' := h ▸ .memory hc

/-! ### A dead output's pointer reaches nothing

`p` (block 0, at 16) holds the only pointer to `y` (block 1, at 32);
both are private. -/

def kmem : Mem :=
  { blocks := fun b => if b = 0 then some { blkAt 16 (fun i => if i < 8 then .frag (.blk 1 0 .whole) i else .undef) (ty := SemTests.fixTy (SemTests.fxPtr SemTests.intTy)) with
        size := 8, align := 8 }
      else if b = 1 then some (blkAt 32 (intBytes 5)) else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem kmem_placed : kmem.AllPlaced := by
  intro b blk hb
  rcases b with _ | _ | b <;> simp [kmem] at hb <;> (subst hb; rfl)

def ptrTy : QualType := .mk (.pointer intTy) {} none

/-- `asm ("" : "=m"(p) :: "memory")`. -/
def memOutMemInfo : AsmInfo := mkInfo #[oM] #[] #["memory"]

/-- **A write-only memory output is made dead before sharing**: with
`"memory"`, the block shares what the environment can then reach, after
`p`'s previous value is made indeterminate (`asmKill`, then `AsmShare`,
`Step.asmEnter`): `p` is shared, but `y`, which only `p`'s dead value
pointed to, is not. -/
theorem asm_dead_out_not_shared (log : List Event) (k : Cont) (a : Act) :
    ∃ m', Step L .any log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp memOutMemInfo #[lv ptrTy] #[] [none] 0) k a [] kmem)
      (some (.asm memOutMemInfo [some (.mk 64 16)]))
      (.wait [.asm memOutMemInfo [some (.mk 64 16)] [] [⟨0, 0, 8, true, true⟩] [] k a] m') ∧
      (m'.blocks 1).map (·.shared) = some false := by
  refine ⟨_, .asmEnter (rs := [.loc (.blk 0 0 .whole) []]) (xs := [[]]) (ws := []) rfl rfl
    (fun it hit => by
      simp [asmItems, memOutMemInfo, mkInfo, oM] at hit; subst hit
      exact ⟨fun h => absurd h (by vdecide), fun ⟨h, _⟩ => absurd h (by vdecide), fun _ => ⟨⟨_, rfl, by vdecide⟩, rfl⟩⟩)
    .refl kmem_placed
    (.outMem (p := .blk 0 0 .whole) (fp := []) (n := 8) (al := 8) (b := 0) (off := 0) (base := 16) rfl rfl rfl rfl rfl
      (.blk rfl rfl rfl (by decide) (aligned rfl rfl (by decide))) rfl (by writable_bytes) (.mk (.known rfl rfl rfl) rfl) .nil)
    (nc_reads (by simp [asmFootprints, asmItems, memOutMemInfo, mkInfo, RExpr.touched])) disj_nil
    (share_mem (by simp [asmMemory, memOutMemInfo, mkInfo])
      (.step (.mk (b := 0) ?_ rfl rfl (.mk (.known rfl rfl rfl) rfl)) (.done ?_))) trivial, by decide⟩
  · exact ⟨by simp [Mem.isAlive, asmKill, Mem.update, Mem.commit, kmem, blkAt], .inl ⟨_, rfl, rfl⟩⟩
  · rintro b blk ⟨-, ⟨blk', hb', he⟩ | ⟨_, hv, -⟩ | ⟨b', blk'', i, hb'', -, hsh, hi, hw⟩⟩ hb
    · rcases b with _ | _ | b <;> simp [asmKill, Mem.update, Mem.commit, kmem, blkAt] at hb hb' <;>
        subst hb hb' <;> simp_all
    · simp at hv
    · obtain ⟨p, hp, -⟩ := hw
      rcases b' with _ | _ | b' <;> simp [asmKill, Mem.update, Mem.commit, kmem, blkAt] at hb''
      · subst hb''
        have : i = 0 := by simp at hi; omega
        subst this
        simp [Mem.getBytes, Mem.wholePtr, asmCovers] at hp
        rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at hp
        simp at hp
      · subst hb''; simp at hsh

/-- `asm ("" : "=r"(x), "=r"(y))`. -/
def xyInfo : AsmInfo := mkInfo #[oR .write, oR .write] #[]

/-- **Two register outputs, each stored to its own object**: the block
starts with both destinations in operand order, and its end stores the
first value to `x` and the second to `y`. -/
theorem asm_two_outputs (log : List Event) (k : Cont) (a : Act) :
    (∃ m', Step L .any log (.expr (.loc (.blk 1 0 .whole) [])
        (.asmOp xyInfo #[lv intTy, lv intTy] #[] [some (.loc (.blk 0 0 .whole) []), none] 1) k a [] mem)
      (some (.asm xyInfo [none, none]))
      (.wait [.asm xyInfo [none, none] [] [] [(.blk 0 0 .whole, intTy), (.blk 1 0 .whole, intTy)] k a] m')) ∧
    ∃ m', Step L .any log (.wait [.asm xyInfo [none, none] [] [] [(.blk 0 0 .whole, intTy), (.blk 1 0 .whole, intTy)] k a] mem)
      (some (.asmRet [.mk 32 1, .mk 32 2] [] none)) (.stmt .null k a [] m') ∧
      (m'.blocks 0).map (fun b => Mem.getBytes b 0 4) = some (([1, 0, 0, 0] : List (BitVec 8)).map .int) ∧
      (m'.blocks 1).map (fun b => Mem.getBytes b 0 4) = some (([2, 0, 0, 0] : List (BitVec 8)).map .int) := by
  refine ⟨⟨_, .asmEnter (rs := [.loc (.blk 0 0 .whole) [], .loc (.blk 1 0 .whole) []]) (xs := [[], []]) rfl rfl
    (fun it hit => by
      simp [asmItems, xyInfo, mkInfo, oR] at hit
      rcases hit with rfl | rfl <;>
        exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ⟨h, _⟩ => absurd h (by vdecide), fun ⟨h, _⟩ => absurd h (by vdecide)⟩)
    .refl (mem_placed _ _)
    (.outW (b := 0) (off := 0) rfl rfl rfl rfl rfl resolveX (.outW (b := 1) (off := 0) rfl rfl rfl rfl rfl resolveY .nil))
    (nc_reads (by simp [asmFootprints, asmItems, xyInfo, mkInfo, RExpr.touched])) ?_
    (share_none (by simp [asmMemory, xyInfo, mkInfo])) trivial⟩,
    ⟨_, .asmRet trivial .nil (.cons (OfAbi.int (n := 4) (by decide) rfl rfl) (.cons (OfAbi.int (n := 4) (by decide) rfl rfl) .nil))
      (.cons rfl (.mk resolveX rfl (by writable_bytes) rfl) (.cons (b := 1) (off := 0) rfl
        (.mk (blk := blkAt 32 (intBytes 5)) (.blk rfl rfl rfl (by decide) (aligned rfl rfl (by decide))) rfl (by writable_bytes) rfl)
        .nil)), by decide, by decide⟩⟩
  · intro i j t u hij hi hj
    match i, j, hi, hj with
    | 0, 0, _, _ => exact absurd rfl hij
    | 0, 1, hi, hj => cases hi; cases hj; exact .inl (by decide)
    | 1, 0, hi, hj => cases hi; cases hj; exact .inl (by decide)
    | 1, 1, _, _ => exact absurd rfl hij

/-- `asm ("" : "=r"(v))` for a `volatile int v`. -/
def vIntTy : QualType := .mk (.int .int) { volatile := true } none

/-- **A volatile register output is refused, not undefined**: its store
after the block would be a volatile access the block's events do not
describe, so the block neither starts nor is undefined
(`AsmItemsOK`, which `Step.asmEnter` and `Step.asmUB` both ask). -/
theorem asm_volatile_out_stuck (log : List Event) (k : Cont) (a : Act) (stk : List Frame) (l : Option Event)
    (s' : State) :
    ¬ Step L .any log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp outInfo #[lv vIntTy] #[] [none] 0) k a stk mem) l s' := by
  intro h
  have hbad : ∀ {rs : List RExpr}, [none].set 0 (some (RExpr.loc (.blk 0 0 .whole) [])) = rs.map some →
      ¬ AsmItemsOK T #[] #[] (asmItems outInfo #[lv vIntTy] #[] rs) := by
    intro rs hh hok
    rcases rs with _ | ⟨_, _ | _⟩ <;> simp at hh
    subst hh
    have := (hok _ (List.mem_singleton_self _)).1 (by decide)
    exact absurd this.1 (by decide)
  cases h with
  | asmPlaceUB _ _ _ _ hn => exact hn ⟨_, .refl, mem_placed _ _⟩
  | asmVolUB _ _ he _ _ _ _ _ _ _ hb hv _ _ hrm =>
    have he' := Array.mem_of_getElem? he
    simp at he' <;> first | (subst he'; exact lv_no_touch hrm hb hv) | (rcases he' with rfl | rfl <;> exact lv_no_touch hrm hb hv)
  | alloca _ _ _ hp _ => cases hp
  | allocaUB _ hp _ _ _ => cases hp
  | atomic _ hp _ ha => cases hp; cases ha
  | atomicVol _ hp hv => cases hp; cases hv
  | atomicUB hp har => cases hp; cases har
  | atomicVolUB hp har => cases hp; cases har
  | atomicHitUB hp har => cases hp; cases har
  | atomicUBSome hp hu => cases hp; cases hu
  | exprStep _ hp hr => obtain ⟨_, hp⟩ := hp.plug; cases hp; cases hr
  | exprUB hp hr => cases hp; cases hr
  | exprUBSome hp hr => cases hp; cases hr <;> (try cases ‹BFRedex _ _ _›) <;> simp [RedInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed] at *
  | exprConflictUB hx => obtain ⟨_, _, _, _, _, hp, -⟩ := hx; cases hp
  | call _ hc => cases hc <;> (have hp := ‹Plug _ _ _ _›; cases hp)
  | trap _ hp => cases hp
  | vol _ hp hr => cases hp; cases hr
  | volUB hp hr => cases hp; cases hr
  | volRMW _ hp hv _ => cases hp; cases hv
  | asmVolRMWConflictUB _ hp hv => cases hp; cases hv
  | volRMWReadConflictUB _ hp hv _ => cases hp; cases hv
  | volRMWUB _ hp hr => cases hp; cases hr
  | callUB hp => cases hp
  | callPreUB hp | callPreCompUB hp => cases hp
  | stmtExprS _ hp => cases hp
  | stmtExprUB _ hp => cases hp
  | exprAggUB hp => cases hp
  | asmNext _ _ hj => have := List.mem_of_getElem? hj; simp [List.set] at this
  | asmConflictUB hj => have := List.mem_of_getElem? hj; simp at this
  | asmEnter _ hrs hok => exact hbad hrs hok
  | asmUB _ hrs hok => exact hbad hrs hok

/-! ### A structure operand of a linked unit -/

/-- `struct P { int a, b; }`. -/
def cP : Composite :=
  { tag := some "P", isUnion := false, size := 8, align := 4, complete := true, hasFlexibleArray := false,
    packed := false,
    members := #[{ name := some "a", type := intTy, offset := 0, align := 4 },
      { name := some "b", type := intTy, offset := 4, align := 4 }] }

/-- One unit, whose composite table has `struct P`. -/
def unitP : Program :=
  { target := "x86_64-linux", composites := #[cP], enums := #[], strings := #[], globals := #[], functions := #[] }

def LP : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitP] }

def pTy : QualType := .mk (.composite 0) {} none

/-- `s` (block 0, at 16), a `struct P`. -/
def smem : Mem :=
  { blocks := fun b => if b = 0 then some { blkAt 16 (intBytes 7) with size := 8, ty := LP.declTy 0 pTy }
      else none,
    next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem smem_placed : smem.AllPlaced := by
  intro b blk hb
  rcases b with _ | b <;> simp [smem] at hb; subst hb; rfl

/-- **A structure memory operand gets its unit's layout**: in a function
of unit 0, `asm ("" :: "m"(s))` for a `struct P s` starts with `s`'s
address and an 8-byte region, the size the unit's composite table
gives (`Linked.comps`). -/
theorem asm_struct_mem_in (log : List Event) (k : Cont) (fn : FunctionDecl) (body : FunctionBody)
    (locals : String → Option BlockId) :
    ∃ m', Step LP .any log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp (mkInfo #[] #[iM]) #[] #[lv pTy] [none] 0) k
        ⟨0, fn, body, locals, none, none, none⟩ [] smem)
      (some (.asm (mkInfo #[] #[iM]) [some (.mk 64 16)]))
      (.wait [.asm (mkInfo #[] #[iM]) [some (.mk 64 16)] [] [⟨0, 0, 8, false, false⟩] [] k ⟨0, fn, body, locals, none, none, none⟩] m') :=
  ⟨_, .asmEnter (rs := [.loc (.blk 0 0 .whole) []]) (xs := [[]]) (ws := []) rfl rfl
    (fun it hit => by
      simp [asmItems, mkInfo] at hit; subst hit
      exact ⟨fun h => by simp [AsmItem.regOut] at h, fun ⟨_, _, _, h⟩ => by simp at h,
        fun _ => ⟨⟨_, rfl, show 0 < 8 by decide⟩, rfl⟩⟩)
    .refl smem_placed
    (.inMem (p := .blk 0 0 .whole) (fp := []) (n := 8) (al := 4) (b := 0) (off := 0) (base := 16) rfl rfl rfl rfl
      (.blk rfl rfl rfl (by decide) (aligned rfl rfl (by decide))) (.mk (.known rfl rfl rfl) rfl) .nil)
    (nc_reads (by simp [asmFootprints, asmItems, mkInfo, RExpr.touched])) disj_nil
    (share_none (by simp [asmMemory, mkInfo])) trivial⟩

/-- A block whose contract allows no response at all. -/
def silentSpec : EnvSpec := { asm := fun _ => { allowed := fun _ _ _ _ => False } }

/-- **The contract decides alone**: an end with a well-typed output and
no operations, or operations within the block's permissions, that the
contract does not allow can only be the environment's violation
(`AsmViolation`'s `allowed` cases). -/
theorem asm_contract_ret_step_bad (log : List Event) (k : Cont) (a : Act) (s' : State) :
    (Step L silentSpec log (.wait [.asm addInfo [] [] [] [(.blk 0 0 .whole, intTy)] k a] mem)
        (some (.asmRet [.mk 32 1] [] none)) s' → s' = .envWrong) ∧
      Step L silentSpec log (.wait [.asm addInfo [] [] [] [(.blk 0 0 .whole, intTy)] k a] mem)
        (some (.asmRet [.mk 32 1] [] none)) .envWrong ∧
    (Step L silentSpec log (.wait [.asm addInfo [] [] [] [] k a] mem) (some (.asmStep [.output 1 65])) s' →
        s' = .envWrong) ∧
      Step L silentSpec log (.wait [.asm addInfo [] [] [] [] k a] mem) (some (.asmStep [.output 1 65])) .envWrong := by
  refine ⟨fun h => ?_, .asmBad ⟨by simp [AbiVal.isUnread], .inr ⟨_, .nil, .inl id⟩⟩, fun h => ?_, .asmBad (.inr ⟨_, .output .nil, id⟩)⟩
  · cases h with
    | asmRet h => exact h.elim
    | asmStoreUB h => exact h.elim
    | asmRetVolUB h => exact h.elim
    | asmBad | envBad => rfl
    | envPlaceUB h => cases h
  · cases h with
    | asmStep h => exact h.elim
    | asmBad | envBad => rfl
    | envPlaceUB h => cases h

/-- `g` (shared, at 48) holds 0, so the environment cannot read 5 there. -/
theorem no_read5 (m₁ : Mem) : ¬ Mem.ReadOK mem 48 5 m₁ := by
  rintro ⟨b, blk, base, m₂, ⟨hb, -, -, hsh, hba, -⟩, hx, hv, -⟩
  rcases b with _ | _ | _ | b <;> simp [mem] at hb <;> subst hb
  · simp [blkAt] at hsh
  · simp [blkAt] at hsh
  · simp [blkAt] at hba; subst hba
    cases hx with
    | other _ _ => simp [blkAt, intBytes, Mem.intByte] at hv

/-- **With no block pending, an impossible read is still no
violation**: an `asmStep` or `asmRet` at the top level whose read
disagrees with memory (`g` holds 0) is impossible, as for the
environment's own responses; one whose operations are possible is the
environment's violation. -/
theorem asm_noblock_impossible_read (log : List Event) :
    ¬ AsmViolation L .any log [] mem (.asmStep [.read 48 5]) ∧
    ¬ AsmViolation L .any log [] mem (.asmRet [] [.read 48 5] none) ∧
    AsmViolation L .any log [] mem (.asmStep []) ∧ AsmViolation L .any log [] mem (.asmRet [] [] none) := by
  have h : ¬ (Mem.EnvBadOps (EnvSpec.any.area log) mem [.read 48 5] ∨
      ∃ m₁, Mem.EnvOps (EnvSpec.any.area log) mem [.read 48 5] m₁) := by
    rintro (hbad | ⟨m₁, hops⟩)
    · cases hbad with
      | readBad hn => exact hn 2 _ 48 ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
      | read hr => exact no_read5 _ hr
    · cases hops with
      | read hr => exact no_read5 _ hr
  exact ⟨h, fun hv => h hv.2, .inr ⟨_, .nil⟩, ⟨by simp, .inr ⟨_, .nil⟩⟩⟩

/-- **An operand's bytes, and no others**: a block without `"memory"`
whose memory output is bytes 1 to 2 of `x` (a member at offset 1, as
`"=m"(s.b)` gives) may write its first and last bytes (17 and 18), but
not the bytes of `x` just before and after (16 and 19). -/
theorem asm_access_operand_bounds :
    (∃ m', Mem.AsmOps (fun _ => False) false [⟨0, 1, 2, true, false⟩] mem [.write 17 1, .write 18 1] m') ∧
    Mem.AsmBadOps (fun _ => False) false [⟨0, 1, 2, true, false⟩] mem [.write 16 1] ∧
    Mem.AsmBadOps (fun _ => False) false [⟨0, 1, 2, true, false⟩] mem [.write 19 1] := by
  have out : ∀ a, (a = 16 ∨ a = 19) →
      Mem.AsmBadOps (fun _ => False) false [⟨0, 1, 2, true, false⟩] mem [.write a 1] := by
    intro a ha
    refine .writeBad fun b blk base h => ?_
    rcases h with ⟨r, hr, hrb, -, hb, -, hba, hlo, hhi⟩ | ⟨h, -⟩
    · simp at hr; subst hr; simp at hrb; subst hrb
      simp [mem] at hb; subst hb; simp [blkAt] at hba; subst hba; simp at hlo hhi; omega
    · cases h
  refine ⟨⟨_, .write (b := 0) (blk := blkAt 16 (intBytes 7)) (base := 16)
      (.inl ⟨_, List.mem_singleton_self _, rfl, fun _ => rfl, rfl, rfl, rfl, by decide, by decide⟩)
      (.write (b := 0) (base := 16)
        (.inl ⟨_, List.mem_singleton_self _, rfl, fun _ => rfl, rfl, rfl, rfl, by decide, by decide⟩) .nil)⟩,
    out 16 (.inl rfl), out 19 (.inr rfl)⟩

/-! ### A volatile read-modify-write in an operand

`asm ("" :: "r"(v = 4), "r"(v++))` for a `volatile int v`, once the
first operand is evaluated (its write of `v` in its footprint), with
`SemTestsVolRMW`'s fixture (`v` at 20, holding 7). -/

/-- `asm ("" :: "r"(...), "r"(...))`. -/
def twoInInfo : AsmInfo := mkInfo #[] #[iR, iR]

def vconfC : ExprCont :=
  .asmOp twoInInfo #[] #[rv intTy, rv intTy] [some (.val (.int 4) [SemTestsVolRMW.wr]), none] 1

theorem vconf_read_conflicts : vconfC.asmConflict [SemTestsVolRMW.rd] :=
  ⟨0, _, rfl, ⟨SemTestsVolRMW.rd, by simp, SemTestsVolRMW.wr, by simp [RExpr.touched],
    ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, Iff.rfl⟩⟩, .inr rfl⟩⟩

/-- **The increment's read conflicts with the earlier operand's write**
(C11 6.5p2): undefined after the read's event, without the write
(`Step.asmVolRMWConflictUB`), and no step makes the write
(`Step.volRMW` asks for no conflict with an earlier operand). -/
theorem asm_vol_rmw_read_conflict_ub (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step SemTestsVolatile.L E log (.expr (SemTestsVolRMW.vinc false true) vconfC k a []
        (SemTestsVolatile.mem 8 SemTestsVolatile.seven SemTestsVolatile.vI2))
      none (.emit [SemTestsVolRMW.rdEv] .wrong) ∧
    ∀ evs e' stk' m', ¬ Step SemTestsVolatile.L E log (.expr (SemTestsVolRMW.vinc false true) vconfC k a []
        (SemTestsVolatile.mem 8 SemTestsVolatile.seven SemTestsVolatile.vI2)) none (.emit evs (.expr e' vconfC k a stk' m')) := by
  obtain ⟨m', hv⟩ := SemTestsVolRMW.vol_postinc_events
  refine ⟨Step.asmVolRMWConflictUB (L := SemTestsVolatile.L)
    (r' := .val (.int 7) [SemTestsVolRMW.rd, SemTestsVolRMW.wr])
    (SemTestsVolatile.noConflict_le1 (SemTestsVolRMW.vinc false true) (by decide)) .here hv
    vconf_read_conflicts, fun evs e' stk' m' h => ?_⟩
  cases h with
  | volRMW _ hp hv' hnc0 hnc =>
    cases hp with
    | here =>
      cases hv' with
      | incDec _ hacc _ _ _ hl =>
        cases hacc
        cases hl with
        | wide _ hl₁ _ hp _ =>
          cases hl₁ with
          | mk hr _ _ =>
            cases hr
            cases hp with
            | mk hb _ _ hex =>
              obtain ⟨i, -, hu⟩ := hex
              simp only [SemTestsVolatile.mem, ↓reduceIte, Option.some.injEq] at hb
              subst hb
              simp only [SemTestsVolatile.blk, SemTestsVolatile.seven] at hu; split at hu <;> cases hu
        | other _ hl =>
        cases hl with
        | mk hres =>
          cases hres
          exact hnc vconf_read_conflicts
    | kid hk hp =>
      rename_i i _ _ _
      match i, hk with
      | 0, hk => cases hk; cases hp; cases hv'
  | call _ hc => cases hc

/-- **The same under a call's temporaries** (C2-int): the increment in
an operand holding a call returned in memory (`ExprCont.tmps`) is
undefined after the read's event (`Step.asmVolRMWConflictTmpsUB`). -/
theorem asm_vol_rmw_read_conflict_tmps_ub (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (bs : List BlockId) :
    Step SemTestsVolatile.L E log (.expr (SemTestsVolRMW.vinc false true) (.tmps bs vconfC) k a []
        (SemTestsVolatile.mem 8 SemTestsVolatile.seven SemTestsVolatile.vI2))
      none (.emit [SemTestsVolRMW.rdEv] .wrong) := by
  obtain ⟨m', hv⟩ := SemTestsVolRMW.vol_postinc_events
  exact Step.asmVolRMWConflictTmpsUB (L := SemTestsVolatile.L)
    (r' := .val (.int 7) [SemTestsVolRMW.rd, SemTestsVolRMW.wr])
    (SemTestsVolatile.noConflict_le1 (SemTestsVolRMW.vinc false true) (by decide)) .here hv
    vconf_read_conflicts

end VerifiedCC.C.SemTestsAsm
