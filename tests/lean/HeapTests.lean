/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic
import TrackerTheorems.Logic.CallHeap
import TrackerTheorems.Logic.CondPtr
import LeanCFrontend.Frontend

/-! Tests of pointer-valued truth tests (`VerifiedCCLogic/Cond.lean`,
`opTruth`): `!p || !p->next` and `p && p->next` over
`struct node { unsigned long key; struct node *next; }`, the forms of
listsort.c's `sort` and `merge` (TRACKER-THEOREMS.md, section 1.1),
checked against the frontend's AST, each with a null `p`, a `p` whose
`next` is null, and one whose `next` is not, and evaluated against
`C.Step`: with `p` null, the read of `p->next` is skipped (C17 6.5.13p4,
6.5.14p4), and the condition's rule needs nothing of it. Likewise
`a ? a : b` and `a ? a->next : b` (`exec_condP`, C17 6.5.15p4), the
branch not picked never evaluated.

Then a call specified over the heap (`TrackerTheorems/Logic/CallHeap.lean`):
`struct node *l = merge(a, b); return l->next->key;`, `merge` meeting
`CalleeSpecH` with `MergePre` and `ListRet` over the lists `1 -> 3` and
`2`, proved through `exec_initPtrCallH`: every execution goes on with `l`
heading the nodes `1 -> 2 -> 3`, so `l->next->key` reads 2; and the
relinking `merge` makes meets `ListRet`, so the return relation can
hold. -/

namespace VerifiedCC.HeapTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

def parse' (file src : String) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect file src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

def src : String :=
  "struct node { unsigned long key; struct node *next; }; int f(struct node *p) { return !p || !p->next; } " ++
  "int g(struct node *p) { return p && p->next; }"

def parsed : Option Ast.Program := match parse' "n.c" src with
  | .ok p => some p
  | .error _ => none

def bodyOf (name : String) : Option Stmt :=
  parsed.bind fun p => ((p.functions.toList.find? (·.name == name)).bind (·.body)).map (·.body)

def ps (c : Nat) : SrcPos := { file := "n.c", line := 1, col := c, offset := c - 1 }
def tInt : QualType := .mk (.int .int) {} none
def tUL : QualType := .mk (.int .ulong) {} none
def tN : QualType := .mk (.composite 1) {} none
def tPN : QualType := .mk (.pointer tN) {} none

/-- `p`, read. -/
def rdP (c : Nat) : Expr := .mk (.conv .lvalue (.mk (.var (.local "p")) tPN .lvalue (ps c)) false false []) tPN .rvalue (ps c)
/-- `p->next`, the lvalue (the frontend's `(*p).next`), its `p` at column `c`. -/
def nextL (c : Nat) : Expr := .mk (.member (.mk (.deref (rdP c) false) tN .lvalue (ps (c + 1))) 1 1) tPN .lvalue (ps (c + 1))
/-- `p->next`, read. -/
def nextR (c : Nat) : Expr := .mk (.conv .lvalue (nextL c) false false []) tPN .rvalue (ps (c + 1))
/-- `!p || !p->next` (`sort`'s test). -/
def fC : Expr :=
  .mk (.logOr (.mk (.logNot (rdP 88)) tInt .rvalue (ps 87)) (.mk (.logNot (nextR 94)) tInt .rvalue (ps 93))) tInt
    .rvalue (ps 90)
/-- `p && p->next` (`merge`'s `a && b`, `sort`'s `fast && fast->next`). -/
def gC : Expr := .mk (.logAnd (rdP 136) (nextR 141)) tInt .rvalue (ps 138)

/-- The composite table entry of `struct node`: `next` at offset 8 of 16. -/
def compN? : Option Composite := parsed.bind (·.composites[1]?)

#guard (compN?.map fun c => (c.size, c.align, c.complete, c.members.toList.map (·.offset))) ==
  some (16, 8, true, [0, 8])
#guard bodyOf "f" == some (.block #[] #[.ret (some fC)])
#guard bodyOf "g" == some (.block #[] #[.ret (some gC)])

/-! ### The context: one unit with `struct node` at entry 1 -/

def cN : Composite :=
  { tag := some "node", isUnion := false,
    members := #[{ name := some "key", type := tUL, offset := 0, align := 8 },
      { name := some "next", type := tPN, offset := 8, align := 8 }],
    size := 16, align := 8, complete := true, hasFlexibleArray := false, packed := false }
def P : Ast.Program :=
  { target := "x86_64-linux", composites := #[default, cN], enums := #[], globals := #[], functions := #[],
    strings := #[] }
def L : Linked := { target := .x86_64_linux, units := [P], profile := fun _ => Profile.base }

#guard compN?.map (fun c => c.members.toList.map (·.type)) == some (cN.members.toList.map (·.type))

section
variable {a : Act} {m : Mem} {bp : BlockId}

/-- A node: a live object block of at least 16 bytes. -/
def NodeAt (m : Mem) (b : BlockId) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ 16 ≤ blk.size

theorem rdP_val {c : Nat} {q : Ptr} (hbp : a.locals "p" = some bp) (hd : declVol ⟨L, a⟩ (.local "p") = false)
    (hp : ptrCellAt m bp 0 8 = some q) : ptrVal ⟨L, a⟩ m (rdP c) = some q := by
  have ha : accessOf L.target (L.enums a.unit) tPN = some (.ptr, 8) := rfl
  have ht : ptrTy tPN = true := rfl
  simp [rdP, ptrVal, readPtr, ht, hd, refBlock, hbp, ha, hp]

/-- `p->next`, read from the node `p` points to. -/
theorem nextR_val {c : Nat} {b : BlockId} {q : Ptr} (hu : a.unit = 0) (hbp : a.locals "p" = some bp)
    (hd : declVol ⟨L, a⟩ (.local "p") = false) (hp : ptrCellAt m bp 0 8 = some (.blk b 0 .whole)) (hn : NodeAt m b)
    (hq : ptrCellAt m b 8 8 = some q) : ptrVal ⟨L, a⟩ m (nextR c) = some q := by
  obtain ⟨blk, hblk, hal, hobj, hsz⟩ := hn
  have hl : locVal ⟨L, a⟩ m (nextL c) = some (.blk b 8 .whole) := by
    rw [nextL, locVal_member, locVal_deref, rdP_val hbp hd hp]
    have hmb : memberOf (L.comps a.unit) 1 1 = some { name := some "next", type := tPN, offset := 8, align := 8 } := by
      rw [hu]; rfl
    have hcs : compSize (L.comps a.unit) 1 = some 16 := by rw [hu]; rfl
    exact memberPtr_blk (X := ⟨L, a⟩) hmb hcs (by decide) hblk hal hobj (by simpa using hsz)
  rw [nextL] at hl
  rw [nextR, nextL, ptrVal_memberPtr (al := 8) rfl (by simp [volFree, namedObj, ptrObj, rdP]) hl rfl, hq]

theorem opVal_rdP {c : Nat} {q : Ptr} (hbp : a.locals "p" = some bp) (hd : declVol ⟨L, a⟩ (.local "p") = false)
    (hp : ptrCellAt m bp 0 8 = some q) : opVal ⟨L, a⟩ m (rdP c) = ptrTruthVal m q :=
  opVal_ptr (rdP_val hbp hd hp) rfl

theorem opVal_nextR {c : Nat} {b : BlockId} {q : Ptr} (hu : a.unit = 0) (hbp : a.locals "p" = some bp)
    (hd : declVol ⟨L, a⟩ (.local "p") = false) (hp : ptrCellAt m bp 0 8 = some (.blk b 0 .whole)) (hn : NodeAt m b)
    (hq : ptrCellAt m b 8 8 = some q) : opVal ⟨L, a⟩ m (nextR c) = ptrTruthVal m q :=
  opVal_ptr (nextR_val hu hbp hd hp hn hq) rfl

theorem node_alive {b : BlockId} (hn : NodeAt m b) : m.aliveB b = true := by
  obtain ⟨blk, hblk, hal, -⟩ := hn
  simp [Mem.aliveB, hblk, hal]

variable (hbp : a.locals "p" = some bp) (hd : declVol ⟨L, a⟩ (.local "p") = false)
include hbp hd

/-! ### `!p || !p->next` -/

/-- **`p` null: 1**, nothing asked of `p->next` (skipped, C17 6.5.14p4). -/
theorem fC_null (hp : ptrCellAt m bp 0 8 = some (.addr 0)) : condVal ⟨L, a⟩ m fC = some 1 := by
  simp [fC, condVal, opVal_rdP hbp hd hp, ptrTruthVal]

/-- `p` a node whose `next` is null: 1. -/
theorem fC_last (hu : a.unit = 0) {b : BlockId} (hp : ptrCellAt m bp 0 8 = some (.blk b 0 .whole)) (hn : NodeAt m b)
    (hq : ptrCellAt m b 8 8 = some (.addr 0)) : condVal ⟨L, a⟩ m fC = some 1 := by
  simp [fC, condVal, opVal_rdP hbp hd hp, opVal_nextR hu hbp hd hp hn hq, ptrTruthVal, node_alive hn]

/-- `p` a node whose `next` is another node: 0. -/
theorem fC_mid (hu : a.unit = 0) {b b' : BlockId} (hp : ptrCellAt m bp 0 8 = some (.blk b 0 .whole)) (hn : NodeAt m b)
    (hq : ptrCellAt m b 8 8 = some (.blk b' 0 .whole)) (hn' : NodeAt m b') : condVal ⟨L, a⟩ m fC = some 0 := by
  simp [fC, condVal, opVal_rdP hbp hd hp, opVal_nextR hu hbp hd hp hn hq, ptrTruthVal, node_alive hn,
    node_alive hn']

/-- A `p` into a block that is not live has no truth (`Mem.ptrTruth`):
the condition is outside `condVal`. -/
theorem fC_dead {b : BlockId} (hp : ptrCellAt m bp 0 8 = some (.blk b 0 .whole)) (hb : m.aliveB b = false) :
    condVal ⟨L, a⟩ m fC = none := by
  have h1 := opVal_rdP (c := 88) hbp hd hp
  simp only [opVal] at h1
  have h2 : opVal ⟨L, a⟩ m (.mk (.logNot (rdP 88)) tInt .rvalue (ps 87)) = none := by
    rw [opVal_int rfl]; simp only [condVal]; rw [h1]; simp [ptrTruthVal, hb]
  simp only [opVal] at h2
  rw [fC, condVal.eq_4, h2]

/-! ### `p && p->next` -/

/-- **`p` null: 0**, nothing asked of `p->next` (skipped, C17 6.5.13p4). -/
theorem gC_null (hp : ptrCellAt m bp 0 8 = some (.addr 0)) : condVal ⟨L, a⟩ m gC = some 0 := by
  simp [gC, condVal, opVal_rdP hbp hd hp, ptrTruthVal]

theorem gC_last (hu : a.unit = 0) {b : BlockId} (hp : ptrCellAt m bp 0 8 = some (.blk b 0 .whole)) (hn : NodeAt m b)
    (hq : ptrCellAt m b 8 8 = some (.addr 0)) : condVal ⟨L, a⟩ m gC = some 0 := by
  simp [gC, condVal, opVal_rdP hbp hd hp, opVal_nextR hu hbp hd hp hn hq, ptrTruthVal, node_alive hn]

theorem gC_mid (hu : a.unit = 0) {b b' : BlockId} (hp : ptrCellAt m bp 0 8 = some (.blk b 0 .whole)) (hn : NodeAt m b)
    (hq : ptrCellAt m b 8 8 = some (.blk b' 0 .whole)) (hn' : NodeAt m b') : condVal ⟨L, a⟩ m gC = some 1 := by
  simp [gC, condVal, opVal_rdP hbp hd hp, opVal_nextR hu hbp hd hp hn hq, ptrTruthVal, node_alive hn,
    node_alive hn']

/-! ### Against `C.Step` -/

variable {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame}

/-- **`return !p || !p->next;` returns 1 for a null `p`**: every
execution, the member read through the null pointer never made (it would
be undefined, C17 6.5.3.2p4). -/
theorem f_null_exec (hp : ptrCellAt m bp 0 8 = some (.addr 0)) :
    Exec L E log (fun st => ∃ m', st = .ret (.int 1) k a stk m') (.stmt (.ret (some fC)) k a stk m) :=
  exec_retC (fC_null hbp hd hp) fun m' _ => .done ⟨m', rfl⟩

/-- **`return p && p->next;` returns 0 for a null `p`**, the read skipped. -/
theorem g_null_exec (hp : ptrCellAt m bp 0 8 = some (.addr 0)) :
    Exec L E log (fun st => ∃ m', st = .ret (.int 0) k a stk m') (.stmt (.ret (some gC)) k a stk m) :=
  exec_retC (gC_null hbp hd hp) fun m' _ => .done ⟨m', rfl⟩

/-- `return !p || !p->next;` returns 0 through two nodes (`c_exec`),
the left operand of the second `!` a member read. -/
theorem f_mid_exec (hu : a.unit = 0) {b b' : BlockId} (hp : ptrCellAt m bp 0 8 = some (.blk b 0 .whole)) (hn : NodeAt m b)
    (hq : ptrCellAt m b 8 8 = some (.blk b' 0 .whole)) (hn' : NodeAt m b') :
    Exec L E log (fun st => ∃ m', st = .ret (.int 0) k a stk m') (.stmt (.ret (some fC)) k a stk m) := by
  have hv := fC_mid hbp hd hu hp hn hq hn'
  c_exec
  all_goals first | exact .done ⟨_, by rw [cvalOf_eq hv]⟩ | simp [hv]

/-- `return p && p->next;` returns 1 through two nodes (`c_exec`). -/
theorem g_mid_exec (hu : a.unit = 0) {b b' : BlockId} (hp : ptrCellAt m bp 0 8 = some (.blk b 0 .whole)) (hn : NodeAt m b)
    (hq : ptrCellAt m b 8 8 = some (.blk b' 0 .whole)) (hn' : NodeAt m b') :
    Exec L E log (fun st => ∃ m', st = .ret (.int 1) k a stk m') (.stmt (.ret (some gC)) k a stk m) := by
  have hv := gC_mid hbp hd hu hp hn hq hn'
  c_exec
  all_goals first | exact .done ⟨_, by rw [cvalOf_eq hv]⟩ | simp [hv]

end

/-! ### A call that relinks a list: `struct node *l = merge(a, b);` -/

def srcM : String :=
  "struct node { unsigned long key; struct node *next; }; " ++
  "struct node *merge(struct node *a, struct node *b); " ++
  "unsigned long h(struct node *a, struct node *b) { struct node *l = merge(a, b); return l->next->key; }"

def parsedM : Option Ast.Program := match parse' "h.c" srcM with
  | .ok p => some p
  | .error _ => none

def bodyM? : Option Stmt :=
  parsedM.bind fun p => ((p.functions.toList.find? (·.name == "h")).bind (·.body)).map (·.body)

def ph (c : Nat) : SrcPos := { file := "h.c", line := 1, col := c, offset := c - 1 }
/-- `x`, a `struct node *` local, read. -/
def rdV (x : String) (c : Nat) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) tPN .lvalue (ph c)) false false []) tPN .rvalue (ph c)
/-- `merge`'s type, `struct node *(struct node *, struct node *)`. -/
def mFty : FunType := .mk tPN [tPN, tPN] false true
def mT : QualType := .mk (.function mFty) {} none
def mP : QualType := .mk (.pointer mT) {} none
def mArgs : Array Expr := #[rdV "a" 181, rdV "b" 184]
/-- `merge(a, b)`. -/
def mCall : Expr := callNE (.global "merge" none) mT (ph 175) mP (ph 175) mArgs mFty false tPN .rvalue (ph 180)
/-- `x->next`, read, `x` at column `c`. -/
def nextOf (x : String) (c : Nat) : Expr :=
  .mk (.conv .lvalue (.mk (.member (.mk (.deref (rdV x c) false) tN .lvalue (ph (c + 1))) 1 1) tPN .lvalue
    (ph (c + 1))) false false []) tPN .rvalue (ph (c + 1))
/-- `l->next`, read. -/
abbrev lNext : Expr := nextOf "l" 195
/-- `l->next->key`, read. -/
def lNextKey : Expr :=
  .mk (.conv .lvalue (.mk (.member (.mk (.deref lNext false) tN .lvalue (ph 202)) 1 0) tUL .lvalue (ph 202))
    false false []) tUL .rvalue (ph 202)

#guard bodyM? == some (.block #["l"] #[.init "l" #[.store #[] mCall], .ret (some lNextKey)])
#guard (parsedM.bind (·.composites[1]?)).map (fun c => c.members.toList.map (·.type)) ==
  some (cN.members.toList.map (·.type))

section
variable {L : Linked} {a : Act} {m : Mem}

/-- The facts of the unit the lemmas read: x86-64, `struct node` at
entry 1 (as `srcM` elaborates, the `#guard`s). -/
structure UnitN (L : Linked) (a : Act) : Prop where
  target : L.target = .x86_64_linux
  comps : L.comps a.unit = #[default, cN]

theorem nodeBlk_fields {b : BlockId} (hn : NodeBlk listNode m b) :
    ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ 16 ≤ blk.size := by
  obtain ⟨blk, hb, ha, hk, hs, -⟩ := hn
  exact ⟨blk, hb, ha, by simp [Block.isObject, hk], hs⟩

/-- `x`, a pointer local of cell `bx`, reads as its cell. -/
theorem rdV_val (hU : UnitN L a) {x : String} {bx : BlockId} {c : Nat} {q : Ptr} (hbx : a.locals x = some bx)
    (hd : declVol ⟨L, a⟩ (.local x) = false) (hp : ptrCellAt m bx 0 8 = some q) :
    ptrVal ⟨L, a⟩ m (rdV x c) = some q := by
  have ha : accessOf L.target (L.enums a.unit) tPN = some (.ptr, 8) := by rw [hU.target]; rfl
  have ht : ptrTy tPN = true := rfl
  simp [rdV, ptrVal, readPtr, ht, hd, refBlock, hbx, ha, hp]

theorem rdV_pure {x : String} {c : Nat} : pureVal ⟨L, a⟩ m (rdV x c) = none := by
  have hi : intTy tPN = false := rfl
  simp [rdV, pureVal, readVal, hi]

/-- `p->i`, the member `i` of `struct node` (offset `off`) through `p`
pointing to a node. -/
theorem member_loc (hU : UnitN L a) {p : Expr} {b : BlockId} {i : Nat} {mb : Member} {t : QualType} {l l' : SrcPos}
    (hp : ptrVal ⟨L, a⟩ m p = some (.blk b 0 .whole)) (hn : NodeBlk listNode m b) (hmb : cN.members[i]? = some mb) :
    locVal ⟨L, a⟩ m (.mk (.member (.mk (.deref p false) tN .lvalue l) 1 i) t .lvalue l') =
      some (.blk b mb.offset .whole) := by
  obtain ⟨blk, hblk, hal, hobj, hsz⟩ := nodeBlk_fields hn
  rw [locVal_member, locVal_deref, hp]
  have hm : memberOf (L.comps a.unit) 1 i = some mb := by rw [hU.comps]; simpa [memberOf] using hmb
  have hcs : compSize (L.comps a.unit) 1 = some 16 := by rw [hU.comps]; rfl
  have hle : mb.offset ≤ 16 := by
    have : i < 2 := by
      rcases Nat.lt_or_ge i 2 with h | h
      · exact h
      · simp [cN, h] at hmb
    match i, this with
    | 0, _ => simp [cN] at hmb; rw [← hmb]; decide
    | 1, _ => simp [cN] at hmb; rw [← hmb]; decide
  have := memberPtr_blk (X := ⟨L, a⟩) (off := 0) hm hcs hle hblk hal hobj (by simpa using hsz)
  rw [Nat.zero_add] at this; exact this

/-- **`l->next->key` reads the second node's key.** -/
theorem lNextKey_val (hU : UnitN L a) {bl b₁ b₂ : BlockId} {k : Int} (hbl : a.locals "l" = some bl)
    (hd : declVol ⟨L, a⟩ (.local "l") = false) (hl : ptrCellAt m bl 0 8 = some (.blk b₁ 0 .whole))
    (hn₁ : NodeBlk listNode m b₁) (hnx : nextAt listNode m b₁ = some (.blk b₂ 0 .whole)) (hn₂ : NodeBlk listNode m b₂)
    (hk : keyAt listNode m b₂ = some k) : pureVal ⟨L, a⟩ m lNextKey = some k := by
  have hnext : ptrVal ⟨L, a⟩ m lNext = some (.blk b₂ 0 .whole) := by
    rw [lNext, nextOf, ptrVal_memberPtr (al := 8) rfl (by simp [volFree, namedObj, ptrObj, rdV])
      (member_loc hU (rdV_val hU hbl hd hl) hn₁ (by rfl)) (by rw [hU.target]; rfl)]
    exact hnx
  rw [lNextKey, pureVal_memberInt (n := 8) (s := false) (al := 8) rfl
    (by simp [volFree, namedObj, ptrObj, lNext, nextOf, rdV]) (member_loc hU hnext hn₂ (by rfl)) (by rw [hU.target]; rfl)]
  exact hk

/-- `x->next`, read from the node `x` points to. -/
theorem nextOf_val (hU : UnitN L a) {x : String} {bx b : BlockId} {c : Nat} {q : Ptr} (hbx : a.locals x = some bx)
    (hd : declVol ⟨L, a⟩ (.local x) = false) (hp : ptrCellAt m bx 0 8 = some (.blk b 0 .whole))
    (hn : NodeBlk listNode m b) (hq : nextAt listNode m b = some q) : ptrVal ⟨L, a⟩ m (nextOf x c) = some q := by
  rw [nextOf, ptrVal_memberPtr (al := 8) rfl (by simp [volFree, namedObj, ptrObj, rdV])
    (member_loc hU (rdV_val hU hbx hd hp) hn (by rfl)) (by rw [hU.target]; rfl)]
  exact hq

/-! #### `a ? a : b` and `a ? a->next : b` (`exec_condP`) -/

def srcC : String :=
  "struct node { unsigned long key; struct node *next; }; " ++
  "struct node *pk(struct node *a, struct node *b) { return a ? a : b; } " ++
  "struct node *nx(struct node *a, struct node *b) { return a ? a->next : b; }"

def bodyC? (name : String) : Option Stmt := match parse' "h.c" srcC with
  | .ok p => ((p.functions.toList.find? (·.name == name)).bind (·.body)).map (·.body)
  | .error _ => none

/-- `a ? a : b`. -/
def pkC : Expr := .mk (.cond (rdV "a" 113) (rdV "a" 117) (rdV "b" 121)) tPN .rvalue (ph 115)
/-- `a ? a->next : b`. -/
def nxC : Expr := .mk (.cond (rdV "a" 183) (nextOf "a" 187) (rdV "b" 197)) tPN .rvalue (ph 185)

#guard bodyC? "pk" == some (.block #[] #[.ret (some pkC)])
#guard bodyC? "nx" == some (.block #[] #[.ret (some nxC)])

section
variable (hU : UnitN L a) {ba bb : BlockId} (hba : a.locals "a" = some ba) (hbb : a.locals "b" = some bb)
  (hda : declVol ⟨L, a⟩ (.local "a") = false) (hdb : declVol ⟨L, a⟩ (.local "b") = false)
  {E : EnvSpec} {log : List Event} {cc : ExprCont} {kk : Cont} {stk : List Frame}
include hU hba hbb hda hdb

/-- **`a ? a : b` with `a` null is `b`.** -/
theorem pk_null (hc : NotAsm cc) {pb : Ptr} (hpa : ptrCellAt m ba 0 8 = some (.addr 0))
    (hpb : ptrCellAt m bb 0 8 = some pb) :
    Exec L E log (fun s => ∃ fp, s = .expr (.val (.ptr pb) fp) cc kk a stk m) (.expr (.src pkC) cc kk a stk m) :=
  exec_condP (bc := false) hc
    ⟨.inr ⟨rdV_pure, _, 0, rdV_val hU hba hda hpa, by simp [ptrTruthVal], rfl⟩, rdV_val hU hbb hdb hpb, ⟨tN, rfl⟩⟩

omit hbb hdb in
/-- **`a ? a : b` with `a` a node is `a`.** -/
theorem pk_node (hc : NotAsm cc) {b : BlockId} (hpa : ptrCellAt m ba 0 8 = some (.blk b 0 .whole))
    (hn : NodeBlk listNode m b) :
    Exec L E log (fun s => ∃ fp, s = .expr (.val (.ptr (.blk b 0 .whole)) fp) cc kk a stk m)
      (.expr (.src pkC) cc kk a stk m) := by
  obtain ⟨blk, hblk, hal, -⟩ := nodeBlk_fields hn
  exact exec_condP (bc := true) hc
    ⟨.inr ⟨rdV_pure, _, 1, rdV_val hU hba hda hpa, by simp [ptrTruthVal, Mem.aliveB, hblk, hal], rfl⟩,
      rdV_val hU hba hda hpa, ⟨tN, rfl⟩⟩

/-- **`a ? a->next : b` with `a` null is `b`**: nothing is asked of
`a->next`, whose read through the null pointer is never made (C17
6.5.15p4). -/
theorem nx_null (hc : NotAsm cc) {pb : Ptr} (hpa : ptrCellAt m ba 0 8 = some (.addr 0))
    (hpb : ptrCellAt m bb 0 8 = some pb) :
    Exec L E log (fun s => ∃ fp, s = .expr (.val (.ptr pb) fp) cc kk a stk m) (.expr (.src nxC) cc kk a stk m) :=
  exec_condP (bc := false) hc
    ⟨.inr ⟨rdV_pure, _, 0, rdV_val hU hba hda hpa, by simp [ptrTruthVal], rfl⟩, rdV_val hU hbb hdb hpb, ⟨tN, rfl⟩⟩

omit hbb hdb in
/-- `a ? a->next : b` with `a` a node is its `next`. -/
theorem nx_node (hc : NotAsm cc) {b : BlockId} {q : Ptr} (hpa : ptrCellAt m ba 0 8 = some (.blk b 0 .whole))
    (hn : NodeBlk listNode m b) (hq : nextAt listNode m b = some q) :
    Exec L E log (fun s => ∃ fp, s = .expr (.val (.ptr q) fp) cc kk a stk m) (.expr (.src nxC) cc kk a stk m) := by
  obtain ⟨blk, hblk, hal, -⟩ := nodeBlk_fields hn
  exact exec_condP (bc := true) hc
    ⟨.inr ⟨rdV_pure, _, 1, rdV_val hU hba hda hpa, by simp [ptrTruthVal, Mem.aliveB, hblk, hal], rfl⟩,
      nextOf_val hU hba hda hpa hn hq, ⟨tN, rfl⟩⟩

end

/-! #### A converted pointer as an operand: `!(const struct node *)p` (`c_exec`) -/

def srcV : String :=
  "struct node { unsigned long key; struct node *next; }; int k(struct node *p) { return !(const struct node *)p; }"

def tPCN : QualType := .mk (.pointer (.mk (.composite 1) { const := true } none)) {} none
/-- `(const struct node *)p`. -/
def cpE : Expr := .mk (.conv .pointerToPointer (rdV "p" 109) true false []) tPCN .rvalue (ph 109)
/-- `!(const struct node *)p`. -/
def vpC : Expr := .mk (.logNot cpE) tInt .rvalue (ph 87)

#guard (match parse' "h.c" srcV with
  | .ok p => ((p.functions.toList.find? (·.name == "k")).bind (·.body)).map (·.body)
  | .error _ => none) == some (.block #[] #[.ret (some vpC)])

/-- **`return !(const struct node *)p;` returns 0 for `p` a node**
(`c_exec`, its operand a pointer conversion). -/
theorem k_node_exec (hU : UnitN L a) {bp b : BlockId} (hbp : a.locals "p" = some bp)
    (hd : declVol ⟨L, a⟩ (.local "p") = false) (hp : ptrCellAt m bp 0 8 = some (.blk b 0 .whole))
    (hn : NodeBlk listNode m b) {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame} :
    Exec L E log (fun st => ∃ m', st = .ret (.int 0) k a stk m') (.stmt (.ret (some vpC)) k a stk m) := by
  obtain ⟨blk, hblk, hal, -⟩ := nodeBlk_fields hn
  have hcast : ptrVal ⟨L, a⟩ m cpE = some (.blk b 0 .whole) := by
    rw [cpE, ptrVal.eq_def]; simp only []
    rw [rdV_val hU hbp hd hp]
    simp [castPtr, rdV, tPN, tPCN, tN, Ast.Expr.ty, addsQuals, QualType.ty, QualType.quals, CType.same, Quals.includes]
  have h1 : opVal ⟨L, a⟩ m cpE = some 1 := by
    rw [opVal_ptr hcast rfl]; simp [ptrTruthVal, Mem.aliveB, hblk, hal]
  simp only [opVal] at h1
  have hv : condVal ⟨L, a⟩ m vpC = some 0 := by
    rw [vpC, condVal.eq_def]; simp only []; rw [h1]; rfl
  c_exec
  all_goals first | exact .done ⟨_, by rw [cvalOf_eq hv]⟩ | simp [hv]

/-! #### The call -/

/-- The merged nodes: `1 -> 3` and `2`. -/
abbrev nsA (b₁ b₃ : BlockId) : List (BlockId × Int) := [(b₁, 1), (b₃, 3)]
abbrev nsB (b₂ : BlockId) : List (BlockId × Int) := [(b₂, 2)]

/-- **What `merge` returns over `1 -> 3` and `2` is `1 -> 2 -> 3`**: the
nodes sorted, by `SortedKeys.eq_of_perm`. -/
theorem merged {b₁ b₂ b₃ : BlockId} {ns : List (BlockId × Int)} (hp : ns.Perm (nsA b₁ b₃ ++ nsB b₂))
    (hs : SortedKeys ns) : ns = [(b₁, 1), (b₂, 2), (b₃, 3)] := by
  refine SortedKeys.eq_of_perm hs (by simp [SortedKeys]) (hp.trans (.cons _ (.swap _ _ _))) ?_
  intro x hx y hy h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all

variable {E : EnvSpec} [E.PreTrue] {log : List Event} {k : Cont} {stk : List Frame} {bm : BlockId}

/-- **`struct node *l = merge(a, b);` then `l->next->key` reads 2**:
`merge` meeting its specification over the lists `1 -> 3` from `a` and
`2` from `b` (`MergePre`, `ListRet`), `l`'s cell `bl` not one of the
nodes. Every execution makes the call and goes on with `l` heading the
list `1 -> 2 -> 3` of the same nodes. -/
theorem init_merge (hU : UnitN L a) {b₁ b₂ b₃ bl : BlockId} {lv : LocalVar} {pa pb : Ptr}
    (hs : CalleeSpecH L E log a (MergePre listNode pa pb (nsA b₁ b₃) (nsB b₂))
      (ListRet listNode (nsA b₁ b₃ ++ nsB b₂) SortedKeys) bm mArgs mFty [.ptr pa, .ptr pb])
    (hI : MergePre listNode pa pb (nsA b₁ b₃) (nsB b₂) m) (hok : MemOK m)
    (hbl : a.locals "l" = some bl) (hlv : a.localVar "l" = some lv) (hpv : PtrVar L.target lv)
    (hd : declVol ⟨L, a⟩ (.local "l") = false) (hcl : ReadAt m bl 0 8 8) (hlt : bl < m.next)
    (hfr : bl ∉ [b₁, b₃, b₂]) (hbm : refBlock ⟨L, a⟩ (.global "merge" none) = some bm)
    (hv : argVals ⟨L, a⟩ m mArgs.toList = some [.ptr pa, .ptr pb]) :
    Exec L E log (fun s => ∃ M, s = .stmt .null k a stk M ∧ pureVal ⟨L, a⟩ M lNextKey = some 2)
      (.stmt (.init "l" #[.store #[] mCall]) k a stk m) := by
  refine exec_initPtrCallH hs hI hok hbl hlv hpv (fun _ _ h => h.ptr) (fun _ _ h => h.readAt hfr hlt hcl) hbm hv ?_
  intro q M hR hokM
  have hclM := hR.readAt hfr hlt hcl
  obtain ⟨-, p, ns, he, hl, hp, hsrt⟩ := hR
  cases he
  rw [merged hp hsrt] at hl
  obtain ⟨rfl, hn₁, -, p₂, hx₁, rfl, hn₂, hk₂, -⟩ := hl
  have hnot : ∀ b ∈ [b₁, b₃, b₂], b ≠ bl := fun b hb e => hfr (e ▸ hb)
  refine .done ⟨_, rfl, lNextKey_val hU hbl hd (ptrCellAt_storePtrMem hclM _) (hn₁.setMem _ _) ?_ (hn₂.setMem _ _) ?_⟩
  · rw [nextAt_of_blocks (setMem_blocks_ne (hnot b₁ (by simp)))]; exact hx₁
  · rw [keyAt_of_blocks (setMem_blocks_ne (hnot b₂ (by simp)))]; exact hk₂

/-- The arguments `a` and `b`, pointer locals, read as their cells. -/
theorem mArgs_val (hU : UnitN L a) {ba bb : BlockId} {pa pb : Ptr} (hba : a.locals "a" = some ba)
    (hbb : a.locals "b" = some bb) (hda : declVol ⟨L, a⟩ (.local "a") = false)
    (hdb : declVol ⟨L, a⟩ (.local "b") = false) (hpa : ptrCellAt m ba 0 8 = some pa)
    (hpb : ptrCellAt m bb 0 8 = some pb) : argVals ⟨L, a⟩ m mArgs.toList = some [.ptr pa, .ptr pb] := by
  simp [mArgs, argVals, argVal, rdV_pure, rdV_val hU hba hda hpa, rdV_val hU hbb hdb hpb]

/-! #### The specification is met by the relinking `merge` makes -/

/-- **`merge`'s relinking meets `ListRet`**: from `MergePre` over `1 -> 3`
and `2` in a sound memory, storing `2`'s node as `1`'s `next` and `3`'s
as `2`'s gives the memory of a return with `ListRet`, the value `1`'s
node: the return relation can hold. -/
theorem merge_relink {b₁ b₂ b₃ : BlockId} {pa pb : Ptr} (hI : MergePre listNode pa pb (nsA b₁ b₃) (nsB b₂) m)
    (hok : MemOK m) :
    ListRet listNode (nsA b₁ b₃ ++ nsB b₂) SortedKeys m (.ptr (.blk b₁ 0 .whole))
      (storePtrMem (storePtrMem m b₂ 8 (.blk b₃ 0 .whole)) b₁ 8 (.blk b₂ 0 .whole)) := by
  obtain ⟨ha, hb, -, -, hnd⟩ := hI
  obtain ⟨rfl, hn₁, hk₁, p₃, -, hl₃⟩ := ha
  obtain ⟨rfl, hn₂, hk₂, -, -, -⟩ := hb
  have hnd' : (b₁ ≠ b₃ ∧ b₁ ≠ b₂) ∧ b₃ ≠ b₂ := by simpa using hnd
  obtain ⟨⟨h13, h12⟩, h32⟩ := hnd'
  have hl₃' : ListAt listNode m (.blk b₃ 0 .whole) [(b₃, 3)] := by
    have e : p₃ = .blk b₃ 0 .whole := hl₃.1
    subst e; exact hl₃
  have hw := listNode_wf
  have hm₁ : ListAt listNode (storePtrMem m b₂ 8 (.blk b₃ 0 .whole)) (.blk b₂ 0 .whole) [(b₂, 2), (b₃, 3)] :=
    LSeg.cons_setNext hw hn₂ hk₂ (by simp [Ne.symm h32]) hl₃'
  have hm₂ := LSeg.cons_setNext hw (hn₁.setMem _ _)
    (by rw [keyAt_of_blocks (setMem_blocks_ne h12)]; exact hk₁) (by simp [h12, h13]) hm₁
  have hwr : WrAt (cellsOf (nsA b₁ b₃ ++ nsB b₂)) m (storePtrMem (storePtrMem m b₂ 8 (.blk b₃ 0 .whole)) b₁ 8 (.blk b₂ 0 .whole)) :=
    .set (.set .refl (by simp)) (by simp)
  refine ⟨⟨_, hwr, KeepsP.refl (hwr.fresh hok.fresh)⟩, _, _, rfl, hm₂, ?_, by simp [SortedKeys]⟩
  exact .cons _ (.swap _ _ _)

end

/-! ### Conversions of ambiguous pointers

A pointer `malloc` returns, stored and read back, may be ambiguous
(`.amb b₁ b₂ i s`: one past `b₁` or the start of `b₂`). `castPtr` keeps
it unchanged in a conversion from `void *` (`fromVoidPtr`: no alignment
check, `Conv.ptrToPtr`), the form of `g = malloc(..)` and of nauty's
`(type *)ALLOCS(..)`, and in one to a type of alignment 1 (`free(g)`'s
`graph *` to `void *`); an identity cast such as nauty's `GRAPHROW`,
`(set *)(g)` for `graph *g` with `set` and `graph` both `setword`, is
elaborated as `.conv .cast` and keeps any pointer (`ptrVal_cast`). An
ambiguous pointer to a type aligned more than 1, from a pointer to a
non-`void` type, is not covered. -/

section AmbCasts

def castSrc : String :=
  "typedef unsigned long setword; typedef setword set; typedef setword graph; " ++
  "set *row(graph *g) { return (set *)(g); } int *fromV(void *p) { return (int *)p; } " ++
  "void *toV(graph *g) { return g; }"

/-- The conversion kind of the expression function `name` returns. -/
def retConv (name : String) : Option ConvKind :=
  match parse' "c.c" castSrc with
  | .ok p =>
    let body : Option Stmt := ((p.functions.toList.find? (·.name == name)).bind (·.body)).map (·.body)
    match body with
    | some (.block #[] #[.ret (some (.mk (.conv k _ _ _ _) _ _ _))]) => some k
    | _ => none
  | .error _ => none

#guard retConv "row" == some .cast
#guard retConv "fromV" == some .pointerToPointer
#guard retConv "toV" == some .pointerToPointer

def tV : QualType := .mk .void {} none
def tPV : QualType := .mk (.pointer tV) {} none
def tPI : QualType := .mk (.pointer tInt) {} none
def tPUL : QualType := .mk (.pointer tUL) {} none

/-- `(int *)p` and `(set *)p` from `void *` keep an ambiguous pointer. -/
example {X : Ctx} {m : Mem} {b₁ b₂ i : Nat} {s : PtrSub} :
    castPtr X m tPV.ty tPI.ty (.amb b₁ b₂ i s) = some (.amb b₁ b₂ i s) ∧
      castPtr X m tPV.ty tPUL.ty (.amb b₁ b₂ i s) = some (.amb b₁ b₂ i s) :=
  ⟨castPtr_of_fromVoidPtr _ rfl, castPtr_of_fromVoidPtr _ rfl⟩

/-- `g = malloc(..)`, unambiguous: the start of a block `EnvOps.alloc`
makes (recorded alignment 1, a 16-aligned address), from `void *` to a
pointer to the 8-aligned `set`, is kept, whatever the block's recorded
alignment (`fromVoidPtr`). -/
example {X : Ctx} {m : Mem} {n a : Nat} {blk : Block}
    (hb : (m.alloc n 1 .unknown (.object true) .envHeap false).1.blocks m.next = some blk) :
    castPtr X ((m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
        { blk with addr := some a, exposed := true, shared := true })
      tPV.ty tPUL.ty (.blk m.next 0 .whole) = some (.blk m.next 0 .whole) :=
  castPtr_of_fromVoidPtr _ rfl

/-- `free(g)`'s `graph *` to `void *` keeps an ambiguous pointer, when
`void` asks alignment 1 (`ptrAlign`'s fallback). -/
example {X : Ctx} {m : Mem} {b₁ b₂ i : Nat} {s : PtrSub}
    (h1 : ptrAlign X.L.target (X.L.prog X.act.unit) tV = 1) :
    castPtr X m tPUL.ty tPV.ty (.amb b₁ b₂ i s) = some (.amb b₁ b₂ i s) := by
  have hq : addsQuals tPUL.ty tV = false := by decide
  simp [castPtr, tPUL, tPV, QualType.ty] at hq ⊢
  simp [hq, fromVoidPtr, h1]

/-- `GRAPHROW`'s identity cast keeps an ambiguous pointer. -/
example {X : Ctx} {m : Mem} {e : Expr} {b₁ b₂ i : Nat} {s : PtrSub} {l : SrcPos}
    (hp : ptrVal X m e = some (.amb b₁ b₂ i s)) (he : e.ty = tPUL) :
    ptrVal X m (.mk (.conv .cast e true false []) tPUL .rvalue l) = some (.amb b₁ b₂ i s) :=
  ptrVal_cast hp (by rw [he]; rfl)

/-- To a type aligned more than 1, from `unsigned long *`, an ambiguous
pointer is not covered. -/
example {X : Ctx} {m : Mem} {b₁ b₂ i : Nat} {s : PtrSub}
    (h4 : ptrAlign X.L.target (X.L.prog X.act.unit) tInt = 4) :
    castPtr X m tPUL.ty tPI.ty (.amb b₁ b₂ i s) = none := by
  have hq : addsQuals tPUL.ty tInt = false := by decide
  have hv : fromVoidPtr tPUL.ty = false := rfl
  simp [castPtr, tPUL, tPI, QualType.ty] at hq hv ⊢
  simp [hq, hv, h4]

end AmbCasts

end VerifiedCC.HeapTests
