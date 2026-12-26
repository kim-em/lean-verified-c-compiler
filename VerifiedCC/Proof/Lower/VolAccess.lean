/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Instr.Sem
import VerifiedCC.Proof.CStep.Mem
import VerifiedCC.IR.Instr.LoadV
import VerifiedCC.Proof.CStep.SimPlug

/-!
# The access-level volatility fact

`Lc`'s four ordinary memory instructions (`load`, `store`, `init`,
`copy`) are undefined on a volatile byte (`IR.NoVolHit`). The lowering's
proof discharges that premise at each ordinary access it emits from one
fact about the C state, `VolAccAt`: an ordinary access (`OrdAccess`) of
a redex C's evaluation of the state's expression reaches that hits a
volatile byte makes the redex undefined (`C.RedUB`), so where C's redex
is not undefined, the access hits none. The initialisations of an
automatic object, which are steps of C's statements rather than
redexes, use `LocalNoVol`: the blocks of the locals have no volatile
byte.

`VolAccAt` names `RedUB` and `NoVolHit` only, not how the C semantics
judges a volatile touch (`C.VolTouch`) nor how a block records its
volatile bytes (only `LocalNoVol` reads that), so that the sites survive
a change of either.

The first comes from the designation invariant (`InvAt.volAcc`, by
`volAccAt_of`, DesigAcc.lean; volatile part (c), c-2a-ii, which replaced
`InvAt.novol`, see `OrdAccess`), the second from the activations' blocks'
declared types (`InvAt.localTys`: the `LocalNoVol` lemmas
`LocalTys.noVol`, `InvAt.stmtNoVol`, `InvAt.initNoVol`, Rel.lean,
`InvAt.zeroNoVol`, InitZero.lean, `InvAt.stringNoVol`, InitString.lean). Besides, the
steps of an access between its read and its write keep each block's
volatile bytes (`VolKeep`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR
open VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Proof.CStep

/-- **The ordinary accesses the lowering emits, as C's redexes make
them**, of `n` bytes at offset `off` of block `b` in memory `m`: a
scalar access through a non-volatile lvalue (`accessed`: a lvalue
conversion, an assignment, a compound assignment, an increment or
decrement; at the bytes `Mem.Load` and `Mem.Store` resolve), a whole
read or store of a structure or union with no volatile part through a
non-volatile lvalue (`Red.loadAgg`, `Red.assignAgg`), either operand
of `__builtin_memcpy`, and the structure `va_start` stores. Each
constructor restates the premises of the `RedUB` rule for that access
(`RedUB.volObj`, `RedUB.volAgg`, `RedUB.volCopy`, `RedUB.volVa`) other
than the touch itself; like `RedUB.volObj`, a scalar access excludes the
entry read of a volatile parameter (`C.EntryRead`, the C model's silent
load of parameter binding, which is defined).

The obligation this states, for volatile part (c), c-2a-ii (once the
units may define volatile objects of static storage duration): in a
state where every named lvalue's evaluated location lies in the block of
the object it names (the designation invariant), each such access that
hits a volatile byte of its block (`¬ IR.NoVolHit`) touches an object
defined `volatile`, by its designation or by the bytes, and so is
undefined (`VolAccAt`). It is not vacuous then: an access through a
pointer converted from a volatile object's address, or out of a named
object's bytes into a volatile one's, hits a volatile byte, and C's rule
makes it undefined, so `VolAccAt` holds of each state C reaches. -/
inductive OrdAccess (X : C.Ctx) (r : C.RExpr) (m : C.Mem) : C.BlockId → Nat → Nat → Prop
  | scalar {p t e c al b off} : C.accessed r = some (p, t, e) → t.quals.volatile = false → ¬ C.EntryRead X r →
      C.accessOf X.L.target (X.L.enums X.act.unit) t = some (c, al) → m.Resolve (m.norm p) c.size al b off →
      C.RedInSlice X.L.target (X.L.enums X.act.unit) r → OrdAccess X r m b off c.size
  | agg {p t e k n al b off} : C.accessed r = some (p, t, e) → t.quals.volatile = false →
      ¬ C.VolIn (X.L.comps X.act.unit) t → t.ty = .composite k →
      C.objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) t.ty = some n →
      C.objAlign X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) t.ty = some al → m.Resolve (m.norm p) n al b off →
      OrdAccess X r m b off n
  | copy {args nm fe ty d s fd fs fn q b off} {n : Int} :
      r = .op (.builtin .memcpy args nm fe) ty [.val (.ptr d) fd, .val (.ptr s) fs, .val (.int n) fn] →
      0 < n.toNat → (q = d ∨ q = s) → m.Resolve (m.norm q) n.toNat 1 b off → OrdAccess X r m b off n.toNat
  /-- `va_start`'s store of the structure (`Red.vaStart`, `RedUB.volVa`;
  varargs-defs PR 1b). -/
  | va {args nm fe ty p fp b off} : r = .op (.builtin .vaStart args nm fe) ty [.val (.ptr p) fp] →
      m.Resolve (m.norm p) vaListSize 8 b off → RedInSlice X.L.target (X.L.enums X.act.unit) r → OrdAccess X r m b off vaListSize
  /-- `va_copy`'s read of the source structure and store of the
  destination's (`Red.vaCopy`, `RedUB.volVa`; varargs-defs PR 3). -/
  | vaCopy {args nm fe ty d s fd fs q b off} :
      r = .op (.builtin .vaCopy args nm fe) ty [.val (.ptr d) fd, .val (.ptr s) fs] → (q = d ∨ q = s) →
      m.Resolve (m.norm q) vaListSize 8 b off → RedInSlice X.L.target (X.L.enums X.act.unit) r → OrdAccess X r m b off vaListSize
  /-- `va_arg`'s read and store of the structure (`Red.vaArgReg` and the
  others, `RedUB.volVa`; varargs PR 2-i). -/
  | vaArg {ap ty p fp b off} : r = .op (.vaArg ap) ty [.val (.ptr p) fp] →
      m.Resolve (m.norm p) vaListSize 8 b off → RedInSlice X.L.target (X.L.enums X.act.unit) r → OrdAccess X r m b off vaListSize

/-- **The access-level fact**, of the expression `x` in memory `m` (of
activation `a` of the linked program `L`): every ordinary access
(`OrdAccess`) of a redex C's evaluation of `x` reaches (`RStar`, in a
context `K`), whose redex is not undefined there (`C.RedUB`), hits no
volatile byte of `Lc`'s (`IR.NoVolHit`). Where `Lc`'s access is stuck on
a volatile byte, C's redex is therefore undefined.

It is stated of the redexes C reaches from the state's expression, not
of every redex, because the unrestricted form is false once volatile
objects are admitted: the redex `conv lvalue (var y) [.loc p]` with `y`
naming a non-volatile object and `p` a location in a volatile object's
block touches, by its designation (`y`), no volatile object, so it is not
undefined, yet `Lc`'s load at `p` hits a volatile byte. No state C
reaches has that redex: there the designation invariant puts `p` in
`y`'s block. -/
def VolAccAt (L : C.Linked) (a : C.Act) (x : C.RExpr) (m : C.Mem) : Prop :=
  ∀ K r m', IsCtx K → RStar L a x m (K r) m' → ∀ b off n, OrdAccess ⟨L, a⟩ r m' b off n →
    ¬ C.RedUB ⟨L, a⟩ r m' → IR.NoVolHit m' b off n

namespace VolAccAt

variable {L : C.Linked} {a : C.Act}

/-- The fact at the redex itself. -/
theorem here {r : C.RExpr} {m : C.Mem} (h : VolAccAt L a r m) {b off n} (ho : OrdAccess ⟨L, a⟩ r m b off n)
    (hu : ¬ C.RedUB ⟨L, a⟩ r m) : IR.NoVolHit m b off n :=
  h (fun x => x) r m IsCtx.id .refl b off n ho hu

/-- The fact after redex steps. -/
theorem star {x x' : C.RExpr} {m m' : C.Mem} (h : VolAccAt L a x m) (hs : RStar L a x m x' m') :
    VolAccAt L a x' m' :=
  fun K r m'' hK hs' => h K r m'' hK (hs.trans hs')

/-- The fact of a subexpression in a context. -/
theorem ctx {K : C.RExpr → C.RExpr} (hK : IsCtx K) {x : C.RExpr} {m : C.Mem} (h : VolAccAt L a (K x) m) :
    VolAccAt L a x m :=
  fun K' r m' hK' hs => h (fun y => K (K' y)) r m' (hK.comp hK') (hs.ctx hK)

end VolAccAt

/-- **A block with no volatile byte**: a property of the block alone
(no bit of it is volatile, `Block.VolatileAt`, of its declared type; the
one definition here that reads which bits of a block are volatile). The
plain initialisations of an automatic object, which are steps of C's
statements rather than redexes, need it of the object they initialise
(`InvAt.zeroNoVol`, `InvAt.stringNoVol`, `InvAt.initNoVol`). They obtain
it by `LocalTys.noVol` from the admitted-object premise `ObjsVolOK` (the
object has `TyNoVol` or is `AutoVolTy`) and the typing's exclusion of
`AutoVolTy` for that initialisation. -/
def LocalNoVol (m : C.Mem) (b : C.BlockId) : Prop := ∀ blk, m.blocks b = some blk → ∀ j k, ¬ blk.VolatileAt j k

theorem LocalNoVol.of_blocks {m m' : C.Mem} {b : C.BlockId} (h : LocalNoVol m b) (hb : m'.blocks = m.blocks) :
    LocalNoVol m' b :=
  fun blk h' => h blk (hb ▸ h')

theorem LocalNoVol.hit {m : C.Mem} {b : C.BlockId} (h : LocalNoVol m b) (off n : Nat) : IR.NoVolHit m b off n :=
  IR.NoVolHit.of_none h

/-! ### Steps that keep each block's volatile bytes -/

/-- Every access that hits no volatile byte in `m` hits none in `m'`. -/
def VolKeep (m m' : C.Mem) : Prop := ∀ b off n, IR.NoVolHit m b off n → IR.NoVolHit m' b off n

namespace VolKeep

theorem refl (m : C.Mem) : VolKeep m m := fun _ _ _ h => h

theorem trans {m₁ m₂ m₃ : C.Mem} (h₁ : VolKeep m₁ m₂) (h₂ : VolKeep m₂ m₃) : VolKeep m₁ m₃ :=
  fun b off n h => h₂ b off n (h₁ b off n h)

theorem of_blocks {m m' : C.Mem} (h : m'.blocks = m.blocks) : VolKeep m m' :=
  fun _ _ _ hv blk hb => hv blk (h ▸ hb)

/-- Replacing a block by one with its volatile bits. -/
theorem update {m : C.Mem} {b : C.BlockId} {blk blk' : C.Block} (hb : m.blocks b = some blk)
    (hv : blk'.VolatileAt = blk.VolatileAt) : VolKeep m (m.update b blk') := by
  intro b' off n hn blk'' hb''
  rw [update_blocks] at hb''
  split at hb''
  · next he =>
    cases hb''; subst he
    have := hn blk hb
    unfold C.Block.VolBits at this ⊢
    rwa [hv]
  · exact hn _ hb''

theorem setBytes {m : C.Mem} {b : C.BlockId} {blk : C.Block} (hb : m.blocks b = some blk) (o : Nat)
    (bs : List C.AByte) : VolKeep m (m.update b (C.Mem.setBytes blk o bs)) :=
  update hb rfl

theorem commit (m : C.Mem) (p : C.Ptr) (s : Bool) : VolKeep m (m.commit p s) :=
  of_blocks (commit_blocks m p s)

theorem commitAdd (m : C.Mem) (p : C.Ptr) (k : Int) : VolKeep m (m.commitAdd p k) :=
  of_blocks (commitAdd_blocks m p k)

theorem reveal {m m' : C.Mem} {b : C.BlockId} {a : Nat} (h : Reveal m b m' a) : VolKeep m m' := by
  cases h with
  | known => exact refl _
  | @fresh blk _ hb => exact update hb rfl

theorem revealPtr {m m' : C.Mem} {q : C.Ptr} (h : RevealPtr m q m') : VolKeep m m' := by
  cases h with
  | blk hr => exact reveal hr
  | addr => exact refl _
  | amb hr => exact reveal hr

theorem revealDead {m m' : C.Mem} {q : C.Ptr} (h : RevealDead m q m') : VolKeep m m' := by
  cases h with
  | known => exact refl _
  | @fresh _ _ _ blk _ hb => exact update hb rfl
  | none => exact refl _
  | other => exact refl _

theorem revealFrags {m m' : C.Mem} {bs : List C.AByte} (h : RevealFrags m bs m') : VolKeep m m' := by
  induction h with
  | nil => exact refl _
  | fragLive _ hq _ ih => exact (revealPtr hq).trans ih
  | fragDead _ hd _ ih => exact (revealDead hd).trans ih
  | other _ _ ih => exact ih

theorem expose {m m' : C.Mem} {b a} (h : Expose m b m' a) : VolKeep m m' := by
  cases h with
  | @mk m₁ blk _ hr hb => exact (reveal hr).trans (update hb rfl)

theorem ptrToInt {m m' : C.Mem} {p v} (h : PtrToInt m p m' v) : VolKeep m m' := by
  cases h with
  | blk _ _ h => exact expose h
  | addr => exact refl _
  | amb h => exact expose h

theorem exposeFrags {m m' : C.Mem} {bs} (h : ExposeFrags m bs m') : VolKeep m m' := by
  induction h with
  | nil => exact refl _
  | fragLive _ h _ ih => exact (ptrToInt h).trans ih
  | fragDead _ hd _ ih => exact (revealDead hd).trans ih
  | other _ _ ih => exact ih

theorem decode {m m' : C.Mem} {c bs v} (h : Decode m c bs m' v) : VolKeep m m' := by
  cases h with
  | ptrWhole => exact refl _
  | ptrInts _ h => exact (revealFrags h).trans (of_blocks rfl)
  | int h => exact exposeFrags h
  | bool h => exact exposeFrags h
  | flt h => exact exposeFrags h
  | cplx h => exact exposeFrags h
  | indet _ _ h => exact exposeFrags h
  | ptrIndet _ h => exact revealFrags h
  | fnWhole => exact refl _
  | fnInts _ h => exact revealFrags h
  | fnIndet _ h => exact revealFrags h

theorem load {m m' : C.Mem} {c al p b off v} (h : m.Load c al p b off m' v) : VolKeep m m' := by
  cases h with
  | mk _ _ hd => exact (commit m p true).trans (decode hd)

theorem loadV {m m' : C.Mem} {c al p b off v} (h : m.LoadV c al p b off m' v) : VolKeep m m' := by
  rcases loadV_frame h with h | ⟨_, _, _, _, hl, hb₀, rfl, -⟩ | ⟨_, _, _, _, _, -, hbw, -, hlw⟩
  · exact load h
  · exact (load hl).trans (setBytes hb₀ _ _)
  · exact (setBytes hbw _ _).trans (load hlw)

end VolKeep

theorem _root_.VerifiedCC.IR.NoVolHit.keep {m m' : C.Mem} {b off n} (h : IR.NoVolHit m b off n) (hk : VolKeep m m') :
    IR.NoVolHit m' b off n :=
  hk b off n h

/-- Equal memories' blocks give the same `NoVolHit`. -/
theorem _root_.VerifiedCC.IR.NoVolHit.of_blocks {m m' : C.Mem} {b off n} (h : IR.NoVolHit m b off n)
    (hb : m'.blocks = m.blocks) : IR.NoVolHit m' b off n :=
  h.keep (VolKeep.of_blocks hb)

/-! ### The bytes an access resolves -/

theorem resolve_of_load {m m' : C.Mem} {c al p b off v} (h : m.Load c al p b off m' v) :
    m.Resolve (m.norm p) c.size al b off := by
  cases h with
  | mk hr _ _ => exact hr

theorem resolve_of_loadV {m m' : C.Mem} {c al p b off v} (h : m.LoadV c al p b off m' v) :
    m.Resolve (m.norm p) c.size al b off := by
  rcases loadV_frame h with h | ⟨_, _, _, _, hl, -, rfl, -⟩ | ⟨_, _, _, _, _, hl, -, -, -⟩
  · exact resolve_of_load h
  · exact resolve_of_load hl
  · exact resolve_of_load hl

theorem resolve_of_store {m m' : C.Mem} {c al p v b off} (h : m.Store c al p v b off m') :
    m.Resolve (m.norm p) c.size al b off := by
  cases h with
  | mk hr _ _ _ => exact hr

end VerifiedCC.Proof.Lower
