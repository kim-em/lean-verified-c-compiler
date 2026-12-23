/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Ptr
import VerifiedCCSpec.C.Layout
import VerifiedCCSpec.C.Volatile

/-!
# The constructors of a pointer's subobject metadata

The functions that build a pointer's `PtrSub` (`C/Ptr.lean`) at its
root, at member selection, array decay, a bit-field designator, a
complex part, a pointer conversion and a typed reload, and the queries
on a designation they use (docs/design/SUBOBJECT-PTR.md, sections 2.1,
2.2 and 3). They are shared by the C semantics and the IR, which apply
them to the same arguments, so they read no `Block` and no linked
program: everything else is an explicit argument, in the context record
`PCtx` (section 3, *The context of a rule*). Every constructor is total
(section 3.2, *Metadata construction is total*): each docstring gives
its fallback, `PtrSub.whole` where a case condition of the final rules
fails, a fresh designation where a resolution or translation fails,
`none` from `PtrSub.bfDes` for a non-composite, and a decay whose
extent cannot be computed keeps its input without evidence.

No rule calls these functions yet (slice S2a's first part), and every
pointer with a sub that enters the semantics from outside is whole (`EnvBytes`,
`InitMem.fragsWhole` for the startup slots a contract sees past those,
`Mem.IntToPtr`, `Mem.IntToFunPtr`): so every `.blk` and `.amb` pointer
the semantics makes has `PtrSub.whole` (an `.addr` carries none). The existing structural checks of stored fragments
(`Mem.wholePtr`, `Mem.WordReach`, `heldBytes`) compare whole
pointers, subs included, and so only whole subs.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- The context of a constructor (SUBOBJECT-PTR section 3, *The context
of a rule*), which the C rule and the IR instruction fill in alike:
* `unit`: the acting unit `u`, the unit of the expression that performs
  the operation, in whose tables its types are;
* `comps`, `enums`: every unit's composite and enum tables, `target`
  the layouts they are laid out for;
* `compat u t u' t'`: the unqualified type `t` of unit `u` is compatible
  with `t'` of unit `u'` (C17 6.2.7p1), the rooted compatibility of the
  link (`Linked.CompatBy`);
* `stepMap u c u' c' i`: member `i` of composite `c` of unit `u`
  translated into the corresponding member of `c'` of unit `u'`
  (`Linked.stepMap`, section 3.2, *Unit correspondence*);
* `blockSize`: the size of the pointer's block;
* `flexArrays`: the program's one trailing-array level
  (`Profile.flexArrays`, `Linked.WF.flexLevel`; section 3.8);
* `dims`: the evaluated dimension vector of the operation's variably
  modified type (the accessed, decayed or destination type): its
  run-time lengths, outermost first, `none` where the acting unit has
  not evaluated one (6.7.6.2p4, p6). -/
structure PCtx where
  target : Target
  unit : Nat
  comps : Nat → Array Composite
  enums : Nat → Array EnumInfo
  compat : Nat → CType → Nat → CType → Bool
  stepMap : Nat → CompositeId → Nat → CompositeId → Nat → Option Nat
  blockSize : Nat
  flexArrays : Fin 4
  dims : List (Option Nat)

/-! ### Types -/

/-- A character type (C17 6.2.5p15). -/
def charTy : CType → Bool
  | .int .char | .int .schar | .int .uchar => true
  | _ => false

/-- A type with its qualifiers aside: its own and those an array type
passes to its elements (C17 6.7.3p9). -/
def unqTy : QualType → CType
  | .mk (.array e len) _ _ => .array (.mk (unqTy e) {} none) len
  | .mk t _ _ => t

/-- The array lengths of a type, outermost first, through its array
element, pointer pointee, atomic base and function return types (as
`snapLens` and `SameShape` traverse them): a constant length as itself, a
run-time one as the next entry of the evaluated dimension vector `ds`
(`none` when it has none), and `[]` and `[*]` as `none` (SUBOBJECT-PTR
section 3, *The context of a rule*). The second component is what is
left of `ds`. -/
def lensGo : CType → List (Option Nat) → List (Option Nat) × List (Option Nat)
  | .array (.mk e _ _) len, ds =>
    let (l, ds) := match len with
      | .fixed n => (some n, ds)
      | .variable _ => (ds.head?.join, ds.tail)
      | _ => (none, ds)
    let (ls, ds) := lensGo e ds
    (l :: ls, ds)
  | .pointer (.mk e _ _), ds => lensGo e ds
  | .atomic e _ _, ds => lensGo e ds
  | .function (.mk (.mk e _ _) _ _ _), ds => lensGo e ds
  | _, ds => ([], ds)

/-- The array lengths of `t` under the dimension vector `ds` (`lensGo`). -/
def lensOf (ds : List (Option Nat)) (t : QualType) : List (Option Nat) := (lensGo t.ty ds).1

/-- Lengths compared as conversion case 2 and resolution compare them
(SUBOBJECT-PTR sections 3.2, 3.5): equal position by position, an
unknown length matching any. -/
def lensSym (as bs : List (Option Nat)) : Bool :=
  as.length == bs.length && (as.zip bs).all fun
    | (some a, some b) => a == b
    | _ => true

/-- Lengths compared as identity evidence is matched (SUBOBJECT-PTR
section 3.5, *T matches e.ty*): a length the first leaves open matches
any, and one it states must be stated, or evaluated, equal in the
second. -/
def lensEv (ts es : List (Option Nat)) : Bool :=
  ts.length == es.length && (ts.zip es).all fun
    | (none, _) => true
    | (some a, some b) => a == b
    | (some _, none) => false

/-- The snapshot of a variably modified type (SUBOBJECT-PTR section
3.1): every run-time length the dimension vector `ds` evaluates
replaced by that constant, in `lensGo`'s order; a length it does not
evaluate is kept as it is. -/
def snapGo : CType → List (Option Nat) → CType × List (Option Nat)
  | .array (.mk e q w) len, ds =>
    let (len', ds) := match len with
      | .variable b => ((ds.head?.join.map ArrayLen.fixed).getD (.variable b), ds.tail)
      | l => (l, ds)
    let (e', ds) := snapGo e ds
    (.array (.mk e' q w) len', ds)
  | .pointer (.mk e q w), ds =>
    let (e', ds) := snapGo e ds
    (.pointer (.mk e' q w), ds)
  | .atomic e sz al, ds =>
    let (e', ds) := snapGo e ds
    (.atomic e' sz al, ds)
  | .function (.mk (.mk e q w) ps v pr), ds =>
    let (e', ds) := snapGo e ds
    (.function (.mk (.mk e' q w) ps v pr), ds)
  | t, ds => (t, ds)

/-- `t`'s snapshot under the context's dimension vector. -/
def PCtx.snap (ctx : PCtx) : QualType → QualType
  | .mk t q w => .mk (snapGo t ctx.dims).1 q w

/-- The type `t` of unit `u`, with dimension vector `dt`, matches `t'`
of unit `u'`, with `dt'`: compatible, qualifiers aside, with the lengths
compared position by position (`lensSym`; SUBOBJECT-PTR section 3). -/
def PCtx.tyMatch (ctx : PCtx) (u : Nat) (t : QualType) (dt : List (Option Nat))
    (u' : Nat) (t' : QualType) (dt' : List (Option Nat)) : Bool :=
  ctx.compat u (unqTy t) u' (unqTy t') && lensSym (lensOf dt t) (lensOf dt' t')

/-- The size of the type `t` in unit `u`'s tables. -/
def PCtx.size (ctx : PCtx) (u : Nat) (t : QualType) : Option Nat :=
  typedSize ctx.target (ctx.comps u) (ctx.enums u) t.ty

/-! ### The objects of a designation's root view -/

/-- An object of a designation's root view: its path from the root, its
byte offset in the block and its type. A complex part (`Des.part`) has
the complex object's path and its own offset and real type. -/
structure DObj where
  path : List SubobjectStep
  off : Nat
  ty : QualType
  deriving DecidableEq, Repr

/-- The root view of `d` as an object type, in `d.unit`'s tables
(SUBOBJECT-PTR section 2.2, *Relation to `Sub` and `Leaf`*). -/
def PCtx.obj (ctx : PCtx) (d : Des) : ObjType :=
  ⟨ctx.target, d.unit, ctx.comps d.unit, ctx.enums d.unit, d.ty⟩

/-- The policy of the one declared view at the program's level, for
`d`'s root view (SUBOBJECT-PTR section 3.8). -/
def PCtx.fx (ctx : PCtx) (d : Des) : FlexPolicy := .ofLevel ctx.flexArrays (ctx.obj d)

/-- The flexible endpoint, in the block, of the array at path `p` of
`d`'s root view: the end of the innermost union on `p` that contains it,
otherwise `d.lim`, clipped to `d.lim`: the model's endpoint (ruling
R2.4, SUBOBJECT-PTR sections 3 and 3.8), not one C17 6.7.2.1p18
prescribes. -/
def Des.flexEnd (ctx : PCtx) (d : Des) (p : List SubobjectStep) : Nat :=
  d.«at» + flexEndAt (ctx.obj d) (d.lim - d.«at») p

/-- The index of the initial member of `d` (C17 6.7.2.1p15): its first
member that is no zero-width bit-field (p12; as `fmCands`). -/
def initIdx (d : Composite) : Option Nat :=
  d.members.toList.findIdx? fun mb => mb.bitField.all (0 < ·.width)

/-- The subobject at path `p` from the subobject `st` (offset, type) of
`O`, by `stepAt?`: no element index is checked. -/
def walkAt (O : ObjType) (st : Nat × QualType) : List SubobjectStep → Option (Nat × QualType)
  | [] => some st
  | s :: rest => (stepAt? O st s).bind fun st' => walkAt O st' rest

/-- The end, in the block, of the structure or union of which the member
at path `p` of `d`'s root view is a member, for a path of two or more
steps; `d.lim` otherwise (`Sub.famElem`, `Sub.famElemIn`). -/
def Des.memberEnd (ctx : PCtx) (d : Des) (p : List SubobjectStep) : Nat :=
  if p.length ≤ 1 then d.lim
  else match p.getLast?, walkAt (ctx.obj d) (d.«at», d.ty) p.dropLast with
    | some (.member c _), some (o, _) => match (ctx.comps d.unit)[c]? with
      | some dc => min d.lim (o + dc.size)
      | none => d.lim
    | _, _ => d.lim

/-- The element size and the number of elements of an array object `A`
of `d`'s root view: for a flexible-like array, the whole elements below
its flexible endpoint, whatever its declared length (SUBOBJECT-PTR
section 3.8); otherwise its constant length, as far as whole elements
fit below `d.lim` (a fresh view's span ends there); for another length
the whole elements below `d.lim`, and for a member of a structure below
the root, below that structure's end (`Des.memberEnd`, as `Sub.famElemIn`
has it). Elements of size 0 are the declared ones (`Sub.elem`), none for
another length. -/
def Des.elemsOf (ctx : PCtx) (d : Des) (A : DObj) : Option (Nat × Nat) :=
  match A.ty with
  | .mk (.array e len) _ _ =>
    (if d.lim < A.off then none else (ctx.obj d).size e.ty) |>.map fun sz =>
      let fit (hi : Nat) := (hi - A.off) / sz
      (sz, if sz = 0 then (match len with | .fixed k => k | _ => 0)
           else if (ctx.fx d).flex A.path then fit (d.flexEnd ctx A.path)
           else match len with
             | .fixed k => min k (fit d.lim)
             | _ => fit (d.memberEnd ctx A.path))
  | _ => none

/-- The end of the object `A` of `d`'s root view, if within `d.lim`: an
array's after its elements (a fresh view's clipped to its span),
another's after its size. Lookup, ancestry and reload use it. -/
def Des.endOf (ctx : PCtx) (d : Des) (A : DObj) : Option Nat :=
  (match A.ty with
   | .mk (.array _ _) _ _ => (d.elemsOf ctx A).map fun (sz, n) => A.off + n * sz
   | _ => (ctx.size d.unit A.ty).map (A.off + ·)).filter (· ≤ d.lim)

/-- The object at path `p` of `d`'s root view (the function form of
`Sub` under `d`'s policy; the span is checked by `Des.endOf`, `Des.objAtOff?`):
every element step within its array's elements (`Des.elemsOf`). -/
def Des.objAt? (ctx : PCtx) (d : Des) (p : List SubobjectStep) : Option DObj :=
  go ⟨[], d.«at», d.ty⟩ p
where
  /-- Walk the rest of the path from the object `A`. -/
  go (A : DObj) : List SubobjectStep → Option DObj
    | [] => some A
    | s :: rest => do
      let (o, t) ← stepAt? (ctx.obj d) (A.off, A.ty) s
      if let .element i := s then
        let (_, n) ← d.elemsOf ctx A
        if n ≤ i then none
      go ⟨A.path ++ [s], o, t⟩ rest

/-- `B`, the object `d` designates at offset `off` (SUBOBJECT-PTR section
2.2, *The designated object at an offset*): in elements mode, the
element of the array at `d.path` there; for a part pointer, the part of
the complex object at `d.path` there; otherwise the object at `d.path`,
if it starts at `off`; either only if it ends within `d.lim`
(`Des.endOf`). One past the end designates no object. -/
def Des.objAtOff? (ctx : PCtx) (d : Des) (off : Nat) : Option DObj := do
  let A ← d.objAt? ctx d.path
  if d.elems then
    let (sz, n) ← d.elemsOf ctx A
    let .mk (.array e _) _ _ := A.ty | none
    if 0 < sz ∧ A.off ≤ off ∧ (off - A.off) % sz = 0 ∧ (off - A.off) / sz < n then
      some ⟨A.path ++ [.element ((off - A.off) / sz)], off, e⟩
    else none
  else if (d.endOf ctx A).isNone then none
  else if d.part then
    let .mk (.complex k) q _ := A.ty | none
    if off = A.off ∨ off = A.off + (ctx.target.floatLayout k).size then
      some ⟨A.path, off, .mk (.float k) q none⟩
    else none
  else if off = A.off then some A else none

/-- The ancestors of an object at path `rev.reverse`, at offset `C.off`,
that lie at its address, innermost first (SUBOBJECT-PTR section 3,
*Resolution*, candidates 2): each one a structure of which the previous
is the initial member, a union of which it is a member (C17 6.7.2.1p15,
p16), or an array of which it is element 0. The flag is whether every
step up to it so far is of the first two kinds (`m` on entry). -/
def Des.up (ctx : PCtx) (d : Des) : List SubobjectStep → DObj → Bool → List (DObj × Bool)
  | [], _, _ => []
  | s :: rs, C, m =>
    match d.objAt? ctx rs.reverse with
    | none => []
    | some P =>
      let k : Option Bool :=
        if P.off ≠ C.off ∨ (d.endOf ctx P).isNone then none
        else match s with
          | .member c i => match (ctx.comps d.unit)[c]? with
            | some dc => if dc.isUnion || initIdx dc = some i then some m else none
            | none => none
          | .element i => if i = 0 then some false else none
      match k with
      | some m' => (P, m') :: Des.up ctx d rs P m'
      | none => []

/-- The ancestors of `B`, an object `d` designates, at its address
(`Des.up`). A part of a complex object has none: it is no member and no
element (C17 6.2.5p13 gives the complex object a representation, not a
path to its parts). -/
def Des.ancestorsOf (ctx : PCtx) (d : Des) (B : DObj) : List (DObj × Bool) :=
  if d.part && !d.elems then [] else d.up ctx B.path.reverse B true

/-- Whether member `mb`, index `i`, of `dc` is a candidate at the
address of `dc`'s object: the initial member of a structure, every
member of a union (C17 6.7.2.1p15, p16), no bit-field. -/
def atAddr (dc : Composite) (i : Nat) (mb : Member) : Bool :=
  (dc.isUnion || initIdx dc = some i) && mb.bitField.isNone && mb.offset = 0

/-- Whether `m` holds of `t` or of the type of an object at its address
below it (as `Des.downIn` reaches them, element counts aside, but
none below an array of elements of size 0, `sz`, or of length 0 unless `fx`, where it may be flexible-like), with
`tab c` whether it does below an object of composite `c`. -/
def holdsAt (m : QualType → Bool) (sz : QualType → Option Nat) (tab : Nat → Bool) (fx : Bool) :
    QualType → Bool
  | .mk (.array e l) q w =>
    m (.mk (.array e l) q w) || ((fx || l != .fixed 0) && sz e != some 0 && holdsAt m sz tab false e)
  | .mk (.composite c) q w => m (.mk (.composite c) q w) || tab c
  | t => m t

/-- `holdsAt` in unit `u`'s table, each entry computed once
(`compMemo`; an entry it cannot compute counts as holding). -/
def PCtx.mayHold (ctx : PCtx) (u : Nat) (m : QualType → Bool) (t : QualType) : Bool :=
  let cs := ctx.comps u
  let cands (dc : Composite) : List QualType :=
    (List.range dc.members.size).filterMap fun i =>
      dc.members[i]?.bind fun mb => if atAddr dc i mb then some mb.type else none
  let rec base : QualType → Option Nat
    | .mk (.array e _) _ _ => base e
    | .mk (.composite c) _ _ => some c
    | _ => none
  holdsAt m (ctx.size u) (fun c => (compMemo cs (fun dc => (cands dc).filterMap base)
    (fun dc tab => (cands dc).any (holdsAt m (ctx.size u) tab
      (!dc.isUnion && flexLenAt ctx.flexArrays (.fixed 0)))) (fun _ => true) true (cs.size + 1) c
    .nil).1) true t

/-- The descendants of the object `A` of type `t` at its address
(SUBOBJECT-PTR section 3, *Resolution*, candidates 3) of which `m`
holds, added to `acc` until it has two (enough to tell one from
several): the initial member of a structure, every member of a union,
and element 0 of an array of elements of positive size (in one of size
0 every element is at the address, so none is the one), recursively,
past none below which `m` cannot hold (`PCtx.mayHold`); `rec` continues
below a member. -/
def Des.downIn (ctx : PCtx) (d : Des) (m : QualType → Bool) (rec : DObj → List DObj → List DObj)
    (A : DObj) : CType → List DObj → List DObj
  | .array (.mk t q w) _, acc =>
    match d.elemsOf ctx A with
    | some (sz, n) =>
      if 0 < sz ∧ 0 < n ∧ ctx.mayHold d.unit m (.mk t q w) then
        let E : DObj := ⟨A.path ++ [.element 0], A.off, .mk t q w⟩
        let acc := if m E.ty then E :: acc else acc
        if 2 ≤ acc.length then acc else Des.downIn ctx d m rec E t acc
      else acc
    | none => acc
  | .composite c, acc =>
    match (ctx.comps d.unit)[c]? with
    | some dc =>
      (List.range dc.members.size).foldl (init := acc) fun acc i =>
        match dc.members[i]? with
        | some mb =>
          if 2 > acc.length && atAddr dc i mb && ctx.mayHold d.unit m mb.type then
            let M : DObj := ⟨A.path ++ [.member c i], A.off, mb.type⟩
            let acc := if m M.ty then M :: acc else acc
            if 2 ≤ acc.length then acc else rec M acc
          else acc
        | none => acc
    | none => acc
  | _, acc => acc

/-- `Des.downIn` through at most `k` member steps; the root view's table
has no composite inside itself, so `k` one more than its number of
entries reaches every descendant. -/
def Des.down (ctx : PCtx) (d : Des) (m : QualType → Bool) : Nat → DObj → List DObj → List DObj
  | 0, _, acc => acc
  | k + 1, A, acc => if 2 ≤ acc.length then acc else d.downIn ctx m (Des.down ctx d m k) A A.ty.ty acc

/-- Resolution by a match `m` of a type (SUBOBJECT-PTR section 3,
*Resolution*): `B`, the object `d` designates at `off`, if it matches;
otherwise the unique matching candidate among its ancestors and
descendants at its address. Several matches, or no `B`, give none.
Siblings are never candidates. -/
def Des.resolveBy (ctx : PCtx) (d : Des) (off : Nat) (m : QualType → Bool) : Option DObj := do
  let B ← d.objAtOff? ctx off
  if m B.ty then some B
  else
    let cs := ((d.ancestorsOf ctx B).map (·.1)).filter (m ·.ty)
    match d.down ctx m ((ctx.comps d.unit).size + 1) B cs with
    | [R] => some R
    | _ => none

/-- `Des.resolve d off T` (SUBOBJECT-PTR section 3, *Resolution*): the
object of type `T` of the acting unit, with the context's dimension
vector, compatible with it qualifiers aside, at `off` along the
same-address chain of `d`. -/
def Des.resolve (ctx : PCtx) (d : Des) (off : Nat) (T : QualType) : Option DObj :=
  d.resolveBy ctx off fun t => ctx.tyMatch ctx.unit T ctx.dims d.unit t []

/-- Whether `d` is sticky (SUBOBJECT-PTR section 2.2, *An empty
flexible-like array*): an elements-mode designation of a flexible-like
array of positive-size elements none of which fits. -/
def Des.sticky (ctx : PCtx) (d : Des) : Bool :=
  d.elems &&
    match d.objAt? ctx d.path with
    | some A =>
      match A.ty, d.elemsOf ctx A with
      | .mk (.array _ _) _ _, some (sz, n) =>
        (ctx.fx d).flex A.path && 0 < sz && n == 0
      | _, _ => false
    | none => false

/-! ### Bounds -/

/-- The range of the array object `A`: its elements (`Des.elemsOf`). -/
def Des.arrBound (ctx : PCtx) (d : Des) (A : DObj) : Option Bound :=
  (d.elemsOf ctx A).map fun (sz, n) => ⟨A.off, A.off + n * sz⟩

/-- `Des.extentOf d R` (SUBOBJECT-PTR section 3.2, case (a), item 4): the
array `R`'s own extent, its elements (for an incomplete or flexible-like
array, those below `Des.flexEnd`, off the policy `Des.memberEnd`); for a fresh `d`, `d.top`. -/
def Des.extentOf (ctx : PCtx) (d : Des) (R : DObj) : Option Bound :=
  if d.fresh then d.top else d.arrBound ctx R

/-- `Des.boundOf d R` (SUBOBJECT-PTR section 3, *The bound of a resolved
object*), the arithmetic range of a pointer to `R` (C17 6.5.6p7, p8):
`d.top` for a fresh `d` and for the root view itself; otherwise the
range of the innermost array of which `R` is an element, or of `R`
itself as an array of one (a flexible-like array to its flexible
endpoint, section 3.8), clipped to the range of every flexible-like
array above it. -/
def Des.boundOf (ctx : PCtx) (d : Des) (R : DObj) : Option Bound :=
  if d.fresh || R.path.isEmpty then d.top
  else
    let own : Option Bound :=
      match R.path.getLast? with
      | some (.element _) => (d.objAt? ctx R.path.dropLast).bind (d.arrBound ctx)
      | _ => match (ctx.fx d).flex R.path, ctx.size d.unit R.ty with
        | false, some z => some ⟨R.off, R.off + z⟩
        | _, _ => d.arrBound ctx R
    own.map fun r =>
      (List.range R.path.length).foldl (init := r) fun r k =>
        let p := R.path.take k
        if (ctx.fx d).flex p then
          match (d.objAt? ctx p).bind (d.arrBound ctx) with
          | some a => ⟨max r.lo a.lo, min r.hi a.hi⟩
          | none => r
        else r

/-- `Des.boundOf` of the object at path `p`; `d.top` for a fresh `d`. -/
def Des.boundAt (ctx : PCtx) (d : Des) (p : List SubobjectStep) : Option Bound :=
  if d.fresh then d.top else (d.objAt? ctx p).bind (d.boundOf ctx)

/-! ### Identity evidence -/

/-- `Ev.agrees` (SUBOBJECT-PTR section 3.5, *Identity evidence*): the
source pointee type `S` of the acting unit, with the evaluated
dimension vector `dS`, agrees with `d`: it is compatible, qualifiers
aside, with the type of the object at `d.path` (its element's in
elements mode, the part's for a part), with lengths compared as case 2
compares them, except that the outermost length of an incomplete array
there (a flexible member declared `[]`, or an incomplete root array) is
its witnessed element count (6.7.2.1p18). -/
def Ev.agrees (ctx : PCtx) (S : QualType) (dS : List (Option Nat)) (d : Des) : Bool :=
  match d.objAt? ctx d.path with
  | none => false
  | some A =>
    let tgt : Option QualType :=
      if d.elems then match A.ty with
        | .mk (.array e _) _ _ => some e
        | _ => none
      else if d.part then match A.ty with
        | .mk (.complex k) q _ => some (.mk (.float k) q none)
        | _ => none
      else some A.ty
    match tgt with
    | none => false
    | some t =>
      let lt := lensOf [] t
      let lt := match t, d.elems || d.part with
        | .mk (.array _ .incomplete) _ _, false => ((d.elemsOf ctx A).map (·.2)) :: lt.tail
        | _, _ => lt
      ctx.compat ctx.unit (unqTy S) d.unit (unqTy t) && lensSym (lensOf dS S) lt

/-- The destination pointee type `T`, with the context's dimension
vector, matches the evidence `e` (SUBOBJECT-PTR section 3.5, *T matches
e.ty*): compatible, qualifiers aside, with every length `T` states
equal to `e.ty`'s, stated or evaluated (`lensEv`). -/
def Ev.matches (ctx : PCtx) (T : QualType) (e : Ev) : Bool :=
  ctx.compat ctx.unit (unqTy T) ctx.unit (unqTy e.ty) && lensEv (lensOf ctx.dims T) (lensOf e.dims e.ty)

/-! ### Roots and narrowing -/

/-- A root (SUBOBJECT-PTR section 3.1): a variable, a compound literal
or a string literal of type `t` in the acting unit, with the block's
bound, designating the whole block as an object of `t`'s snapshot
(C17 6.7.6.2p2, p5). -/
def PtrSub.root (ctx : PCtx) (t : QualType) : PtrSub :=
  let r : Bound := ⟨0, ctx.blockSize⟩
  ⟨some r, some ⟨0, ctx.blockSize, ctx.unit, ctx.snap t, [], false, false, some r, false, false⟩, none⟩

/-- The designation of member `i` of the structure or union `c` of the
acting unit, the type `st` of a designator at `off` with metadata `s`
(SUBOBJECT-PTR section 3.2, *Member selection*): the resolved
structure's path with the member step translated into `d.unit`
(`PCtx.stepMap`), the root kept; otherwise (no designation, none that
resolves, or a step that does not translate) a fresh root over the
structure, to the end of the base's bound, whose `top` is that bound. -/
def PtrSub.memberDes (ctx : PCtx) (s : PtrSub) (off : Nat) (st : QualType) (c : CompositeId)
    (i : Nat) : Des :=
  let resolved := s.des.bind fun d => (d.resolve ctx off st).bind fun R =>
    match R.ty with
    | .mk (.composite c') _ _ => (ctx.stepMap ctx.unit c d.unit c' i).map fun i' =>
        { d with path := R.path ++ [.member c' i'], elems := false, chr := false, part := false }
    | _ => none
  resolved.getD
    ⟨off, (s.bound.getD ⟨0, ctx.blockSize⟩).hi, ctx.unit, ctx.snap st, [.member c i], false, false,
      s.bound, false, true⟩

/-- `PtrSub.member` (SUBOBJECT-PTR section 3.2, *Member selection*;
C17 6.5.2.3p3, p4): the metadata of member `i` of a designator of
structure or union type `st` at `off` with metadata `s`. A sticky
designation is kept, with no bound; any base of size 0 gives
`PtrSub.whole` (section 3.8's exception for zero-stride elements, applied
to a uniquely designated base too); so does a structure that does not fit within the base's
bound. Otherwise
the designation is `PtrSub.memberDes`, bounded by the member
(`Des.boundOf`) when the base is bounded (a fresh root's `top`, the
base's bound), and widened when it is not (ledger 188 G a). -/
def PtrSub.member (ctx : PCtx) (s : PtrSub) (off : Nat) (st : QualType) (i : Nat) : PtrSub :=
  match st with
  | .mk (.composite c) _ _ =>
    if s.des.any (·.sticky ctx) then ⟨none, s.des, none⟩
    else
      let r := s.bound.getD ⟨0, ctx.blockSize⟩
      match compSize (ctx.comps ctx.unit) c with
      | some 0 => .whole
      | some z =>
        if r.lo ≤ off ∧ off + z ≤ r.hi then
          let d' := s.memberDes ctx off st c i
          ⟨if s.bound.isSome then d'.boundAt ctx d'.path else none, some d', none⟩
        else .whole
      | none => .whole
  | _ => .whole

/-- `PtrSub.bfDes` (SUBOBJECT-PTR section 3.2, the bit-field designator):
the designation of bit-field member `i` of a designator of structure or
union type `st` at `off` with metadata `s`, computed as member selection
computes a member's (`PtrSub.memberDes`); a sticky designation is kept.
The designator keeps `s` itself: a bit-field has no address (C17
6.5.3.2p1), so no pointer designates it. -/
def PtrSub.bfDes (ctx : PCtx) (s : PtrSub) (off : Nat) (st : QualType) (i : Nat) : Option Des :=
  match st with
  | .mk (.composite c) _ _ =>
    if let some d := s.des.filter (·.sticky ctx) then some d else some (s.memberDes ctx off st c i)
  | _ => none

/-- `PtrSub.decay` (SUBOBJECT-PTR section 3.2, *Array decay*; C17
6.3.2.1p3): the metadata of the decay of a designator of array type `aty`
(with the context's dimension vector) at `off` with metadata `s`, by
the first case that applies:
* (a′) a sticky designation is kept, with no bound;
* an array of zero-size elements gives `PtrSub.whole` (section 3.8),
  also where only the resolved array's are known to be;
* (a) a designation through which an array of type `aty` resolves, or
  failing that whose designated object (not another on its chain) is
  one differing only in its outermost length: that array in
  elements mode, bounded by its extent (`Des.extentOf`) when the base is
  bounded, its designation not fresh and not sticky (an empty flexible
  member), by `d.top` when it is fresh, and widened when the base is;
* (b) a bounded base at `off` within its bound: a fresh view over the
  array's span, `[off, off + ext)` for a complete type (which must fit
  in the bound) and to the bound's end for an incomplete one (its
  qualifiers kept), keeping the base's bound; when the extent cannot be
  computed, `s` without evidence (not `PtrSub.whole`);
* (c) a whole or widened base: with a designation, a fresh unbounded
  view to the block's end, otherwise `PtrSub.whole`; when the extent
  cannot be computed, `s` without evidence.
A case condition that fails gives `PtrSub.whole`. -/
def PtrSub.decay (ctx : PCtx) (s : PtrSub) (off : Nat) (aty : QualType) : PtrSub :=
  match ctx.snap aty with
  | .mk (.array e len) qa wa =>
    if s.des.any (·.sticky ctx) then ⟨none, s.des, none⟩
    else if ctx.size ctx.unit e = some 0 then .whole
    else
      let outer (t : QualType) : Bool := match t with
        | .mk (.array e' _) _ _ =>
          ctx.compat ctx.unit (unqTy e) (s.des.map (·.unit) |>.getD ctx.unit) (unqTy e') &&
            lensSym (lensOf ctx.dims aty).tail (lensOf [] t).tail
        | _ => false
      let caseA := s.des.bind fun d => ((d.resolve ctx off aty).orElse fun _ =>
        (d.objAtOff? ctx off).filter (outer ·.ty)).map (d, ·)
      match caseA with
      | some (d, R) =>
        if (d.elemsOf ctx R).any (·.1 == 0) then .whole else
        let d' := { d with path := R.path, elems := true, chr := false, part := false }
        let b' := if s.bound.isNone || d'.sticky ctx then none
          else if d.fresh then d.top else d'.extentOf ctx R
        ⟨b', some d', none⟩
      | none =>
        let esz := ctx.size ctx.unit e
        -- The span's end for an incomplete view ending at `hi`, or a complete one's.
        let span (hi : Nat) : Option (Nat × QualType) := match len, esz with
          | .fixed n, some z => some (off + n * z, ctx.snap aty)
          | .incomplete, some z =>
            if z = 0 then none else some (hi, .mk (.array e (.fixed ((hi - off) / z))) qa wa)
          | _, _ => none
        let view (lim : Nat) (t : QualType) (top : Option Bound) : Des :=
          ⟨off, lim, ctx.unit, t, [], true, false, top, false, true⟩
        match s.bound with
        | some r =>
          if r.lo ≤ off ∧ off < r.hi then
            match span r.hi with
            | some (hi, t) => if hi ≤ r.hi then ⟨some r, some (view hi t (some r)), none⟩ else .whole
            | none => s.clearEv
          else .whole
        | none =>
          if s.des.isSome then
            match span ctx.blockSize with
            | some (_, t) => ⟨none, some (view ctx.blockSize t none), none⟩
            | none => s.clearEv
          else .whole
  | _ => .whole

/-- `PtrSub.complexPart` (SUBOBJECT-PTR section 3.2, *Complex parts*; GNU
`__real__` and `__imag__`, C17 6.2.5p13): the metadata of a part of a
designator of complex type `zt` at `off` with metadata `s`. A complex
object that does not fit within the base's bound (the block's, for an
unbounded base) gives `PtrSub.whole`. Otherwise the bound is kept; the
designation is the complex object it resolves to, in object mode, or
failing that a fresh root over the complex object, to the end of the
base's bound; it has `part := true`, and `chr` as the base's
designation has it (`false` without one). -/
def PtrSub.complexPart (ctx : PCtx) (s : PtrSub) (off : Nat) (zt : QualType) : PtrSub :=
  let r := s.bound.getD ⟨0, ctx.blockSize⟩
  match ctx.size ctx.unit zt with
  | some z =>
    if r.lo ≤ off ∧ off + z ≤ r.hi then
      let d' := (s.des.bind fun d => (d.resolve ctx off zt).map fun R =>
          { d with path := R.path, elems := false, part := true }).getD
        ⟨off, r.hi, ctx.unit, ctx.snap zt, [], false, s.des.any (·.chr), s.bound, true, true⟩
      ⟨s.bound, some d', none⟩
    else .whole
  | none => .whole

/-! ### Conversions and reloads -/

/-- Case 4's designation (SUBOBJECT-PTR section 3.5): when `T` resolves
at `off` to an ancestor `R` of `B`, the object `d` designates there,
the designation rebased to `R` (to the array of which `R` is an element,
in elements mode, when it is one), with `part := false`; with `R` and
whether every step from `B` up to `R` is from a member to a structure of
which it is the initial member or to a union of which it is a member
(C17 6.7.2.1p15, p16). -/
def Des.case4 (ctx : PCtx) (d : Des) (off : Nat) (T : QualType) : Option (Des × DObj × Bool) := do
  let B ← d.objAtOff? ctx off
  let R ← d.resolve ctx off T
  let (_, m) ← (d.ancestorsOf ctx B).find? (·.1 == R)
  let d' := match R.path.getLast? with
    | some (.element _) => { d with path := R.path.dropLast, elems := true, part := false }
    | _ => { d with path := R.path, elems := false, part := false }
  pure (d', R, m)

/-- `PtrSub.conv` (SUBOBJECT-PTR section 3.5; C17 6.3.2.3p1, p2, p7, p8):
the metadata of a conversion from `S *` to `T *` of a pointer at `off`
with metadata `s`, with `dS` the source's evaluated dimension vector and
the context's the destination's. The first rule that applies:
* between function pointer types, `s` without evidence (6.3.2.3p8);
* case 1, to a character type: widened, the designation kept with
  `chr := true`, `part := false`, no evidence (ruling R1);
* between an object and a function pointer type (GNU), otherwise:
  widened, `part := false`, no evidence;
* case 2, qualifiers only or a compatible pointee type other than `void`
  (lengths compared by the dimension vectors): `s` without evidence (a
  sticky designation: widened);
* case 3, to `void`: widened, `part := false`, with the evidence `s.ev`
  from a `void` pointer, recorded from a bounded pointer to a
  non-character type that agrees with its designation (`Ev.agrees`), and
  none otherwise;
* case 4, to another type: a sticky designation widened and kept; an
  exact round trip from a `void` pointer type whose evidence `T`
  matches (`Ev.matches`) restores its bound and designation, with
  `part := false`; a resolved ancestor (`Des.case4`) rebases the
  designation, bounded by `Des.boundOf` only from a bounded pointer along
  6.7.2.1p15, p16 steps (ledger 188 G a); otherwise widened with the
  designation kept, `part := false` (rulings Q1, Q2). -/
def PtrSub.conv (ctx : PCtx) (s : PtrSub) (off : Nat) (S T : QualType) (dS : List (Option Nat)) :
    PtrSub :=
  let fn (t : QualType) : Bool := t.ty matches .function _
  let vd (t : QualType) : Bool := t.ty matches .void
  let noPart := s.des.map ({ · with part := false })
  let sticky := s.des.any (·.sticky ctx)
  if fn S && fn T then s.clearEv
  else if charTy T.ty then ⟨none, s.des.map ({ · with chr := true, part := false }), none⟩
  else if fn S || fn T then ⟨none, noPart, none⟩
  else if !vd T && ctx.tyMatch ctx.unit S dS ctx.unit T ctx.dims then
    if sticky then ⟨none, s.des, none⟩ else s.clearEv
  else if vd T then
    let ev' : Option Ev :=
      if vd S then s.ev
      else match s.bound, s.des with
        | some r, some d => if !charTy S.ty && Ev.agrees ctx S dS d then some ⟨S, dS, r, s.des⟩ else none
        | _, _ => none
    ⟨none, noPart, ev'⟩
  else if sticky then ⟨none, s.des, none⟩
  else
    match s.ev with
    | some e =>
      if vd S && e.des.isSome && Ev.matches ctx T e then
        ⟨some e.bound, e.des.map ({ · with part := false }), none⟩
      else rebase
    | none => rebase
where
  /-- Case 4's rebase branches and its last one. -/
  rebase : PtrSub :=
    match s.des.bind fun d => d.case4 ctx off T with
    | some (d', R, true) => ⟨if s.bound.isSome then d'.boundOf ctx R else none, some d', none⟩
    | some (d', _, false) => ⟨none, some d', none⟩
    | none => ⟨none, s.des.map ({ · with part := false }), none⟩

/-- The same-type predicate of a reload (SUBOBJECT-PTR section 3.6, *The
reload type*): `B`, the object `d` designates at `off`, is compatible
with `T` qualifiers aside (lengths by case 2's comparison), or `off` is
the one-past position of the designation (in object mode, of `d`'s
object; in elements mode, of its array; for a part pointer, of the
complex object) with `T` compatible with that object's, element's or
part's type. In object mode the one-past position of an array is that
of its elements (`Des.arrBound`): of an incomplete or flexible-like one
below its flexible endpoint (section 3.8), off the policy `Des.memberEnd`, of a fresh view's within its
span; none past `d.lim` (`Des.endOf`). -/
def Des.sameType (ctx : PCtx) (d : Des) (off : Nat) (T : QualType) : Bool :=
  let m (t : QualType) := ctx.tyMatch ctx.unit T ctx.dims d.unit t []
  ((d.objAtOff? ctx off).any fun B => m B.ty) ||
    match d.objAt? ctx d.path with
    | none => false
    | some A =>
      if d.elems then match d.elemsOf ctx A, A.ty with
        | some (sz, n), .mk (.array e _) _ _ => off == A.off + n * sz && m e
        | _, _ => false
      else if d.part then match A.ty, d.endOf ctx A with
        | .mk (.complex k) q _, some e => off == e && m (.mk (.float k) q none)
        | _, _ => false
      else (d.endOf ctx A).any fun e => off == e && m A.ty

/-- `PtrSub.reload` (SUBOBJECT-PTR section 3.6, *The reload type*; C17
6.2.5p28, 6.2.6.1p4): the metadata of a pointer at `off` with metadata
`s` decoded from memory at the object or `void` pointer type `T *`.
With no designation, or one that already has the type
(`Des.sameType`), `s` is kept (without evidence, which no stored
fragment has); otherwise the pointer is widened, and its designation is
case 4's for `T` (`Des.case4`), with `part := false` and `chr := true`
for a character `T`. A reload never restores a bound. -/
def PtrSub.reload (ctx : PCtx) (s : PtrSub) (off : Nat) (T : QualType) : PtrSub :=
  match s.des with
  | none => s.clearEv
  | some d =>
    if d.sameType ctx off T then s.clearEv
    else
      let d' := match d.case4 ctx off T with
        | some (d', _, _) => d'
        | none => d
      ⟨none, some { d' with part := false, chr := charTy T.ty || d'.chr }, none⟩

end VerifiedCC.C
