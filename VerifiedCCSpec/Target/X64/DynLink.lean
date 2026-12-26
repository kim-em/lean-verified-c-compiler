/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Link

/-!
# A program and its shared libraries as one link

The process that the dynamic loader starts is modelled as one link
(`Link.link`) of every image's components, placed at the addresses where
the loader maps them, in lookup order (docs/design/MUSL-SHARED.md, section
5.4, T-S1; ledger 195, SQ2 (b) and SQ3 (a)). Between images, a definition
of a name that an earlier image also defines *loses*: the loader's
eligible startup lookup after final relocation binds every reference to
the name that goes through the global lookup to the earlier one. Being
eligible for that lookup (in `.dynsym`, exported) is not the same as
having every reference bound through it: an exported protected
definition can be found by other images' lookups and its own image's
references bind to it locally, and a
default-visibility export's references can bind locally too, under
`-Bsymbolic-functions`. The joint theorem's admission
of the units (`C.Linked.ImagesOK`) asks of such a name, when the units
of two images define it, that each image whose units define it exports
it, with every entry of default visibility and none common
(`ImagesOK.shared`). That is about the checked definitions only. A
foreign definition is admitted only where no unit of another image
defines the name (`ImagesOK.foreignOne`); two foreign definitions of
one name in the two images pass the admission and each image's own
check (`imageOwnOK`), and the link demotes the later one like any
other. Their visibility and binding are the real images', which the
linked-image check owes. The admission does not check that a losing
image binds none of its references to the name inside itself. That is
a fact about the compiler's position-independent code and the real
images, which the proof and the linked-image check owe. Given it, the
link only has to demote each
losing definition to weak (`demoteLosers`). Resolution then keeps the
earliest image's definition, as `C.Linked.demoteLosers` does on the
source side.

Each image's definitions that it does not export are its own: the joint
link spells them, and that image's references to them, image-qualified
(`qualName`), in every component of that image (`renameComp`), so that
they bind only inside it, as the loader binds them. Exported names keep
their spelling and bind across images, and so does a name an image
refers to without defining it, whether or not its export list has it.

`preHandoffData` lists the listed objects of musl's dynamic list that the
loader's pre-handoff closure reads or writes through a slot
(`scripts/musl_shared_inventory.py`, `pre_handoff.data_symbols`, on the
pinned musl 1.2.5). The joint theorem refuses a program in which an image
other than `libc.so` defines one of them, so the loader's accesses to
one before the handoff and after it reach the same object, as do the
program's references that bind that name. A reference to another name
of the object, such as the alias `environ` of `__environ`, has its own
binding.
-/

namespace VerifiedCC.Target.Link

/-- **Each losing definition demoted to weak**: the definition of `d.name`
in component `j` (in image `img j`) loses when a component of an earlier
image defines the same name. -/
def demoteLosers (img : Nat → Nat) (cs : List Component) : List Component :=
  cs.zipIdx.map fun (c, j) =>
    { c with defs := c.defs.map fun d =>
        if cs.zipIdx.any (fun (c', k) => decide (img k < img j) && c'.defs.any (·.name == d.name)) then
          { d with weak := true }
        else d }

/-- **The components of loaded object `i`**: every piece of `cs` marked
as of object `i` (`Piece.image`). The layout checks then run in stages.
`Link.link` (`Linked.wfErrors`) checks, in address order, that no two
consecutive pieces overlap, over all objects, and section rank
(`SecKind.rank`) only between consecutive pieces of one object. The
loader assumption (`LinkLoaded.images`, `Linked.imageErrors`), not the
link, asks each object's pieces to form one run, after which rank holds
throughout each object's run. Each object gets its own code range
(`Linked.toImage`). Together these differ from Theorem 2's placement
(`Main.Placed`), which asks one section order over all pieces. -/
def inImage (i : Nat) (cs : List Component) : List Component :=
  cs.map fun c => { c with pieces := c.pieces.map fun p => { p with image := i } }

/-- **One image's own link binds each name once, with no common**: among
the components of one image, at most one strong definition of each name,
and no common request at all. The joint link's demotion makes a losing
image's definitions weak, so a duplicate inside that image would
otherwise reach no `multiplyDefined`. A common request (`-fcommon`'s
tentative definition, C17 6.9.2p2) is refused in the joint link, a
completeness limit: `Link.link` gives a common no storage of its own
(`LinkError.defNotLabel`), and binding across images has no rule for
commons. Nor does a name have both a weak definition in a foreign
component and a weak definition in one of our units: the image's static
link may choose the foreign one (`ld` takes the first weak definition it
reads), where the joint link, with our components first, and the source,
where no weak definition overrides, keep ours. The linked-image check
refuses the same tie (`ImageCheck.weakTies`); here it is a completeness
limit. -/
def imageOwnOK (cs : List Component) : Bool :=
  let ds := cs.flatMap (·.defs)
  let strong := (ds.filter fun d => !d.weak).map (·.name)
  let weakIn (f : Bool) := ((cs.filter (·.foreign == f)).flatMap (·.defs)).filter (·.weak) |>.map (·.name)
  strong.Nodup && ds.all (fun d => d.form == .regular) && (weakIn true).all fun s => !(weakIn false).contains s

/-- **The image-qualified spelling** of image `i`'s name `s`, which `i`
defines and does not export: `s$i`. The joint link uses it on both
sides (the source's units, `Main.dynUnits`, and the components,
`Main.dynComps`), so that two images' private definitions of one name
are two names. The spelling must stay a symbol that resolution accepts
(`C.ResolveOK.symSpell`: letters, digits, `_`, `$`, and no `.` for an
entity with linkage), so it is spelt with `$`, not with `@` (which
`symSpellOK` refuses, and which is GNU `as`'s symbol-version syntax). C17
admits `$` in an identifier only as an implementation-defined character
(6.4.2.1p1), which GCC accepts, and any assembler name may hold it, so the spelling does not keep the qualified names apart from the
images' own: the joint theorem's premise `Main.DynNamesFresh` refuses
an image with a name containing `$`, a completeness limit. Every label
of the compiler's namespace (`Main.Reserved`) holds a `.`.
Qualification adds no `.` and keeps any `.` already in the spelling, so
a qualified name stays outside that namespace only for spellings with
no `.`: the symbols of entities with linkage, which `C.symLinkOK`
accepts. A foreign component's name is not subject to that check. -/
def qualName (i : Nat) (s : Label) : Label := s ++ "$" ++ toString i

/-- A directive with its labels renamed by `f`: a label it defines, and
every name an instruction or a data word refers to
(`X86Asm.X86.MapLabels`; `Piece.mentions` reads the same places). The
size stays: renaming changes no encoding the model lays out. -/
def renameDir (f : Label → Label) (d : SDir) : SDir :=
  { d with directive := match d.directive with
    | .instr i => .instr (X86Asm.X86.MapLabels.instr f i)
    | .label l => .label (f l)
    | .word n e => .word n (X86Asm.X86.MapLabels.const f e)
    | .byteArray a => .byteArray a }

/-- **A component with its names renamed by `f`**: its pieces' labels
and mentions (`renameDir`), its definitions, the labels of its
writable objects and of its volatile-access table, its external names
(`extSyms`), and the names of its GOT slots (`Component.gotSlots`), at
their addresses. A slot whose name as written holds a `$` is not
renamed: that is a spelling a qualified name could have (`qualName`),
and `Main.DynNamesFresh` does not see slot names, so such a slot could
otherwise stand for another image's private name. It is listed twice
instead, so that the link's clash rule (`Link.Component.gotSlotBad`:
more than one candidate for its name) drops it, while its range still
counts against every other candidate's: a slot it meets is dropped too.
That removes metadata only (`Link.gotKept`): the link neither fails nor
learns anything of the slot's bytes. -/
def renameComp (f : Label → Label) (c : Component) : Component :=
  { c with pieces := c.pieces.map fun p => { p with dirs := p.dirs.map (renameDir f) },
           defs := c.defs.map fun d => { d with name := f d.name },
           writable := c.writable.map fun e => (f e.1, e.2),
           vols := c.vols.map fun e => (f e.1, e.2),
           extSyms := c.extSyms.map f,
           gotSlots := c.gotSlots.flatMap fun s => if s.1.toList.contains '$' then [s, s] else [(f s.1, s.2)] }

/-- The listed objects that musl 1.2.5's loader reads or writes through a
slot before it hands control to the program. -/
def preHandoffData : List Label := ["__environ"]

/-- **The loader's hidden data objects**: the objects of the program's
units that musl 1.2.5's loader may write before it hands control to the
program and that `libc.so` does not export (`scripts/musl_shared_inventory.py`,
`loader_data_objects_hidden`, on the pinned build: candidates its
pre-handoff code names directly, conservatively, of which it writes
some only on some paths, `__malloc_replaced` when lookup binds a
replacement `malloc`, and only reads `__libc_version`). The joint
source lists those that `libc.so`'s units define and it does not export
(`Main.dynLoaderObjs`, `C.Linked.loaderObjs`). The environment may write
a listed object by a loader write (`C.EnvOp.loaderWrite`), which the
source admits only before the handoff, within the object, where it is
writable; the target's operation (`Open.Ops.loaderWrite`) checks only
that the label is listed and the byte mapped. A listed object is
private unless the startup or a boundary crossing shares it
(`C.ExportReach`); once shared, an ordinary environment write
(`C.EnvOp.write`) may modify a byte of it while the environment has
control, where it is writable, as of any live, shared object with an
address. Sharing does not make a byte writable: the listed `const`
`__libc_version` is not modified by an ordinary write. `__environ`,
which the loader also writes, is exported (with its alias `environ`)
and reachable through `dlsym`, so it is not listed: it is an ordinary
shared object, written under the same conditions. -/
def loaderDataObjs : List Label :=
  ["__aligned_alloc_replaced", "__default_stacksize", "__hwcap", "__libc",
    "__libc_version", "__malloc_replaced", "__sysinfo"]

end VerifiedCC.Target.Link
