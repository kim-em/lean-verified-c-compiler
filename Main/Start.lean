/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Compose

/-!
# The startup memory of a loaded linked image (`bridge_init`, in pieces)

`Chain.bridge_init` (`Main/Compose.lean`) asks, for a loaded linked image
of the emitted units, a startup memory `m₀` of the source (`C.InitMem`)
and, if its static initialisers are defined (`C.StartupOK`), the bridge's
startup relation between `m₀` and the image's flat memory
(`Bridge.InitRel`). `Bridge.init` (`Bridge/Start.lean`) gives the
relation from a well-formed layout (`layout_wf`), the stack mapped (the
loader's, `stack_of_loaded`), and two facts of `m₀`: its blocks are of
the units' shape (`Bridge.StartMem`) and the loaded bytes are its bytes
(`Bridge.DataImage`).

The proof is split in three pieces, each stated here as a `Prop`, and
the assembly (`bridgeInit_of_pieces`, `Chain.ofPieces`) is proved from
them:

1. `StartMemPiece`: some startup memory `m₀` of the source, of the shape
   `StartShape` (one block per symbol, none of the environment's own
   static storage; a revealed address is the layout's; an object of the
   environment holds the loaded bytes as integers).
2. `StartBlocksPiece`: such an `m₀` is a `Bridge.StartMem` of the
   linearised units under the layout.
3. `DataImagePiece`: if its initialisers are defined, the loaded flat
   memory is its data image (`Bridge.DataImage`; lane E's `Emit.data`
   for the units' objects, `StartShape` for the environment's).

`StartShape` is what pieces 2 and 3 may assume of the memory piece 1
builds, beyond `C.InitMem`.
-/

namespace VerifiedCC.Main

open CFrontend VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Compile VerifiedCC.IR VerifiedCC.Backend

/-- The premises of `bridge_init`: those of `RefinesStatement`
(`LinkedFrom`, `C.Linked.WF`, the loader assumption) for the pipeline's
units, lowerings and objects. -/
def StartPremises (units : List (Opts × Ast.Program)) (lcs : List Lc.Unit) (objs : List X64.Obj)
    (bases : List (List Nat)) (foreign : List Link.Component) (envRet : _root_.Label) (L : Link.Linked)
    (st : Link.Linked.Stack) (s₀ : MachineState) : Prop :=
  Pipeline units lcs objs ∧ bases.length = objs.length ∧
    (∀ (i : Nat) (o : X64.Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length) ∧
    BasesAligned objs bases ∧ (∀ c ∈ foreign, c.foreign = true) ∧
    Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L ∧
    (srcOf units).WF ∧ Open.LinkLoaded L st (ifaceOf units) s₀

/-- **The shape of the startup memory** `m₀` of the linked source `S`
for the layout `FL` and the loaded flat memory `f₀`, beyond `C.InitMem`:
* its blocks are the symbols' (no block of the environment's own static
  storage, `C.EnvStatic`);
* a revealed address is the symbol's address in the layout;
* each byte of an object of the environment (an object the units declare
  and no unit defines) is mapped at the symbol's address, and the block
  holds it as an integer (`C.EnvBytes` allows it). -/
structure StartShape (S : C.Linked) (FL : Bridge.FlatLayout) (f₀ : X64.Mx.FMem) (m₀ : C.Mem) : Prop where
  next : m₀.next = S.syms.length
  revealed : ∀ b s blk a, S.syms[b]? = some s → m₀.blocks b = some blk → blk.addr = some a → FL.symAddr s = some a
  envBytes : ∀ b s blk, S.syms[b]? = some s → m₀.blocks b = some blk → blk.owner = .env → blk.isObject = true →
    ∀ i, i < blk.size → ∃ a w, FL.symAddr s = some a ∧ f₀ (a + i) = some w ∧ blk.contents i = .int w

/-- **Piece 1**: a startup memory of the source of the shape
`StartShape`. -/
def StartMemPiece : Prop :=
  ∀ (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀,
    StartPremises units lcs objs bases foreign envRet L st s₀ →
    ∃ m₀, C.InitMem (srcOf units) m₀ ∧ StartShape (srcOf units) (X64.Emit.layout L objs st) (Proof.Emit.flatOf s₀) m₀

/-- **Piece 2**: such a memory is of the linearised units' shape
(`Bridge.StartMem`). -/
def StartBlocksPiece : Prop :=
  ∀ (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀ m₀,
    StartPremises units lcs objs bases foreign envRet L st s₀ → C.InitMem (srcOf units) m₀ →
    StartShape (srcOf units) (X64.Emit.layout L objs st) (Proof.Emit.flatOf s₀) m₀ →
    Bridge.StartMem (lcs.map linearise) (X64.Emit.layout L objs st) m₀

/-- **Piece 3**: if its static initialisers are defined, the loaded flat
memory holds its bytes (`Bridge.DataImage`). -/
def DataImagePiece : Prop :=
  ∀ (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀ m₀,
    StartPremises units lcs objs bases foreign envRet L st s₀ → C.InitMem (srcOf units) m₀ →
    StartShape (srcOf units) (X64.Emit.layout L objs st) (Proof.Emit.flatOf s₀) m₀ → C.StartupOK (srcOf units) m₀ →
    Bridge.DataImage (lcs.map linearise) (X64.Emit.layout L objs st) m₀ (Proof.Emit.flatOf s₀)

/-- The loader maps the stack (`X64.Loaded.stack`), which is the layout's. -/
theorem stack_of_loaded {L : Link.Linked} {objs : List X64.Obj} {st : Link.Linked.Stack} {F : Open.Iface}
    {s₀ : MachineState} (hld : Open.LinkLoaded L st F s₀) :
    ∀ x, (X64.Emit.layout L objs st).stackLo ≤ x → x < (X64.Emit.layout L objs st).top →
      (Proof.Emit.flatOf s₀ x).isSome :=
  fun x h1 h2 => hld.link.loaded.stack x h1 h2

/-- **`bridge_init` from the three pieces.** -/
theorem bridgeInit_of_pieces (h1 : StartMemPiece) (h2 : StartBlocksPiece) (h3 : DataImagePiece) :
    ∀ (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀,
      Pipeline units lcs objs → bases.length = objs.length →
      (∀ (i : Nat) (o : X64.Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length) →
      BasesAligned objs bases → (∀ c ∈ foreign, c.foreign = true) →
      Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L →
      (srcOf units).WF → Open.LinkLoaded L st (ifaceOf units) s₀ →
      ∃ m₀, C.InitMem (srcOf units) m₀ ∧
        (C.StartupOK (srcOf units) m₀ →
          InitRel (lcs.map linearise) (X64.Emit.layout L objs st) m₀ (Proof.Emit.flatOf s₀)) := by
  intro units lcs objs bases foreign envRet L st s₀ hp hb hbs hal hf hl hwf hld
  have hP : StartPremises units lcs objs bases foreign envRet L st s₀ := ⟨hp, hb, hbs, hal, hf, hl, hwf, hld⟩
  obtain ⟨m₀, hm₀, hsh⟩ := h1 units lcs objs bases foreign envRet L st s₀ hP
  refine ⟨m₀, hm₀, fun hok => ?_⟩
  have he := (emit_of_pipeline hp).1
  have hlen := (emit_of_pipeline hp).2
  have hI := iface_lower units lcs objs hp hwf
  have hWF := layout_wf hp hb hbs hl hld
    (Proof.Emit.layoutGaps_of he hlen hb hbs hf hl hld hI (Proof.Emit.globalAlign_of he hlen hb hbs hal hl hld hI))
  exact Bridge.init hWF (h2 units lcs objs bases foreign envRet L st s₀ m₀ hP hm₀ hsh)
    (h3 units lcs objs bases foreign envRet L st s₀ m₀ hP hm₀ hsh hok) (stack_of_loaded hld)

/-- **The chain from the three pieces.** -/
def Chain.ofPieces (h1 : StartMemPiece) (h2 : StartBlocksPiece) (h3 : DataImagePiece) : Chain where
  bridge_init := bridgeInit_of_pieces h1 h2 h3

/-- **Theorem 2 from the three pieces.** -/
theorem refines_of_pieces (h1 : StartMemPiece) (h2 : StartBlocksPiece) (h3 : DataImagePiece) :
    RefinesStatement :=
  (Chain.ofPieces h1 h2 h3).refines

end VerifiedCC.Main
