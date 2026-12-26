/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.EmitLayout
import VerifiedCC.Proof.Emit.SimEnv
import VerifiedCC.Proof.Emit.DataLink
import VerifiedCC.Proof.Emit.Total

/-!
# Where the link puts the emitted code (`placed_ctxOf`)

From the premises of `Emit.correct` (every unit emits, the objects link
into `L`, the image is loaded), a placement of the emitted code
(`placementOf`) and the facts about it the simulation proofs assume.

* **The units' objects** (`objs_get`): the `u`-th object is the emission
  of the `u`-th unit with its options.
* **A function's code in its object** (`section_of_func`): the `.text`
  section holds `sized (emitFunc …)` contiguously.
* **In the linked program** (`linked_func`): our pieces are in it
  unerased (`LinkOut.mem`: every definition of an emitted unit is
  nonweak, `oursStrong_compsOf`, so its regular ones are never
  preempted and their labels are kept, and its common requests name no
  label), so the linked `.text` piece holds the function's code; in the
  executable it sits after the pieces before it (`exe_split`).
* **The placement** (`placementOf`): a function's entry is the index of
  its label in the executable; body and continuation positions are the
  offsets of `instrOff` and `callPre`.

What is not derived from the link is gathered in `LinkGaps`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

variable {prof : VerifiedCC.Target.Link.Profile}

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

variable {al : Mx.Func → Assignment}

/-! ## The units' objects -/

theorem objs_get {f : Opts × Mx.Unit → Except CompileError Obj} :
    ∀ (os : List Opts) (ms : List Mx.Unit) (objs : List Obj), (os.zip ms).mapM f = .ok objs →
      os.length = ms.length → ∀ (u : Nat) (un : Mx.Unit), ms[u]? = some un →
      ∃ o, objs[u]? = some o ∧ f (optsOf os u, un) = .ok o
  | [], ms, objs, _, hl, u, un, hu => by
    cases ms with
    | nil => simp at hu
    | cons => simp at hl
  | o :: os, [], objs, _, hl, u, un, hu => by simp at hl
  | o :: os, m :: ms, objs, h, hl, u, un, hu => by
    simp only [List.zip_cons_cons, List.mapM_cons] at h
    cases hf : f (o, m) with
    | error e => rw [hf] at h; cases h
    | ok x =>
      rw [hf] at h
      cases hr : (os.zip ms).mapM f with
      | error e => simp [hr, bind, Except.bind] at h
      | ok xs =>
        simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        cases u with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
          subst hu
          exact ⟨x, rfl, by simpa [optsOf] using hf⟩
        | succ u =>
          obtain ⟨o', h1, h2⟩ := objs_get os ms xs hr (by simpa using hl) u un (by simpa using hu)
          exact ⟨o', by simpa using h1, by simpa [optsOf] using h2⟩

theorem objs_length {f : Opts × Mx.Unit → Except CompileError Obj} :
    ∀ (os : List Opts) (ms : List Mx.Unit) (objs : List Obj), (os.zip ms).mapM f = .ok objs →
      os.length = ms.length → objs.length = ms.length
  | [], ms, objs, h, hl => by
    cases ms with
    | nil => simp [pure, Except.pure] at h; subst h; rfl
    | cons => simp at hl
  | o :: os, [], objs, _, hl => by simp at hl
  | o :: os, m :: ms, objs, h, hl => by
    simp only [List.zip_cons_cons, List.mapM_cons] at h
    cases hf : f (o, m) with
    | error e => rw [hf] at h; cases h
    | ok x =>
      rw [hf] at h
      cases hr : (os.zip ms).mapM f with
      | error e => simp [hr, bind, Except.bind] at h
      | ok xs =>
        simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp [objs_length os ms xs hr (by simpa using hl)]

theorem emit_tag {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (h : emit o u alloc = .ok obj) : obj.tag = o.unitTag := by
  unfold emit at h
  simp only [] at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · cases h; rfl
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- Every definition of an emitted unit is nonweak (a common's
included: its form is `.common`, its binding global). -/
theorem emit_defs_strong {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (h : emit o u alloc = .ok obj) : ∀ d ∈ obj.defs, d.weak = false := by
  rw [(emit_ok_eq h).2.2.1]
  intro d hd
  simp only [emitUnit, List.mem_append, List.mem_map, List.mem_filter] at hd
  rcases hd with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl

/-- An emitted unit's definitions are regular when it has no common
global (`isComm`): it requests no common storage. -/
theorem emit_defs_regular {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (h : emit o u alloc = .ok obj) (hnc : ∀ g ∈ u.globals, isComm g = false) :
    ∀ d ∈ obj.defs, d.form = .regular := by
  rw [(emit_ok_eq h).2.2.1]
  intro d hd
  simp only [emitUnit, List.mem_append, List.mem_map, List.mem_filter] at hd
  rcases hd with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨g, ⟨hg, hc⟩, rfl⟩
  · rfl
  · rfl
  · rw [hnc g hg] at hc; cases hc

/-! ## A function's code in its object -/

theorem lower_ofCode : ∀ (pos : Nat) (c : Code), (EItem.lower pos (EItem.ofCode c)).2 = sized c
  | _, [] => rfl
  | pos, d :: c => by
    simp only [EItem.ofCode, List.map_cons, EItem.lower, sized] at *
    rw [show (EItem.lower (pos + dirSize d) (c.map EItem.dir)).2 = sized c from lower_ofCode _ c]
    rfl

/-- **The function's code in the `.text` section** of its object. -/
theorem section_of_func (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) {fi : Nat} {f : Mx.Func}
    (hf : u.funcs[fi]? = some f) :
    ∃ s ∈ (emitUnit o u alloc).sections, s.kind = .text ∧ s.start = startLabel o .text ∧
      ∃ pre post, s.dirs = ⟨.label (startLabel o .text), 0⟩ :: pre ++ sized (emitFunc o (funcNames u) fi f (alloc f)) ++ post := by
  let codes := u.funcs.zipIdx.map fun (x : Mx.Func × Nat) => (x.1, emitFunc o (funcNames u) x.2 x.1 (alloc x.1))
  have hmem : (f, emitFunc o (funcNames u) fi f (alloc f)) ∈ codes := by
    refine List.mem_map.mpr ⟨(f, fi), ?_, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]; simpa using hf
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hmem
  let text : List EItem := codes.flatMap fun (x : Mx.Func × Code) => EItem.ofCode x.2
  have htext : text = EItem.ofCode (A.flatMap fun (x : Mx.Func × Code) => x.2) ++
      EItem.ofCode (emitFunc o (funcNames u) fi f (alloc f)) ++ EItem.ofCode (B.flatMap fun (x : Mx.Func × Code) => x.2) := by
    simp only [text, hAB, List.flatMap_append, List.flatMap_cons, EItem.ofCode, List.map_append, List.map_flatMap,
      List.append_assoc]
  have hne : text ≠ [] := by
    rw [htext]; unfold emitFunc entryLabels; simp [EItem.ofCode]
  have hdirs : (EItem.lower 0 (.dir (.label (startLabel o .text)) :: text)).2 =
      ⟨.label (startLabel o .text), 0⟩ :: sized (A.flatMap fun (x : Mx.Func × Code) => x.2) ++
        sized (emitFunc o (funcNames u) fi f (alloc f)) ++ sized (B.flatMap fun (x : Mx.Func × Code) => x.2) := by
    rw [show (EItem.dir (.label (startLabel o .text)) :: text) =
      EItem.ofCode ([.label (startLabel o .text)] ++ (A.flatMap fun (x : Mx.Func × Code) => x.2) ++
        emitFunc o (funcNames u) fi f (alloc f) ++ (B.flatMap fun (x : Mx.Func × Code) => x.2)) by
      rw [htext]; simp [EItem.ofCode]]
    rw [lower_ofCode]
    simp [sized, dirSize]
  refine ⟨{ kind := .text, start := startLabel o .text, dirs := (EItem.lower 0 (.dir (.label (startLabel o .text)) :: text)).2, align := secAlign u .text },
    ?_, rfl, rfl, _, _, hdirs⟩
  simp only [emitUnit, List.mem_map, List.mem_filter]
  refine ⟨(.text, EItem.lower 0 (.dir (.label (startLabel o .text)) :: text)), ⟨(.text, text), ⟨?_, ?_⟩, rfl⟩, rfl⟩
  · simp [text, codes]
  · cases h : text with
    | nil => exact absurd h hne
    | cons _ _ => rfl

/-! ## In the linked program -/

/-- **A function's code in the linked program**: the `.text` piece of its
unit holds it, after the unit's start label. -/
theorem linked_func {cs : List Link.Component} {L : Link.Linked}
    (hl : LinkOut cs L) {i : Nat} {c : Link.Component} (hc : cs[i]? = some c)
    {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj} {bases : List Nat}
    (hobj : emit o u alloc = .ok obj) (hcomp : c = obj.component bases) (hlen : obj.sections.length ≤ bases.length)
    {fi : Nat} {f : Mx.Func} (hf : u.funcs[fi]? = some f) :
    ∃ p ∈ L.pieces, p.foreign = false ∧ p.kind = .text ∧ ∃ pre post,
      p.dirs = ⟨.label (startLabel o .text), 0⟩ :: pre ++ sized (emitFunc o (funcNames u) fi f (alloc f)) ++ post := by
  obtain ⟨s, hs, hk, -, pre, post, hd⟩ := section_of_func o u alloc hf
  have hsec : obj.sections = (emitUnit o u alloc).sections := (emit_ok_eq hobj).2.1
  rw [← hsec] at hs
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  have hjb : j < bases.length := by omega
  let p : Link.Piece := { foreign := false, kind := obj.sections[j].kind, base := bases[j], dirs := obj.sections[j].dirs }
  have hpc : p ∈ c.pieces := by
    rw [hcomp]; simp only [Object.component, List.mem_map]
    exact ⟨(obj.sections[j], bases[j]), List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩, rfl⟩
  have hfor : c.foreign = false := by rw [hcomp]; rfl
  exact ⟨p, hl.mem hc hfor hpc, rfl, hk, pre, post, hd⟩

/-- The labels of a well-formed linked program are distinct. -/
theorem wf_labels_nodup {L : Link.Linked} (h : L.wfErrors = []) : (L.pieces.flatMap Link.Piece.labels).Nodup := by
  unfold Link.Linked.wfErrors at h
  simp only [List.append_eq_nil_iff] at h
  apply nodup_of_dups
  intro x hx hc
  have := h.1.1.1.1.2
  simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff] at this
  exact this x hx hc

/-- **A piece in the executable**: the executable is the directives before
it, its directives, and those after; the `k`-th of its directives is at
its base plus the size of those before it. -/
theorem exe_split {L : Link.Linked} (h : L.wfErrors = []) {p : Link.Piece} (hp : p ∈ L.pieces)
    {l : Kraken.Label} (hlab : l ∈ p.labels) :
    ∃ X Y, L.exe.program = X ++ p.dirs ++ Y ∧
      ∀ k, k ≤ p.dirs.length → L.exe.addrOf (X.length + k) = Int64.ofNat (p.base + sizeOf (p.dirs.take k)) := by
  have hs := wf_sorted h
  have hnd := wf_labels_nodup h
  revert hp hs hnd
  unfold Link.Linked.exe Kraken.Executable.addrOf Kraken.Executable.sizeBefore
  cases hps : L.pieces with
  | nil => intro hp; cases hp
  | cons p0 ps =>
    intro hp hs hnd
    obtain ⟨X, Y, hXY, hsz, -⟩ := layout_split (p0 :: ps) p0.base hs (fun q hq => by
      simp at hq; subst hq; exact Nat.le_refl _) hnd p hp l hlab
    refine ⟨X, Y, hXY, fun k hk => ?_⟩
    simp only []
    rw [hXY, List.append_assoc, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.take_append_of_le_length hk]
    rw [List.map_append, List.sum_append]
    rw [← int64_ofNat_add]
    congr 1
    show p0.base + (sizeOf X + sizeOf (p.dirs.take k)) = _
    omega

/-! ## The placement -/

/-- Function `fi` of unit `u` is at executable index `j`: its code sits
in the `.text` piece `p` of its unit, `j` directives into the executable
(see `exe_split`). -/
def FuncAt (L : Link.Linked) (os : List Opts) (ms : List Mx.Unit) (al : Mx.Func → Assignment) (u fi j : Nat) : Prop :=
  ∃ (un : Mx.Unit) (f : Mx.Func) (p : Link.Piece) (pre post X Y : List Link.SDir),
    ms[u]? = some un ∧ un.funcs[fi]? = some f ∧ p ∈ L.pieces ∧ p.foreign = false ∧ p.kind = .text ∧
    p.dirs = ⟨.label (startLabel (optsOf os u) .text), 0⟩ :: pre ++ sized (emitFunc (optsOf os u) (fnsOf ms u) fi f (al f)) ++ post ∧
    L.exe.program = X ++ p.dirs ++ Y ∧
    (∀ k, k ≤ p.dirs.length → L.exe.addrOf (X.length + k) = Int64.ofNat (p.base + sizeOf (p.dirs.take k))) ∧
    j = X.length + (1 + pre.length)

open Classical in
/-- The entry index of function `fi` of unit `u`. -/
noncomputable def entryOf (L : Link.Linked) (os : List Opts) (ms : List Mx.Unit) (al : Mx.Func → Assignment) (u fi : Nat) : Nat :=
  if h : ∃ j, FuncAt L os ms al u fi j then Classical.choose h else 0

theorem entryOf_spec {L : Link.Linked} {os : List Opts} {ms : List Mx.Unit} {u fi : Nat}
    (h : ∃ j, FuncAt L os ms al u fi j) : FuncAt L os ms al u fi (entryOf L os ms al u fi) := by
  unfold entryOf; rw [dite_eq_left h]; exact Classical.choose_spec h

/-- The function `fi` of unit `u`. -/
def funcOf (ms : List Mx.Unit) (u fi : Nat) : Option Mx.Func := ms[u]?.bind (·.funcs[fi]?)

/-- **The placement** of the emitted code of a link. -/
noncomputable def placementOf (L : Link.Linked) (os : List Opts) (ms : List Mx.Unit) (al : Mx.Func → Assignment) : Placement where
  entry := entryOf L os ms al
  body u fi l k := match funcOf ms u fi with
    | some f => match f.block l with
      | some b => entryOf L os ms al u fi + instrOff (optsOf os u) (fnsOf ms u) fi f (al f) l b k
      | none => 0
    | none => 0
  cont u fi l k := match funcOf ms u fi with
    | some f => match f.block l with
      | some b => entryOf L os ms al u fi + instrOff (optsOf os u) (fnsOf ms u) fi f (al f) l b k +
          ((b.body[k]?).map fun i => (callPre (sctxOf (optsOf os u) (fnsOf ms u) fi f (al f)) l k i).length).getD 0
      | none => 0
    | none => 0

theorem funcOf_eq {ms : List Mx.Unit} {u fi : Nat} {un : Mx.Unit} {f : Mx.Func} (hu : ms[u]? = some un)
    (hf : un.funcs[fi]? = some f) : funcOf ms u fi = some f := by
  simp [funcOf, hu, hf]

/-- The component list of the link. -/
abbrev compsOf (objs : List Obj) (bases : List (List Nat)) (foreign : List Link.Component) : List Link.Component :=
  (objs.zip bases).map (fun (o, b) => o.component b) ++ foreign

/-- **The emitted units' components are nonweak** (`OursStrong`): every
definition row of a nonforeign component of a link of emitted objects
with foreign ones has `weak = false` (`emit_defs_strong`; a common
global's is a common request). -/
theorem oursStrong_compsOf {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ms.length) (hf : ∀ c ∈ foreign, c.foreign = true) : OursStrong (compsOf objs bases foreign) := by
  intro c hc hcf d hd
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨⟨o, b⟩, hob, rfl⟩ := List.mem_map.mp hc
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem (List.of_mem_zip hob).1
    have hum : u < ms.length := by rw [← objs_length os ms objs he hl]; exact hu
    obtain ⟨o', ho', heo⟩ := objs_get os ms objs he hl u ms[u] (List.getElem?_eq_getElem hum)
    rw [List.getElem?_eq_getElem hu, Option.some.injEq] at ho'
    rw [ho'] at hd
    exact emit_defs_strong heo d hd
  · rw [hf c hc] at hcf; cases hcf

theorem comps_get {objs : List Obj} {bases : List (List Nat)} {foreign : List Link.Component}
    (hb : bases.length = objs.length) {u : Nat} {o : Obj} (ho : objs[u]? = some o) :
    ∃ b, bases[u]? = some b ∧ (compsOf objs bases foreign)[u]? = some (o.component b) := by
  have hu : u < objs.length := by
    rcases Nat.lt_or_ge u objs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at ho; cases ho
  obtain ⟨b, hb'⟩ : ∃ b, bases[u]? = some b := ⟨bases[u], List.getElem?_eq_getElem (by omega)⟩
  refine ⟨b, hb', ?_⟩
  rw [compsOf, List.getElem?_append_left (by simp; omega), List.getElem?_map]
  have : (objs.zip bases)[u]? = some (o, b) := by rw [List.getElem?_zip_eq_some]; exact ⟨ho, hb'⟩
  rw [this]; rfl

/-- **Every function of the units is placed** (`FuncAt`), when the
objects' sections are all placed (`hcover`). -/
theorem funcAt_exists {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length) (hL : LinkOut (compsOf objs bases foreign) L)
    (hwf : L.wfErrors = [])
    (hcover : ∀ (u : Nat) (o : Obj) (b : List Nat), objs[u]? = some o → bases[u]? = some b → o.sections.length ≤ b.length)
    {u fi : Nat} {un : Mx.Unit} {f : Mx.Func} (hu : ms[u]? = some un) (hf : un.funcs[fi]? = some f) :
    ∃ j, FuncAt L os ms al u fi j := by
  obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl u un hu
  obtain ⟨b, hbu, hc⟩ := comps_get (foreign := foreign) hb ho
  obtain ⟨p, hp, hpf, hpk, pre, post, hd⟩ := linked_func hL hc heo rfl (hcover u o b ho hbu) hf
  have hlab : startLabel (optsOf os u) .text ∈ p.labels := by
    rw [piece_labels, hd, List.cons_append, List.cons_append, dirLabels_label]; simp
  obtain ⟨X, Y, hXY, haddr⟩ := exe_split hwf hp hlab
  exact ⟨_, un, f, p, pre, post, X, Y, hu, hf, hp, hpf, hpk, by rw [fnsOf_of hu]; exact hd, hXY, haddr, rfl⟩

/-! ## `Placed`, field by field -/

section Fields

variable {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {L : Link.Linked} {st : Link.Linked.Stack}
  {F : Open.Iface}

/-- The context of the link with its placement. -/
noncomputable abbrev ctxL (os : List Opts) (ms : List Mx.Unit) (objs : List Obj) (L : Link.Linked)
    (st : Link.Linked.Stack) (F : Open.Iface) : ECtx :=
  ctxOf os ms al objs L st F (placementOf L os ms al)

/-- `FuncAt` with the function named. -/
theorem funcAt_of {u fi j : Nat} {un : Mx.Unit} {f : Mx.Func} (h : FuncAt L os ms al u fi j)
    (hu : ms[u]? = some un) (hf : un.funcs[fi]? = some f) :
    ∃ (p : Link.Piece) (pre post X Y : List Link.SDir), p ∈ L.pieces ∧ p.foreign = false ∧ p.kind = .text ∧
      p.dirs = ⟨.label (startLabel (optsOf os u) .text), 0⟩ :: pre ++ sized (emitFunc (optsOf os u) (fnsOf ms u) fi f (al f)) ++ post ∧
      L.exe.program = X ++ p.dirs ++ Y ∧
      (∀ k, k ≤ p.dirs.length → L.exe.addrOf (X.length + k) = Int64.ofNat (p.base + sizeOf (p.dirs.take k))) ∧
      j = X.length + (1 + pre.length) := by
  obtain ⟨un', f', p, pre, post, X, Y, hu', hf', h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [hu] at hu'; cases hu'
  rw [hf] at hf'; cases hf'
  exact ⟨p, pre, post, X, Y, h1, h2, h3, h4, h5, h6, h7⟩

theorem getElem?_mid {α : Type _} (X P C Q Y : List α) {m : Nat} (hm : m < C.length) :
    (X ++ (P ++ C ++ Q) ++ Y)[X.length + P.length + m]? = C[m]? := by
  rw [List.append_assoc X, List.getElem?_append_right (by omega), Nat.add_assoc, Nat.add_sub_cancel_left,
    List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hm]

/-- `Placed.func` from `FuncAt`. -/
theorem placedAt_of_funcAt {u fi j : Nat} {un : Mx.Unit} {f : Mx.Func} (h : FuncAt L os ms al u fi j)
    (hu : ms[u]? = some un) (hf : un.funcs[fi]? = some f) :
    PlacedAt (L.toImage st) j (sized (emitFunc (optsOf os u) (fnsOf ms u) fi f (al f))) := by
  obtain ⟨p, pre, post, X, Y, -, -, -, hd, hXY, -, rfl⟩ := funcAt_of h hu hf
  intro m hm
  show L.exe.program[_]? = _
  rw [hXY, hd, List.cons_append]
  have := getElem?_mid X (⟨.label (startLabel (optsOf os u) .text), 0⟩ :: pre)
    (sized (emitFunc (optsOf os u) (fnsOf ms u) fi f (al f))) post Y hm
  simp only [List.length_cons, List.cons_append] at this
  rw [← this]; congr 1; omega

theorem placed_body {u : Nat} {un : Mx.Unit} {fi : Nat} {f : Mx.Func} {l : IR.Label} {b : Mx.Block} (k : Nat)
    (hu : ms[u]? = some un) (hf : un.funcs[fi]? = some f) (hb : f.block l = some b) :
    (placementOf L os ms al).body u fi l k = (placementOf L os ms al).entry u fi + instrOff (optsOf os u) (fnsOf ms u) fi f (al f) l b k := by
  simp only [placementOf, funcOf_eq hu hf, hb]

theorem placed_cont {u : Nat} {un : Mx.Unit} {fi : Nat} {f : Mx.Func} {l : IR.Label} {b : Mx.Block} {k : Nat}
    {i : Mx.Instr} (hu : ms[u]? = some un) (hf : un.funcs[fi]? = some f) (hb : f.block l = some b)
    (hi : b.body[k]? = some i) :
    (placementOf L os ms al).cont u fi l k = (placementOf L os ms al).body u fi l k +
      (callPre (sctxOf (optsOf os u) (fnsOf ms u) fi f (al f)) l k i).length := by
  simp only [placementOf, funcOf_eq hu hf, hb, hi, Option.map_some, Option.getD_some]

theorem stackRW_of {s₀ : MachineState} (hld : Link.LinkLoaded L st s₀ prof) :
    ∀ x, (L.toImage st).stackLo ≤ x → x < (L.toImage st).top → ¬ (L.toImage st).ReadOnlyAt x := by
  rintro x h1 h2 ⟨r, hr, hr1, hr2⟩
  have := hld.loaded.readOnly r hr
  have := hld.loaded.order
  dsimp only [Link.Linked.toImageAs] at *
  omega

theorem sym_of {s₀ : MachineState} (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ms.length) :
    ∀ (u : Nat) (g : IR.SymRef) (A : Nat), (Emit.layout L objs st F).symAddr (IR.Cfg.symOfRef u g) = some A →
      ∃ ad, (L.toImage st).addr (symLabel (optsOf os u) g) = some ad ∧ ad.toBitVec = BitVec.ofNat 64 A := by
  intro u g A h
  simp only [Emit.layout, IR.Cfg.symOfRef] at h
  have haddr : ∀ n, (Option.bind (some n) fun n => (L.addr n).map (·.toBitVec.toNat)) = some A →
      n = symLabel (optsOf os u) g → ∃ ad, (L.toImage st).addr (symLabel (optsOf os u) g) = some ad ∧
        ad.toBitVec = BitVec.ofNat 64 A := by
    intro n hn hnl
    subst hnl
    simp only [Option.bind_some, Option.map_eq_some_iff] at hn
    obtain ⟨ad, had, rfl⟩ := hn
    exact ⟨ad, by rw [Image.addr]; exact (L.addr_eq _).trans had, by simp⟩
  cases hg : g.internal
  · simp only [hg, Bool.false_eq_true, ite_false, Emit.symName] at h
    exact haddr _ h (by simp [symLabel, hg])
  · simp only [hg, ite_true, Emit.symName] at h
    cases ho : objs[u]? with
    | none => rw [ho] at h; simp at h
    | some o =>
      rw [ho] at h
      have hu : u < ms.length := by
        rw [← objs_length os ms objs he hl]
        rcases Nat.lt_or_ge u objs.length with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none h'] at ho; cases ho
      obtain ⟨o', ho', heo⟩ := objs_get os ms objs he hl u ms[u] (List.getElem?_eq_getElem hu)
      rw [ho] at ho'; cases ho'
      simp only [Option.bind_some] at h
      split at h
      · exact haddr _ h (by simp [symLabel, hg, emit_tag heo])
      · simp at h

end Fields

/-! ## Labels and frames -/

/-- **A label's address** in a well-formed linked program. -/
theorem label_addr {L : Link.Linked} (h : L.wfErrors = []) {p : Link.Piece} (hp : p ∈ L.pieces)
    {pre post : List Link.SDir} {l : Kraken.Label} (hd : p.dirs = pre ++ ⟨.label l, 0⟩ :: post) :
    L.addr l = some (Int64.ofNat (p.base + sizeOf pre)) := by
  have := labelPlacement h p hp pre l post hd
  unfold symNat at this
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp this
  rw [ha, ← he, Link.int64_ofNat_toNat]

/-- The function's label in the `FuncAt` piece. -/
theorem funcAt_label {L : Link.Linked} {os : List Opts} {ms : List Mx.Unit} (hwf : L.wfErrors = [])
    {u fi j : Nat} {un : Mx.Unit} {f : Mx.Func} (h : FuncAt L os ms al u fi j)
    (hu : ms[u]? = some un) (hf : un.funcs[fi]? = some f) :
    L.addr (symLabel (optsOf os u) f.name) = some (L.exe.addrOf j) := by
  obtain ⟨p, pre, post, X, Y, hp, -, -, hd, hXY, haddr, rfl⟩ := funcAt_of h hu hf
  have hk : 1 + pre.length ≤ p.dirs.length := by rw [hd]; simp; omega
  by_cases ha : hasAlias (optsOf os u) f.name = true
  · have hcode : sized (emitFunc (optsOf os u) (fnsOf ms u) fi f (al f)) =
        ⟨.label (aliasLabel (optsOf os u) fi), 0⟩ :: ⟨.label (symLabel (optsOf os u) f.name), 0⟩ ::
          sized ((emitFunc (optsOf os u) (fnsOf ms u) fi f (al f)).drop 2) := by
      unfold emitFunc entryLabels aliasCode; simp [sized, dirSize, ha]
    have hd' : p.dirs = (⟨.label (startLabel (optsOf os u) .text), 0⟩ :: pre ++
        [⟨.label (aliasLabel (optsOf os u) fi), 0⟩]) ++ ⟨.label (symLabel (optsOf os u) f.name), 0⟩ ::
          (sized ((emitFunc (optsOf os u) (fnsOf ms u) fi f (al f)).drop 2) ++ post) := by
      rw [hd, hcode]; simp
    rw [label_addr hwf hp hd', haddr (1 + pre.length) hk, hd']
    congr 3
    rw [List.take_append_of_le_length (by simp; omega), show 1 + pre.length = pre.length + 1 by omega,
      List.cons_append, List.take_succ_cons, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    simp [sizeOf_append, sizeOf_cons, sizeOf]
  · have hcode : sized (emitFunc (optsOf os u) (fnsOf ms u) fi f (al f)) =
        ⟨.label (symLabel (optsOf os u) f.name), 0⟩ :: sized ((emitFunc (optsOf os u) (fnsOf ms u) fi f (al f)).drop 1) := by
      unfold emitFunc entryLabels aliasCode; simp [sized, dirSize, ha]
    have hd' : p.dirs = (⟨.label (startLabel (optsOf os u) .text), 0⟩ :: pre) ++
        ⟨.label (symLabel (optsOf os u) f.name), 0⟩ :: (sized ((emitFunc (optsOf os u) (fnsOf ms u) fi f (al f)).drop 1) ++ post) := by
      rw [hd, hcode]; simp
    rw [label_addr hwf hp hd', haddr (1 + pre.length) hk, hd']
    congr 3
    rw [List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]

/-- The function's alias, when it has one, in the `FuncAt` piece: at
the function's entry. -/
theorem funcAt_alias {L : Link.Linked} {os : List Opts} {ms : List Mx.Unit} (hwf : L.wfErrors = [])
    {u fi j : Nat} {un : Mx.Unit} {f : Mx.Func} (h : FuncAt L os ms al u fi j)
    (hu : ms[u]? = some un) (hf : un.funcs[fi]? = some f) (ha : hasAlias (optsOf os u) f.name = true) :
    L.addr (aliasLabel (optsOf os u) fi) = some (L.exe.addrOf j) := by
  obtain ⟨p, pre, post, X, Y, hp, -, -, hd, hXY, haddr, rfl⟩ := funcAt_of h hu hf
  have hk : 1 + pre.length ≤ p.dirs.length := by rw [hd]; simp; omega
  have hcode : sized (emitFunc (optsOf os u) (fnsOf ms u) fi f (al f)) =
      ⟨.label (aliasLabel (optsOf os u) fi), 0⟩ :: sized ((emitFunc (optsOf os u) (fnsOf ms u) fi f (al f)).drop 1) := by
    unfold emitFunc entryLabels aliasCode; simp [sized, dirSize, ha]
  have hd' : p.dirs = (⟨.label (startLabel (optsOf os u) .text), 0⟩ :: pre) ++
      ⟨.label (aliasLabel (optsOf os u) fi), 0⟩ :: (sized ((emitFunc (optsOf os u) (fnsOf ms u) fi f (al f)).drop 1) ++ post) := by
    rw [hd, hcode]; simp
  rw [label_addr hwf hp hd', haddr (1 + pre.length) hk, hd']
  congr 3
  rw [List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]

/-- The frames of a unit, by label. -/
theorem lookup_frames (o : Opts) (alloc : Mx.Func → Assignment) :
    ∀ (fs : List Mx.Func) (l : String) (fr : Bridge.FrameLayout),
      (fs.map fun f => (symLabel o f.name, frameOf f (alloc f))).lookup l = some fr →
      ∃ (fi : Nat) (f : Mx.Func), fs[fi]? = some f ∧ symLabel o f.name = l ∧ fr = frameOf f (alloc f)
  | [], _, _, h => by simp at h
  | f :: fs, l, fr, h => by
    simp only [List.map_cons, List.lookup] at h
    split at h
    · next hb =>
      cases h
      exact ⟨0, f, rfl, by simp at hb; exact hb.symm, rfl⟩
    · obtain ⟨fi, f', h1, h2, h3⟩ := lookup_frames o alloc fs l fr h
      exact ⟨fi + 1, f', by simpa using h1, h2, h3⟩

theorem lookup_frames_some (o : Opts) (alloc : Mx.Func → Assignment) :
    ∀ (fs : List Mx.Func) {fi : Nat} {f : Mx.Func}, fs[fi]? = some f →
      ((fs.map fun f => (symLabel o f.name, frameOf f (alloc f))).lookup (symLabel o f.name)).isSome
  | [], _, _, h => by simp at h
  | g :: fs, fi, f, h => by
    simp only [List.map_cons, List.lookup]
    split
    · rfl
    · cases fi with
      | zero => simp at h; subst h; simp_all
      | succ fi => exact lookup_frames_some o alloc fs (by simpa using h)

theorem findSome?_unique {α β : Type _} (g : α → Option β) :
    ∀ (l : List α) (u : Nat) (x0 : α) (v : β), l[u]? = some x0 → g x0 = some v →
      (∀ j x, l[j]? = some x → (g x).isSome → j = u) → l.findSome? g = some v
  | [], _, _, _, h, _, _ => by simp at h
  | a :: l, u, x0, v, h, hg, huniq => by
    rw [List.findSome?_cons]
    cases u with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; rw [hg]
    | succ u =>
      have ha : g a = none := by
        cases hga : g a with
        | none => rfl
        | some _ => exact absurd (huniq 0 a rfl (by simp [hga])) (by omega)
      rw [ha]
      exact findSome?_unique g l u x0 v (by simpa using h) hg fun j x hx hs => by
        have := huniq (j + 1) x (by simpa using hx) hs; omega

/-- **The functions of the units have distinct labels** (the link's
`duplicateLabel` check gives it, as every function's label is in its
unit's linked `.text` piece: `funcLabelsDistinct_of`,
`Proof/Emit/LinkFacts.lean`). -/
def FuncLabelsDistinct (os : List Opts) (ms : List Mx.Unit) : Prop :=
  ∀ (u u' : Nat) (un un' : Mx.Unit) (fi fi' : Nat) (f f' : Mx.Func), ms[u]? = some un → ms[u']? = some un' →
    un.funcs[fi]? = some f → un'.funcs[fi']? = some f' →
    symLabel (optsOf os u) f.name = symLabel (optsOf os u') f'.name → u = u' ∧ fi = fi'

/-- The layout's frame of each function of the units is emission's. -/
def FramesPlaced (E : ECtx) : Prop :=
  ∀ (u : Nat) (un : Mx.Unit) (fi : Nat) (fn : Mx.Func), E.P[u]? = some un → un.funcs[fi]? = some fn →
    E.FL.frame (IR.Cfg.symOfRef u fn.name) = some (frameOf fn (E.al fn))

/-- Each function's label, and its alias if it has one, is at its entry (`Image.addr` is Kraken's label
resolution, `Image.exe.labels.label?`). -/
def FuncLabels (E : ECtx) : Prop :=
  ∀ (u : Nat) (un : Mx.Unit) (fi : Nat) (fn : Mx.Func), E.P[u]? = some un → un.funcs[fi]? = some fn →
    E.I.base.addr (symLabel (E.opts u) fn.name) = some (E.addr (E.pl.entry u fi)) ∧
    (hasAlias (E.opts u) fn.name = true → E.I.base.addr (aliasLabel (E.opts u) fi) = some (E.addr (E.pl.entry u fi)))

theorem frame_of_label {os : List Opts} {ms : List Mx.Unit} {objs : List Obj}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hD : FuncLabelsDistinct os ms) {u : Nat} {un : Mx.Unit} {fi : Nat} {fn : Mx.Func} {o : Obj}
    (hu : ms[u]? = some un) (hf : un.funcs[fi]? = some fn) (ho : objs[u]? = some o) :
    o.frames.lookup (symLabel (optsOf os u) fn.name) = some (frameOf fn (al fn)) := by
  obtain ⟨o', ho', heo⟩ := objs_get os ms objs he hl u un hu
  rw [ho] at ho'; cases ho'
  rw [(emit_ok_eq heo).2.2.2]
  simp only [emitUnit]
  obtain ⟨fr, hfr⟩ := Option.isSome_iff_exists.mp (lookup_frames_some (optsOf os u) al un.funcs hf)
  obtain ⟨fi', f', h1, h2, h3⟩ := lookup_frames (optsOf os u) al un.funcs _ fr hfr
  obtain ⟨-, rfl⟩ := hD u u un un fi' fi f' fn hu hu h1 hf h2
  rw [hf] at h1; cases h1
  rw [hfr, h3]

/-- **`FramesPlaced`.** -/
theorem framesPlaced {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {L : Link.Linked}
    {st : Link.Linked.Stack} {F : Open.Iface} {pl : Placement}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hD : FuncLabelsDistinct os ms) : FramesPlaced (ctxOf os ms al objs L st F pl) := by
  intro u un fi fn hu hf
  obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl u un hu
  show Emit.frameOfSym objs (IR.Cfg.symOfRef u fn.name) = _
  have hlab := frame_of_label he hl hD hu hf ho
  cases hint : fn.name.internal
  · simp only [IR.Cfg.symOfRef, hint, Bool.false_eq_true, ite_false, Emit.frameOfSym]
    have hname : fn.name.name = symLabel (optsOf os u) fn.name := by simp [symLabel, hint]
    refine findSome?_unique _ objs u o _ ho (by rw [hname]; exact hlab) fun j x hx hs => ?_
    have hj : j < ms.length := by
      rw [← objs_length os ms objs he hl]
      rcases Nat.lt_or_ge j objs.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hx; cases hx
    obtain ⟨x', hx', hex⟩ := objs_get os ms objs he hl j ms[j] (List.getElem?_eq_getElem hj)
    rw [hx] at hx'; cases hx'
    obtain ⟨fr, hfr⟩ := Option.isSome_iff_exists.mp hs
    rw [(emit_ok_eq hex).2.2.2] at hfr
    obtain ⟨fi', f', h1, h2, -⟩ := lookup_frames (optsOf os j) al ms[j].funcs _ fr hfr
    exact (hD j u ms[j] un fi' fi f' fn (List.getElem?_eq_getElem hj) hu h1 hf (h2.trans hname)).1
  · simp only [IR.Cfg.symOfRef, hint, ite_true, Emit.frameOfSym, ho, Option.bind_some]
    rw [emit_tag heo]
    have : (optsOf os u).unitTag ++ "." ++ fn.name.name = symLabel (optsOf os u) fn.name := by simp [symLabel, hint]
    rw [this, hlab]; rfl

/-- **`FuncLabels`**, for the link's placement. -/
theorem funcLabels {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked} {st : Link.Linked.Stack}
    {F : Open.Iface}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length) (hL : LinkOut (compsOf objs bases foreign) L)
    (hwf : L.wfErrors = [])
    (hcover : ∀ (u : Nat) (o : Obj) (b : List Nat), objs[u]? = some o → bases[u]? = some b → o.sections.length ≤ b.length) :
    FuncLabels (ctxOf os ms al objs L st F (placementOf L os ms al)) := by
  intro u un fi fn hu hf
  have h := entryOf_spec (funcAt_exists he hl hb hL hwf hcover hu hf)
  refine ⟨?_, fun ha => ?_⟩
  · show L.exe.labels.label? _ = some (L.exe.addrOf _)
    rw [L.addr_eq]
    exact funcAt_label hwf h hu hf
  · show L.exe.labels.label? _ = some (L.exe.addrOf _)
    rw [L.addr_eq]
    exact funcAt_alias hwf h hu hf ha

/-! ## Block labels -/

theorem split_at {α : Type _} (A : List α) (x : α) (B : List α) :
    A ++ x :: B = (A ++ x :: B).take A.length ++ x :: (A ++ x :: B).drop (A.length + 1) := by
  induction A with
  | nil => simp
  | cons a A ih => simp

/-- Block `l`'s label is the directive just before its first body
position. -/
theorem emitFunc_label (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) {l : IR.Label} {b : Mx.Block}
    (hb : f.block l = some b) :
    ∃ n, instrOff o fns fi f a l b 0 = n + 1 ∧
      emitFunc o fns fi f a = (emitFunc o fns fi f a).take n ++ .label (blockLabel o fi l) :: (emitFunc o fns fi f a).drop (n + 1) ∧
      ((emitFunc o fns fi f a).take n).length = n := by
  obtain ⟨rest, hp⟩ := blocks_split l f.blocks b hb
  have hcode : emitFunc o fns fi f a =
      (headCode o fns fi f a ++ blocksCode (sctxOf o fns fi f a) 0 (blocksBefore l f.blocks)) ++
        Kraken.Directive.label (blockLabel o fi l) :: ((sctxOf o fns fi f a).bodyFrom l 0 b.body ++
          ((sctxOf o fns fi f a).term (2 * (blocksBefore l f.blocks).length) b.term).1 ++
          (blocksCode (sctxOf o fns fi f a) (2 * (blocksBefore l f.blocks).length + 2) rest ++
            trampsCode (sctxOf o fns fi f a) 0 f.blocks ++ [.label (endLabel o fi)])) := by
    rw [emitFunc_eq]
    conv => lhs; rw [hp]
    rw [blocksCode_append]
    simp only [blocksCode, blockCode, headCode, List.append_assoc, Nat.zero_add, List.cons_append,
      List.singleton_append]
    rw [← hp]; rfl
  refine ⟨(headCode o fns fi f a ++ blocksCode (sctxOf o fns fi f a) 0 (blocksBefore l f.blocks)).length, ?_, ?_, ?_⟩
  · simp [instrOff]
  · rw [hcode]; exact split_at _ _ _
  · rw [hcode, List.take_left]

/-- `TermInv.labels`: every block's label resolves to its first body
position. -/
def LabelsPlaced (E : ECtx) : Prop :=
  ∀ (u : Nat) (un : Mx.Unit) (fi : Nat) (f : Mx.Func) (l : IR.Label) (b : Mx.Block),
    E.P[u]? = some un → un.funcs[fi]? = some f → f.block l = some b →
    E.I.base.exe.labels.label? (blockLabel (E.opts u) fi l) = some (E.addr (E.pl.body u fi l 0))

theorem take_succ_mid {α : Type _} (D : List α) (x : α) (R : List α) :
    (D ++ x :: R).take (D.length + 1) = D ++ [x] := by
  induction D with
  | nil => simp
  | cons a D ih => simp [ih]

/-- **`LabelsPlaced`**, for the link's placement. -/
theorem labelsPlaced {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked} {st : Link.Linked.Stack}
    {F : Open.Iface}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length) (hL : LinkOut (compsOf objs bases foreign) L)
    (hwf : L.wfErrors = [])
    (hcover : ∀ (u : Nat) (o : Obj) (b : List Nat), objs[u]? = some o → bases[u]? = some b → o.sections.length ≤ b.length) :
    LabelsPlaced (ctxOf os ms al objs L st F (placementOf L os ms al)) := by
  intro u un fi f l b hu hf hbl
  have hu' : ms[u]? = some un := hu
  have h := entryOf_spec (funcAt_exists he hl hb hL hwf hcover hu' hf)
  obtain ⟨p, pre, post, X, Y, hp, -, -, hd, hXY, haddr, hj⟩ := funcAt_of h hu' hf
  show L.exe.labels.label? (blockLabel (optsOf os u) fi l) = some (L.exe.addrOf ((placementOf L os ms al).body u fi l 0))
  rw [L.addr_eq, placed_body 0 hu' hf hbl]
  show _ = some (L.exe.addrOf (entryOf L os ms al u fi + _))
  generalize hc : emitFunc (optsOf os u) (fnsOf ms u) fi f (al f) = code at hd
  obtain ⟨n, hn, hsplit, hlen⟩ := emitFunc_label (optsOf os u) (fnsOf ms u) fi f (al f) hbl
  rw [hc] at hsplit hlen
  rw [hn]
  generalize hD : (⟨.label (startLabel (optsOf os u) .text), 0⟩ :: pre ++ sized (code.take n) : List Link.SDir) = D
  have hd' : p.dirs = D ++ ⟨.label (blockLabel (optsOf os u) fi l), 0⟩ :: (sized (code.drop (n + 1)) ++ post) := by
    have hs : sized code = sized (code.take n) ++ ⟨.label (blockLabel (optsOf os u) fi l), 0⟩ ::
        sized (code.drop (n + 1)) := by
      conv => lhs; rw [hsplit]
      simp [sized, dirSize]
    rw [hd, hs, ← hD]; simp
  have hDl : D.length = 1 + pre.length + n := by rw [← hD]; simp [sized_length, hlen]; omega
  rw [label_addr hwf hp hd', hj, show X.length + (1 + pre.length) + (n + 1) = X.length + (D.length + 1) by omega,
    haddr _ (by rw [hd']; simp), hd', take_succ_mid, sizeOf_append]
  simp [sizeOf]

/-! ## The kinds of the emitted directives -/

/-- Instructions and labels only. -/
def ILCode (c : Code) : Prop := ∀ d ∈ c, (∃ i, d = .instr i) ∨ ∃ l, d = .label l

theorem ILCode.ofAllI {c : Code} (h : AllI c) : ILCode c := fun d hd => .inl (h d hd)
theorem ILCode.append {a b : Code} (ha : ILCode a) (hb : ILCode b) : ILCode (a ++ b) := fun d hd =>
  (List.mem_append.mp hd).elim (ha d) (hb d)
theorem ILCode.label (l : Kraken.Label) : ILCode [.label l] := fun d hd => by
  simp only [List.mem_singleton] at hd; exact .inr ⟨l, hd⟩
theorem ILCode.cons {d : Directive} {c : Code} (hd : (∃ i, d = .instr i) ∨ ∃ l, d = .label l) (hc : ILCode c) :
    ILCode (d :: c) := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hd
  · exact hc x hx

theorem allI_growStep (k : Nat) : AllI (growStep k) := AllI.two _ _

theorem allI_grow : ∀ n, AllI (grow n)
  | n => by
    rw [grow]
    split
    · split
      · exact AllI.nil
      · exact allI_growStep _
    · exact (allI_growStep _).append (allI_grow _)
termination_by n => n
decreasing_by unfold guardSize at *; omega

theorem allI_movReg (R S : Reg64) : AllI [movReg R S] := AllI.one _

theorem allI_prologue (c : FCtx) (ps : List (Bits × Mx.VReg)) (fl : List Bool) : AllI (prologue c ps fl) := by
  unfold prologue
  refine ((((allI_grow _).append (allI_flatMap fun _ _ => allI_stRsp _ _)).append (allI_vaSpill _)).append
    (allI_flatMap fun x _ => ?_)).append
    (allI_flatMap fun _ _ => ((allI_leaRsp _ _).append (allI_loadAt _ _)).append (allI_stV _ _ _))
  exact fun d hd => by
    rcases List.mem_cons.mp hd with rfl | hd
    · unfold srcMove; split <;> exact ⟨_, rfl⟩
    · exact ((allI_zext _ _).append (allI_stV _ _ _)) d hd

theorem allI_instrAll (c : SCtx) (i : Mx.Instr) : AllI (c.instr i) := by
  cases i with
  | call f args ret =>
    exact (((((allI_stackArgs _ _).append (allI_argMoves _ _)).append (allI_sseMoves _ _)).append
      ((allI_alSet _).append (AllI.one _)))).append (allI_callRet _ _ _)
  | callInd g args ret =>
    exact (((((allI_stackArgs _ _).append (allI_argMoves _ _)).append (allI_ldV _ _ _)).append
      (allI_sseMoves _ _)).append ((allI_alSet _).append (AllI.one _))).append (allI_callRet _ _ _)
  | div sg w q r x y =>
    rw [div_code]
    exact ((((allI_ldV _ _ _).append (allI_ldV _ _ _)).append (allI_divCore _ _)).append
      (allI_optStV _ _ _)).append (allI_optStV _ _ _)
  | _ => exact allI_instr c _ (by simp) (by simp) (by simp)

/-- A `cmpxchg` loop is instructions and its two labels. -/
theorem ilCode_loopCore (op : Mx.LockOp) (w : Bits) (lr le : Kraken.Label) : ILCode (loopCore op w lr le) := by
  intro d hd
  unfold loopCore at hd
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | hd | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨_, rfl⟩
  · exact .inl (allI_loadAt w .rax d hd)
  all_goals first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩ | (cases op <;> exact .inl ⟨_, rfl⟩)

/-- The code of a block's instruction at a position is instructions,
and, for a volatile access, its label, for a `cmpxchg` loop its two. -/
theorem ilCode_instrAt (c : SCtx) (l : IR.Label) (j : Nat) (i : Mx.Instr) : ILCode (c.instrAt l j i) := by
  intro d hd
  have hA := allI_instrAll c i
  by_cases hv : i.atPos = false
  · rw [show c.instrAt l j i = c.instr i by
      cases i <;> first | rfl | simp [Mx.Instr.atPos, Mx.Instr.isVol, Mx.Instr.isLoop] at hv] at hd
    exact .inl (hA d hd)
  cases i <;> simp only [Mx.Instr.atPos, Mx.Instr.isVol, Mx.Instr.isLoop, Bool.or_false, Bool.false_or,
    not_true_eq_false] at hv
  case aloop op w dst a s =>
    exact ((((ILCode.ofAllI (allI_ldV _ _ _)).append (ILCode.ofAllI (allI_addr _ _))).append
      (ilCode_loopCore _ _ _ _)).append (ILCode.ofAllI (allI_zext _ _))).append (ILCode.ofAllI (allI_stV _ _ _)) d hd
  all_goals
    simp only [SCtx.instrAt, List.mem_append, List.mem_cons] at hd
    first
    | (rcases hd with ((hd | rfl | hd) | hd) | hd <;>
        first | exact .inr ⟨_, rfl⟩ | exact .inl (hA d (by simp [SCtx.instr, SCtx.ldOp, hd])))
    | (rcases hd with (hd | hd) | rfl | hd <;>
        first | exact .inr ⟨_, rfl⟩ | exact .inl (hA d (by simp [SCtx.instr, hd])))

theorem ilCode_bodyFrom (c : SCtx) (l : IR.Label) : ∀ (j : Nat) (is : List Mx.Instr), ILCode (c.bodyFrom l j is)
  | _, [] => fun _ h => absurd h List.not_mem_nil
  | j, i :: is => (ilCode_instrAt c l j i).append (ilCode_bodyFrom c l (j + 1) is)

theorem allI_jumpTo (l : Kraken.Label) : AllI (jumpTo l) := by
  rw [jumpTo_eq]; exact fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> exact ⟨_, rfl⟩

theorem allI_edge (c : SCtx) (e : Mx.Edge) : AllI (c.edge e) := (allI_edgeMoves c e).append (allI_jumpTo _)

theorem allI_epilogue (c : FCtx) : AllI (epilogue c) := by
  unfold epilogue
  exact ((allI_flatMap fun _ _ => allI_ldRsp _ _).append (allI_shrink _)).append (AllI.one _)

theorem ilCode_term (c : SCtx) (n : Nat) (t : Mx.Term) : ILCode (c.term n t).1 ∧ ILCode (c.term n t).2 := by
  cases t with
  | jmp e => exact ⟨.ofAllI (allI_edge c e), fun _ h => absurd h List.not_mem_nil⟩
  | br w cc a b t f =>
    refine ⟨.ofAllI ?_, ?_⟩
    · simp only [SCtx.term]
      refine ((((AllI.two _ _).append (allI_ldOp _ _ _ _)).append (allI_ldV _ _ _)).append ?_).append
        (AllI.two _ _)
      exact fun d hd => by simp only [cmpCore, List.mem_singleton] at hd; exact ⟨_, hd⟩
    · simp only [SCtx.term]
      refine ILCode.append ?_ ?_ <;>
      · split
        · exact fun _ h => absurd h List.not_mem_nil
        · exact ILCode.cons (.inr ⟨_, rfl⟩) (.ofAllI (allI_edge _ _))
  | ret v =>
    refine ⟨.ofAllI ?_, fun _ h => absurd h List.not_mem_nil⟩
    simp only [SCtx.term]
    exact (allI_retLd _ _ _).append (allI_epilogue _)
  | trap => exact ⟨.ofAllI (AllI.one _), fun _ h => absurd h List.not_mem_nil⟩

theorem ilCode_blocksCode (c : SCtx) : ∀ (n : Nat) (bs : List (IR.Label × Mx.Block)),
    ILCode (blocksCode c n bs) ∧ ILCode (trampsCode c n bs)
  | _, [] => ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | n, lb :: bs => by
    have ih := ilCode_blocksCode c (n + 2) bs
    have ht := ilCode_term c n lb.2.term
    simp only [blocksCode, trampsCode, blockCode]
    exact ⟨((((ILCode.label _).append (ilCode_bodyFrom c lb.1 0 lb.2.body)).append ht.1).append ih.1),
      ht.2.append ih.2⟩

/-- **Every directive of a function's code is an instruction or a label.** -/
theorem ilCode_emitFunc (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) : ILCode (emitFunc o fns fi f a) := by
  rw [emitFunc_eq]
  have hb := ilCode_blocksCode (sctxOf o fns fi f a) 0 f.blocks
  have he : ILCode (entryLabels o fi f) := by
    unfold entryLabels aliasCode
    refine ILCode.append ?_ (ILCode.label _)
    split
    · exact ILCode.label _
    · exact fun _ h => nomatch h
  exact ((((he.append (.ofAllI (allI_prologue _ _ _))).append (.ofAllI (allI_jumpTo _))).append
    hb.1).append hb.2).append (ILCode.label _)

/-! ## Our instructions in the image -/

theorem sizeOf_take_succ : ∀ {l : List Link.SDir} {t : Nat} {c : Link.SDir}, l[t]? = some c →
    sizeOf (l.take (t + 1)) = sizeOf (l.take t) + c.size
  | [], _, _, h => by simp at h
  | d :: l, 0, c, h => by simp at h; subst h; simp [sizeOf]
  | d :: l, t + 1, c, h => by
    simp only [List.take_succ_cons, sizeOf_cons]
    rw [sizeOf_take_succ (l := l) (t := t) (by simpa using h)]; omega

theorem sizeOf_take_le : ∀ (l : List Link.SDir) (t : Nat), sizeOf (l.take t) ≤ sizeOf l
  | [], _ => by simp [sizeOf]
  | d :: l, 0 => by simp [sizeOf]
  | d :: l, t + 1 => by
    simp only [List.take_succ_cons, sizeOf_cons]; have := sizeOf_take_le l t; omega

theorem wf_high {L : Link.Linked} (h : L.wfErrors = []) : ∀ p ∈ L.pieces, p.hi ≤ 2 ^ 47 := by
  unfold Link.Linked.wfErrors at h
  simp only [List.append_eq_nil_iff] at h
  have hhigh : L.pieces.all (·.hi ≤ 2 ^ 47) = true := by
    have := h.1.1.1.1.1.2; revert this; split <;> simp_all
  intro p hp; simpa using List.all_eq_true.mp hhigh p hp

theorem text_hull {L : Link.Linked} (h : L.wfErrors = []) {p : Link.Piece} (hp : p ∈ L.pieces)
    (hk : p.kind = .text) : ∃ r ∈ L.hulls .text, r.1 ≤ p.base ∧ p.hi ≤ r.2 :=
  piece_in_hulls h hp hk

/-- The `m`-th directive of a placed function: its index, its address and
the next one, inside its piece. -/
theorem funcAt_dir {L : Link.Linked} {os : List Opts} {ms : List Mx.Unit} {u fi j : Nat} {un : Mx.Unit}
    {f : Mx.Func} (h : FuncAt L os ms al u fi j) (hu : ms[u]? = some un) (hf : un.funcs[fi]? = some f) {m : Nat}
    {c : Link.SDir} (hc : (sized (emitFunc (optsOf os u) (fnsOf ms u) fi f (al f)))[m]? = some c) :
    ∃ (p : Link.Piece) (a : Nat), p ∈ L.pieces ∧ p.foreign = false ∧ p.kind = .text ∧ c ∈ p.dirs ∧
      L.exe.program[j + m]? = some c ∧ L.exe.addrOf (j + m) = Int64.ofNat a ∧
      L.exe.addrOf (j + m + 1) = Int64.ofNat (a + c.size) ∧ p.base ≤ a ∧ a + c.size ≤ p.hi := by
  obtain ⟨p, pre, post, X, Y, hp, hpf, hpk, hd, hXY, haddr, rfl⟩ := funcAt_of h hu hf
  have hm : m < (sized (emitFunc (optsOf os u) (fnsOf ms u) fi f (al f))).length := by
    rcases Nat.lt_or_ge m (sized (emitFunc (optsOf os u) (fnsOf ms u) fi f (al f))).length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hc; cases hc
  have hpt : p.dirs[1 + pre.length + m]? = some c := by
    rw [hd, List.cons_append, List.cons_append]
    have := getElem?_mid [] (⟨.label (startLabel (optsOf os u) .text), 0⟩ :: pre)
      (sized (emitFunc (optsOf os u) (fnsOf ms u) fi f (al f))) post [] hm
    simp only [List.nil_append, List.append_nil, List.length_cons, List.cons_append, List.length_nil,
      Nat.zero_add] at this
    rw [show 1 + pre.length + m = pre.length + 1 + m by omega, this, hc]
  have hlt : 1 + pre.length + m < p.dirs.length := by
    rcases Nat.lt_or_ge (1 + pre.length + m) p.dirs.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hpt; cases hpt
  refine ⟨p, p.base + sizeOf (p.dirs.take (1 + pre.length + m)), hp, hpf, hpk, List.mem_of_getElem? hpt, ?_, ?_, ?_,
    by omega, ?_⟩
  · rw [hXY, show X.length + (1 + pre.length) + m = X.length + (1 + pre.length + m) by omega,
      List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hlt, hpt]
  · rw [show X.length + (1 + pre.length) + m = X.length + (1 + pre.length + m) by omega]
    exact haddr _ (by omega)
  · rw [show X.length + (1 + pre.length) + m + 1 = X.length + (1 + pre.length + m + 1) by omega,
      haddr _ (by omega), sizeOf_take_succ hpt]; congr 1; omega
  · have := sizeOf_take_le p.dirs (1 + pre.length + m + 1)
    rw [sizeOf_take_succ hpt] at this
    show _ ≤ p.base + sizeOf p.dirs
    omega

/-! ## The linked program's directives (`unitChecks`, `Proof/Emit/EmitChecks.lean`) -/

/-- Every directive of the linked program is placeable. -/
def PiecesPlaceable (L : Link.Linked) : Prop := ∀ p ∈ L.pieces, ∀ d ∈ p.dirs, dirPlaceable d = true

theorem dirPlaceable_sized {d : Link.SDir} (h : dirPlaceable d = true) : ∀ i, d.directive = .instr i → 0 < d.size := by
  intro i hi
  simp only [dirPlaceable, hi, decide_eq_true_eq] at h
  exact h

theorem dirPlaceable_inert {d : Link.SDir} (h : dirPlaceable d = true) (hz : d.size = 0) :
    (∃ l, d.directive = .label l) ∨ ∃ b : ByteArray, d.directive = .byteArray b ∧ b.isEmpty = true := by
  unfold dirPlaceable at h
  split at h
  · next i hi => rw [hz] at h; simp at h
  · next l hl => exact .inl ⟨l, hl⟩
  · next b hb => rw [hz] at h; exact .inr ⟨b, hb, by simpa using h⟩
  · next n e hn => rw [hz] at h; simp at h

theorem PiecesPlaceable.instrSized {L : Link.Linked} (h : PiecesPlaceable L) :
    ∀ p ∈ L.pieces, ∀ d ∈ p.dirs, ∀ i, d.directive = .instr i → 0 < d.size :=
  fun p hp d hd => dirPlaceable_sized (h p hp d hd)

theorem PiecesPlaceable.zeroInert {L : Link.Linked} (h : PiecesPlaceable L) :
    ∀ p ∈ L.pieces, ∀ d ∈ p.dirs, d.size = 0 →
      (∃ l, d.directive = .label l) ∨ ∃ b : ByteArray, d.directive = .byteArray b ∧ b.isEmpty = true :=
  fun p hp d hd => dirPlaceable_inert (h p hp d hd)

/-! ## What the link does not give (yet) -/

/-- Every section of each object is placed (`Object.component` drops
sections without a base). `EmitCorrectStatement` asks for one base per
section (`basesCover_of`). -/
def BasesCover (objs : List Obj) (bases : List (List Nat)) : Prop :=
  ∀ (u : Nat) (o : Obj) (b : List Nat), objs[u]? = some o → bases[u]? = some b → o.sections.length ≤ b.length

theorem basesCover_of {objs : List Obj} {bases : List (List Nat)}
    (h : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length) :
    BasesCover objs bases :=
  fun u o b ho hb => Nat.le_of_eq (h u o b ho hb).symm

/-- **The facts about the link `placed_ctxOf` assumes.** Derived
elsewhere (lane E5): the guard's 16 bytes (`guard16_of`), the functions'
distinct labels (`funcLabelsDistinct_of`, from `BasesCover`), the directives'
sizes (`PiecesPlaceable`, `piecesPlaceable_of`), and every section placed
(`BasesCover`, from the statement's one base per section, lane E6). What
remains:

* `symsCovered` holds of the units' functions and defined objects (their
  labels are in our pieces, a common's in its storage piece or, preempted
  by a foreign definition, at the foreign object of its `F.objs` row,
  `declsFit` and `objsFit`) but not of every declared symbol: a declared
  function whose label is foreign data without a symbol definition, or
  lies at the end of the code, and a declared object whose foreign
  definition is smaller than the declaration (`Open.objsFit` checks this
  for the interface's `F.objs`, but `F` is any interface in
  `EmitCorrectStatement`). With `F` tied to the units, `objsFit` rejects
  a foreign object of size `0` declared with a positive size, so no
  further link check is needed for objects. -/
structure LinkGaps (os : List Opts) (ms : List Mx.Unit) (objs : List Obj) (bases : List (List Nat))
    (L : Link.Linked) (st : Link.Linked.Stack) (F : Open.Iface) : Prop where
  /-- Every byte of every symbol of the units (`Mx.symsOf`, with its
  size; a declared function counts one byte, a declared object its
  declared size) lies in the code, the guard and
  the stack, or the bytes the open process gives the units' objects
  (`Image.visible`). For the units' functions and objects this follows
  from the placement (their labels are in our pieces); for a declared
  foreign object it needs its `.size` in the symbol table to be at least
  one byte. -/
  symsCovered : ∀ (sym : C.Sym) (n b : Nat), (sym, n) ∈ Mx.symsOf ms → (Emit.layout L objs st F).symAddr sym = some b →
    ∀ x, b ≤ x → x < b + n →
      (L.toImage st).InCode x ∨ Open.InRanges (Open.image L st F).visible x ∨
        ((L.toImage st).guardLo ≤ x ∧ x < (L.toImage st).top)

theorem mem_layoutFrom : ∀ (ps : List Link.Piece) (pos : Nat) (c : Link.SDir), c ∈ Link.Linked.layoutFrom pos ps →
    (∃ p ∈ ps, c ∈ p.dirs) ∨ 0 < c.size ∧ ∃ n, c = Link.blank n
  | [], _, _, h => by simp [Link.Linked.layoutFrom] at h
  | q :: qs, pos, c, h => by
    simp only [Link.Linked.layoutFrom, List.mem_append] at h
    rcases h with (h | h) | h
    · split at h
      · simp only [List.mem_singleton] at h; subst h
        exact .inr ⟨by simp [Link.blank]; omega, _, rfl⟩
      · cases h
    · exact .inl ⟨q, List.mem_cons_self .., h⟩
    · rcases mem_layoutFrom qs q.hi c h with ⟨p, hp, hc⟩ | h
      · exact .inl ⟨p, List.mem_cons_of_mem _ hp, hc⟩
      · exact .inr h

theorem mem_exe {L : Link.Linked} {c : Link.SDir} (h : c ∈ L.exe.program) :
    (∃ p ∈ L.pieces, c ∈ p.dirs) ∨ 0 < c.size ∧ ∃ n, c = Link.blank n := by
  unfold Link.Linked.exe at h
  split at h
  · cases h
  · next p ps hps => rw [hps]; exact mem_layoutFrom _ _ c h

/-- **`ExeGood` of the linked image.** -/
theorem exeGood {L : Link.Linked}
    {st : Link.Linked.Stack} {s₀ : MachineState} (hld : Link.LinkLoaded L st s₀ prof) (hS : PiecesPlaceable L) :
    ExeGood (L.toImage st) where
  ov := by
    have := hld.loaded.extent
    dsimp only [Link.Linked.toImageAs] at this
    show (L.exe.program.map (·.size)).sum < 2 ^ 64
    have : ((L.toImage st).exe.program.map (·.size)).sum ≤ 2 ^ 47 := by omega
    exact Nat.lt_of_le_of_lt this (by decide)
  inert := by
    intro c hc hz
    rcases mem_exe hc with ⟨p, hp, hcp⟩ | ⟨hpos, -⟩
    · rcases hS.zeroInert p hp c hcp hz with ⟨l, hl⟩ | ⟨b, hb, he⟩ <;>
        intro s pp next jmp <;> rw [‹c.directive = _›] <;> simp [Directive.interp, *]
    · omega
  instrSized := by
    intro c hc i hi
    rcases mem_exe hc with ⟨p, hp, hcp⟩ | ⟨hpos, -⟩
    · exact hS.instrSized p hp c hcp i hi
    · exact hpos

theorem toNat_ofNat_lt {a : Nat} (h : a < 2 ^ 64) : (Int64.ofNat a).toBitVec.toNat = a := by
  simp [Nat.mod_eq_of_lt h]

/-- **`Placed.plain`**, for the link's placement. -/
theorem placedPlain {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked} {st : Link.Linked.Stack}
    {F : Open.Iface} {s₀ : MachineState}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length) (hL : LinkOut (compsOf objs bases foreign) L)
    (hld : Open.LinkLoaded L st F s₀ prof) (hg : LinkGaps os ms objs bases L st F) (hcov : BasesCover objs bases) (hS : PiecesPlaceable L) :
    let E := ctxOf os ms al objs L st F (placementOf L os ms al)
    ∀ (u : Nat) (un : Mx.Unit) (fi : Nat) (f : Mx.Func), E.P[u]? = some un → un.funcs[fi]? = some f →
      ∀ (m : Nat) (c : Kraken.Sized Directive), (sized (emitFunc (E.opts u) (E.fns u) fi f (E.al f)))[m]? = some c →
        ∀ i, c.directive = .instr i →
        InstrAt E.I.base (E.pl.entry u fi + m) i ∧
        Open.OurCode E.I (E.I.base.exe.addrOf (E.pl.entry u fi + m)) ∧
        ¬ Open.InRanges E.I.foreignCode (E.I.base.exe.addrOf (E.pl.entry u fi + m)).toBitVec.toNat := by
  intro E u un fi f hu hf m c hc i hi
  have hent : E.pl.entry u fi = entryOf L os ms al u fi := rfl
  rw [hent]
  have hu' : ms[u]? = some un := hu
  have hwf := hld.link.wf
  have hG : ExeGood (L.toImage st) := exeGood hld.link hS
  have h := entryOf_spec (funcAt_exists he hl hb hL hwf hcov hu' hf)
  obtain ⟨p, a, hp, hpf, hpk, hcp, hk, ha, ha', h1, h2⟩ := funcAt_dir h hu' hf hc
  have hz : 0 < c.size := hS.instrSized p hp c hcp i hi
  have hhi := wf_high hwf p hp
  obtain ⟨r, hr, hhull⟩ := text_hull hwf hp hpk
  have hat : (Int64.ofNat a).toBitVec.toNat = a := toNat_ofNat_lt (by omega)
  have hat' : (Int64.ofNat (a + c.size)).toBitVec.toNat = a + c.size := toNat_ofNat_lt (by omega)
  have hk' : (L.toImage st).exe.program[entryOf L os ms al u fi + m]? = some c := hk
  refine ⟨⟨⟨c, hk', hi, hz, r, hr, ?_, ?_⟩, r, hr, ?_⟩, ?_, ?_⟩
  · show r.1 ≤ (L.exe.addrOf _).toBitVec.toNat
    rw [ha, hat]; omega
  · show (L.exe.addrOf _).toBitVec.toNat + c.size ≤ r.2
    rw [ha, hat]; omega
  · show r.1 ≤ (L.exe.addrOf _).toBitVec.toNat ∧ (L.exe.addrOf _).toBitVec.toNat ≤
      (L.exe.addrOf _).toBitVec.toNat ∧ (L.exe.addrOf _).toBitVec.toNat ≤ r.2
    rw [ha, ha', hat, hat']; omega
  · refine ⟨(p.base, p.hi), ?_, ?_, ?_⟩
    · simp only [E, ctxOf, Open.image, Open.ourTextOf, List.mem_map, List.mem_filter, Bool.and_eq_true,
        Bool.not_eq_true', beq_iff_eq]
      exact ⟨p, ⟨hp, hpf, hpk⟩, rfl⟩
    · show p.base ≤ (L.exe.addrOf _).toBitVec.toNat
      rw [ha, hat]; omega
    · show (L.exe.addrOf _).toBitVec.toNat < p.hi
      rw [ha, hat]; omega
  · rintro ⟨r, hr, hr1, hr2⟩
    simp only [E, ctxOf, Open.image, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hr
    obtain ⟨q, ⟨hq, hqf, -⟩, rfl⟩ := hr
    have hx : (E.I.base.exe.addrOf (entryOf L os ms al u fi + m)).toBitVec.toNat = a := by
      show (L.exe.addrOf _).toBitVec.toNat = a
      rw [ha, hat]
    rw [hx] at hr1 hr2
    simp only at hr1 hr2
    rcases pairwise_total (wf_sorted hwf) hp hq with rfl | hpq | hqp
    · rw [hpf] at hqf; cases hqf
    · have : (_ : Nat) ≤ _ := hpq; omega
    · have : (_ : Nat) ≤ _ := hqp
      have : p.base ≤ p.hi := Nat.le_add_right _ _
      omega

/-! ## `Placed` -/

/-- **`CodePlaced`** for the link's placement. -/
theorem codePlaced_link {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked} {st : Link.Linked.Stack}
    {F : Open.Iface} {s₀ : MachineState}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length) (hL : LinkOut (compsOf objs bases foreign) L)
    (hld : Open.LinkLoaded L st F s₀ prof) (hg : LinkGaps os ms objs bases L st F) (hcov : BasesCover objs bases) (hS : PiecesPlaceable L) :
    CodePlaced (ctxOf os ms al objs L st F (placementOf L os ms al)) where
  good := exeGood hld.link hS
  func u un fi f hu hf :=
    placedAt_of_funcAt (st := st) (entryOf_spec (funcAt_exists he hl hb hL hld.link.wf hcov hu hf)) hu hf
  plain := placedPlain he hl hb hL hld hg hcov hS
  kinds u un fi f hu hf m c hc := by
    rw [sized_getElem?] at hc
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hc
    rcases ilCode_emitFunc _ _ fi f _ d (List.mem_of_getElem? hd) with ⟨i, rfl⟩ | ⟨l, rfl⟩
    · exact .inl ⟨i, rfl⟩
    · exact .inr rfl

/-- A label inside a placed function's code resolves to the index after it. -/
theorem funcAt_inner_label {L : Link.Linked} {os : List Opts} {ms : List Mx.Unit} (hwf : L.wfErrors = [])
    {u fi j : Nat} {un : Mx.Unit} {f : Mx.Func} (h : FuncAt L os ms al u fi j)
    (hu : ms[u]? = some un) (hf : un.funcs[fi]? = some f) {A C : Code} {lbl : Kraken.Label}
    (hsplit : emitFunc (optsOf os u) (fnsOf ms u) fi f (al f) = A ++ .label lbl :: C) :
    L.addr lbl = some (L.exe.addrOf (j + (A.length + 1))) := by
  obtain ⟨p, pre, post, X, Y, hp, -, -, hd, hXY, haddr, hj⟩ := funcAt_of h hu hf
  generalize hD : (⟨.label (startLabel (optsOf os u) .text), 0⟩ :: pre ++ sized A : List Link.SDir) = D
  have hd' : p.dirs = D ++ ⟨.label lbl, 0⟩ :: (sized C ++ post) := by
    rw [hd, hsplit, ← hD]; simp [sized, dirSize]
  have hDl : D.length = 1 + pre.length + A.length := by rw [← hD]; simp [sized_length]; omega
  rw [label_addr hwf hp hd', hj, show X.length + (1 + pre.length) + (A.length + 1) = X.length + (D.length + 1) by omega,
    haddr _ (by rw [hd']; simp), hd', take_succ_mid, sizeOf_append]
  simp [sizeOf]

/-- **`Placed`** for the link's placement. -/
theorem placed_link {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked} {st : Link.Linked.Stack}
    {F : Open.Iface} {s₀ : MachineState}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length) (hL : LinkOut (compsOf objs bases foreign) L)
    (hld : Open.LinkLoaded L st F s₀ prof) (hg : LinkGaps os ms objs bases L st F) (hcov : BasesCover objs bases) (hS : PiecesPlaceable L)
    (hal : ∀ m ∈ ms, ∀ f ∈ m.funcs, (al f).Valid f)
    (hvo : ∀ x, st.stackLo ≤ x → x < st.top → (Emit.layout L objs st F).volB x = false) :
    Placed (ctxOf os ms al objs L st F (placementOf L os ms al)) where
  toCodePlaced := codePlaced_link he hl hb hL hld hg hcov hS
  body u un fi f l b k hu hf hb' := placed_body k hu hf hb'
  cont u un fi f l b k i hu hf hb' hi := placed_cont hu hf hb' hi
  loops u un fi f l b k op w d x src hu hf hb' hk := by
    have hu' : ms[u]? = some un := hu
    obtain ⟨A, C, hsplit, hlen⟩ := emitFunc_loop (optsOf os u) (fnsOf ms u) fi f (al f) hb' hk
    have h := entryOf_spec (funcAt_exists he hl hb hL hld.link.wf hcov hu' hf)
    have hlab := funcAt_inner_label hld.link.wf h hu' hf hsplit
    show L.exe.labels.label? (loopEndLabel (optsOf os u) fi l k) = some (L.exe.addrOf
      ((placementOf L os ms al).body u fi l k + ((sctxOf (optsOf os u) (fnsOf ms u) fi f (al f)).ldV .rax src ++
        (sctxOf (optsOf os u) (fnsOf ms u) fi f (al f)).addr x ++
        loopCore op w (loopLabel (optsOf os u) fi l k) (loopEndLabel (optsOf os u) fi l k)).length))
    rw [L.addr_eq, hlab, placed_body k hu' hf hb', Nat.add_assoc, ← hlen]; rfl
  stackRW := stackRW_of hld.link
  topLe := Nat.le_of_lt hld.link.loaded.top
  sym := sym_of (s₀ := s₀) he hl
  valid u un f hu hf := hal un (List.mem_of_getElem? hu) f hf
  callsOk u un f hu hf lb hlb i hi := by
    obtain ⟨o, -, heo⟩ := objs_get os ms objs he hl u un hu
    have h := emit_unitChecks heo
    simp only [unitChecks, Bool.and_eq_true, List.all_eq_true] at h
    exact h.1.1.1.1.2 f hf lb hlb i hi
  retsOk u un f hu hf lb hlb := by
    obtain ⟨o, -, heo⟩ := objs_get os ms objs he hl u un hu
    have h := emit_unitChecks heo
    simp only [unitChecks, Bool.and_eq_true, List.all_eq_true] at h
    exact ((h.1.1.1.1.1.1 f hf).2 lb hlb).2
  volsOff := hvo
  noDyn u un hu := by
    obtain ⟨o, -, heo⟩ := objs_get os ms objs he hl u un hu
    exact emit_noDynForms heo

/-! ## `EnvAgree` -/

/-- **The guard covers the 16 bytes below the stack**: it is at least
`Open.guardMin` bytes (`Open.Boundary.guard`). -/
theorem guard16_of {L : Link.Linked} {st : Link.Linked.Stack} {F : Open.Iface} {s₀ : MachineState}
    (hld : Open.LinkLoaded L st F s₀ prof) : st.guardLo + 16 ≤ st.stackLo := by
  have := hld.boundary.guard
  simp only [Open.guardMin] at this
  show (Open.image L st F).base.guardLo + 16 ≤ (Open.image L st F).base.stackLo
  omega

/-- **`EnvAgree`** of the link. -/
theorem envAgree_link {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {L : Link.Linked} {st : Link.Linked.Stack} {F : Open.Iface} {pl : Placement}
    (hg : LinkGaps os ms objs bases L st F) (hguard : st.guardLo + 16 ≤ st.stackLo) :
    EnvAgree (ctxOf os ms al objs L st F pl) where
  stackLo := rfl
  top := rfl
  priv h x := by
    rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, ?_, ?_, h5⟩
    · rintro ⟨hx1, hx2⟩
      have := hguard
      exact h3 ⟨by show st.guardLo ≤ x; simp [ctxOf, Emit.layout, Bridge.FlatProfile.x86_64] at hx1; omega, hx2⟩
    · rintro ⟨sym, n, b, hm, hb, hx1, hx2⟩
      rcases hg.symsCovered sym n b hm hb x hx1 hx2 with h' | h' | h'
      · exact h2 h'
      · exact h4 h'
      · exact h3 h'
  envSlot := rfl
  flt := rfl
  noLoader := rfl

/-! ## Trampolines -/

theorem trampsCode_append (c : SCtx) : ∀ (n : Nat) (xs ys : List (IR.Label × Mx.Block)),
    trampsCode c n (xs ++ ys) = trampsCode c n xs ++ trampsCode c (n + 2 * xs.length) ys
  | n, [], ys => by simp [trampsCode]
  | n, x :: xs, ys => by
    simp only [List.cons_append, trampsCode, List.append_assoc, List.length_cons]
    rw [trampsCode_append c (n + 2) xs ys]
    congr 3; omega

/-- The trampoline of edge `i` of a `br`: inside the function's code. -/
theorem emitFunc_tramp (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) {l : IR.Label} {b : Mx.Block}
    (hb : f.block l = some b) {w : Bits} {cc : Mx.Cond} {x : Mx.VReg} {y : Mx.Opnd} {t fl : Mx.Edge}
    (ht : b.term = .br w cc x y t fl) {i : Nat} {e : Mx.Edge} (hie : i = 0 ∧ e = t ∨ i = 1 ∧ e = fl)
    (hne : e.args.isEmpty = false) :
    ∃ A B, emitFunc o fns fi f a =
      A ++ .label (trampLabel o fi (2 * (blocksBefore l f.blocks).length + i)) :: ((sctxOf o fns fi f a).edge e ++ B) := by
  obtain ⟨rest, hp⟩ := blocks_split l f.blocks b hb
  have htr : trampsCode (sctxOf o fns fi f a) 0 f.blocks = trampsCode (sctxOf o fns fi f a) 0 (blocksBefore l f.blocks) ++
      ((sctxOf o fns fi f a).term (2 * (blocksBefore l f.blocks).length) b.term).2 ++
      trampsCode (sctxOf o fns fi f a) (2 * (blocksBefore l f.blocks).length + 2) rest := by
    conv => lhs; rw [hp]
    rw [trampsCode_append]
    simp only [trampsCode, Nat.zero_add, List.append_assoc]
  generalize 2 * (blocksBefore l f.blocks).length = n at htr ⊢
  rw [emitFunc_eq, htr, ht]
  simp only [SCtx.term]
  rcases hie with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [hne, Bool.false_eq_true, ite_false, Nat.add_zero]
    exact ⟨entryLabels o fi f ++ prologue (sctxOf o fns fi f a).toFCtx f.params f.pflt ++
      jumpTo (blockLabel o fi f.entry) ++ blocksCode (sctxOf o fns fi f a) 0 f.blocks ++
      trampsCode (sctxOf o fns fi f a) 0 (blocksBefore l f.blocks), _, by simp only [List.append_assoc, List.cons_append]; rfl⟩
  · simp only [hne, Bool.false_eq_true, ite_false]
    exact ⟨entryLabels o fi f ++ prologue (sctxOf o fns fi f a).toFCtx f.params f.pflt ++
      jumpTo (blockLabel o fi f.entry) ++ blocksCode (sctxOf o fns fi f a) 0 f.blocks ++
      trampsCode (sctxOf o fns fi f a) 0 (blocksBefore l f.blocks) ++
      (if t.args.isEmpty then [] else .label (trampLabel o fi n) :: (sctxOf o fns fi f a).edge t), _,
      by simp only [List.append_assoc, List.cons_append]; rfl⟩

/-- **Code inside a placed function is placed and runnable.** -/
theorem placed_sub {E : ECtx} (hP : CodePlaced E) {u fi : Nat} {un : Mx.Unit} {f : Mx.Func}
    (hu : E.P[u]? = some un) (hf : un.funcs[fi]? = some f) {A C B : Code}
    (hsplit : emitFunc (E.opts u) (E.fns u) fi f (E.al f) = A ++ C ++ B) :
    PlacedAt E.I.base (E.pl.entry u fi + A.length) (sized C) ∧
      ∀ ctl, EnvForeign E.I ctl → ORunnable E.I ctl (E.pl.entry u fi + A.length) (sized C) := by
  have hpl := hP.func u un fi f hu hf
  have hidx : ∀ m, m < (sized C).length →
      (sized (emitFunc (E.opts u) (E.fns u) fi f (E.al f)))[A.length + m]? = (sized C)[m]? := by
    intro m hm
    rw [hsplit, sized_append, sized_append, List.getElem?_append_left (by simp [sized_length] at hm ⊢; omega),
      List.getElem?_append_right (by simp [sized_length]), sized_length, Nat.add_sub_cancel_left]
  refine ⟨fun m hm => ?_, fun ctl henv m c hm hc => ?_⟩
  · rw [Nat.add_assoc, hpl _ (by rw [sized_length, hsplit]; simp [sized_length] at hm ⊢; omega), hidx m hm]
  · have hc' := (hidx m hm).trans hc
    rcases hP.kinds u un fi f hu hf _ c hc' with ⟨i, hdc⟩ | hz
    · obtain ⟨hat, hext, hfor⟩ := hP.plain u un fi f hu hf _ c hc' i hdc
      rw [← Nat.add_assoc] at hat hext hfor
      refine .inl ⟨i, hdc, hat, hext, ?_⟩
      rintro ⟨sv, ra, ctl', rfl, hra⟩
      exact instr_ne_foreignRet hat hfor (henv sv ra ctl' rfl) hra
    · exact .inr hz

/-- **`TrampPlaced`** for the link's placement. -/
theorem trampPlaced {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked} {st : Link.Linked.Stack}
    {F : Open.Iface} {s₀ : MachineState}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length) (hL : LinkOut (compsOf objs bases foreign) L)
    (hld : Open.LinkLoaded L st F s₀ prof) (hg : LinkGaps os ms objs bases L st F) (hcov : BasesCover objs bases) (hS : PiecesPlaceable L) :
    TrampPlaced (ctxOf os ms al objs L st F (placementOf L os ms al)) := by
  intro u un fi f l b w cc x y t fl i e hu hf hbl ht hie hne
  have hP := codePlaced_link he hl hb hL hld hg hcov hS
  have hu' : ms[u]? = some un := hu
  obtain ⟨A, B, hsplit⟩ := emitFunc_tramp (optsOf os u) (fnsOf ms u) fi f (al f) hbl ht hie hne
  have h := entryOf_spec (funcAt_exists he hl hb hL hld.link.wf hcov hu' hf)
  have hlab := funcAt_inner_label hld.link.wf h hu' hf hsplit
  have hsplit' : emitFunc (optsOf os u) (fnsOf ms u) fi f (al f) =
      (A ++ [.label (trampLabel (optsOf os u) fi (2 * (blocksBefore l f.blocks).length + i))]) ++
        (sctxOf (optsOf os u) (fnsOf ms u) fi f (al f)).edge e ++ B := by
    rw [hsplit]; simp
  obtain ⟨hpl, hrun⟩ := placed_sub hP hu hf hsplit'
  simp only [List.length_append, List.length_singleton] at hpl hrun
  refine ⟨_, ?_, hpl, hrun⟩
  show L.exe.labels.label? _ = some (L.exe.addrOf _)
  rw [L.addr_eq]; exact hlab

/-! ## `placed_ctxOf` -/

/-- **The link places the emitted code**: under the premises of
`Emit.correct` and `LinkGaps`, the placement `placementOf L os ms al` meets
`Placed`, `TermInv.labels` (`LabelsPlaced`), `TrampPlaced`, the layout's
frames (`FramesPlaced`), the functions' labels (`FuncLabels`) and
`EnvAgree`. -/
theorem placed_ctxOf {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked} {st : Link.Linked.Stack}
    {F : Open.Iface} {s₀ : MachineState}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hok : ∀ m ∈ ms, m.Ok)
    (hl : os.length = ms.length) (hb : bases.length = objs.length) (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : LinkOut ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) L)
    (hld : Open.LinkLoaded L st F s₀ prof) (hg : LinkGaps os ms objs bases L st F) (hcov : BasesCover objs bases) (hS : PiecesPlaceable L)
    (hD : FuncLabelsDistinct os ms) (hal : ∀ m ∈ ms, ∀ f ∈ m.funcs, (al f).Valid f)
    (hvo : ∀ x, st.stackLo ≤ x → x < st.top → (Emit.layout L objs st F).volB x = false) :
    ∃ pl, Placed (ctxOf os ms al objs L st F pl) ∧ LabelsPlaced (ctxOf os ms al objs L st F pl) ∧
      TrampPlaced (ctxOf os ms al objs L st F pl) ∧ FramesPlaced (ctxOf os ms al objs L st F pl) ∧
      FuncLabels (ctxOf os ms al objs L st F pl) ∧ EnvAgree (ctxOf os ms al objs L st F pl) :=
  ⟨placementOf L os ms al, placed_link he hl hb hL hld hg hcov hS hal hvo, labelsPlaced he hl hb hL hld.link.wf hcov,
    trampPlaced he hl hb hL hld hg hcov hS, framesPlaced he hl hD,
    funcLabels he hl hb hL hld.link.wf hcov, envAgree_link hg (guard16_of hld)⟩

end VerifiedCC.Proof.Emit
