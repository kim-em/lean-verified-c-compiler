/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Sim

/-!
# Codegen proof: the static facts of a compiled unit

From `compile P globalAddr = .ok out`, a layout of `out.code`, and an image
of it whose externals, exported functions and environment return label
are those of the unit: every function's code sits at its label, every
external and `envRet` has a stub of its own (a label followed by one
byte), so the stubs have distinct addresses that hold no instruction
(`Setup`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

/-! ### Lists -/

theorem length_eraseDups_le {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.length ≤ l.length
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    have := length_eraseDups_le (as.filter fun b => !b == a)
    have := List.length_filter_le (fun b => !b == a) as
    simp only [List.length_cons]; omega
termination_by l => l.length
decreasing_by simp only [List.length_cons]; have := List.length_filter_le (fun b => !b == a) as; omega

theorem nodup_of_eraseDups {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α), l.eraseDups.length = l.length → l.Nodup
  | [] => fun _ => List.nodup_nil
  | a :: as => fun h => by
    rw [List.eraseDups_cons] at h
    simp only [List.length_cons] at h
    have h1 := length_eraseDups_le (as.filter fun b => !b == a)
    have h2 := List.length_filter_le (fun b => !b == a) as
    have hf : (as.filter fun b => !b == a).length = as.length := by omega
    have hall := List.length_filter_eq_length_iff.mp hf
    have heq : as.filter (fun b => !b == a) = as := List.filter_eq_self.mpr hall
    have ih := nodup_of_eraseDups (as.filter fun b => !b == a) (by omega)
    rw [heq] at ih
    refine List.nodup_cons.mpr ⟨fun ha => ?_, ih⟩
    have := hall a ha; simp at this
termination_by l => l.length
decreasing_by simp only [List.length_cons]; have := List.length_filter_le (fun b => !b == a) as; omega

theorem lookup_of_mem {β : Type} : ∀ {l : List (String × β)}, (l.map (·.1)).Nodup → ∀ {g : String} {n : β},
    (g, n) ∈ l → l.lookup g = some n
  | [], _, _, _, h => by cases h
  | (a, b) :: l, hnd, g, n, h => by
    have hnd' := List.nodup_cons.mp hnd
    rw [List.lookup_cons]
    rcases List.mem_cons.mp h with h | h
    · cases h; simp
    · have hga : g ≠ a := fun e => hnd'.1 (e ▸ List.mem_map.mpr ⟨_, h, rfl⟩)
      have : (g == a) = false := by simpa using hga
      rw [this]; exact lookup_of_mem hnd'.2 h

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {b : β}
    (h : l.lookup k = some b) : (k, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h; simp

theorem lookup_index {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {b : β}
    (h : l.lookup k = some b) : ∃ i, ∃ hi : i < l.length, l[i] = (k, b) := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  exact ⟨l₁.length, by simp, by simp⟩

theorem At.mid {prog : Program} {X b Y : List Directive} (h : prog = X ++ b ++ Y) : At prog X.length b := by
  intro i hi; subst h
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

/-! ### The compiler's output -/

theorem compile_ok {P : Prog} {ga : String → Option Nat} {out : Output} (hc : compile P ga = .ok out) :
    ∃ codes n', (P.funcs.mapM fun (nf : String × Func) => func ga (arityOf P) nf.1 nf.2) 0 = .ok (codes, n') ∧
      out.code = codes.flatten ++ ((((P.funcs.map fun (nf : String × Func) => stmtExts nf.2.body).flatten.eraseDups).map
        (·.1)).map fun l => [Kraken.Directive.label l, .byteArray ⟨#[0xCC]⟩]).flatten ++
          [.label envRet, .byteArray ⟨#[0xCC]⟩] ∧
      out.externs = (P.funcs.map fun (nf : String × Func) => stmtExts nf.2.body).flatten.eraseDups ∧
      (∀ f, out.frame f = match P.funcs.lookup f with | some fn => (FrameInfo.of fn).overhead | none => 0) ∧
      ((((P.funcs.map fun (nf : String × Func) => stmtExts nf.2.body).flatten.eraseDups).map (·.1)).eraseDups.length =
        ((P.funcs.map fun (nf : String × Func) => stmtExts nf.2.body).flatten.eraseDups).length) ∧
      (P.funcs.map (·.1) ++ (((P.funcs.map fun (nf : String × Func) => stmtExts nf.2.body).flatten.eraseDups).map
        (·.1)) ++ [envRet]).Nodup := by
  unfold compile at hc
  simp only [bind, Except.bind, pure, Except.pure, StateT.run] at hc
  split at hc
  · cases hc
  rename_i h1
  split at hc
  · cases hc
  rename_i h2
  split at hc
  · cases hc
  split at hc
  · cases hc
  rename_i r hr
  cases hc
  exact ⟨r.1, r.2, hr, rfl, rfl, fun f => rfl, by simpa using h1, by simpa using h2⟩

/-! ### Stubs and addresses -/

section
variable {prog : Program} [l : WellFormedLayout prog]

theorem size_stub {j : Nat} (h : prog[j]? = some (.byteArray ⟨#[0xCC]⟩)) : l.size j = 1 := by
  simp only [Kraken.Layout.size, h]; rfl

/-- A position other than a stub's label and byte has a different address. -/
theorem addr_stub_ne {j k : Nat} {g : String} (hj : prog[j]? = some (.label g))
    (hj1 : prog[j + 1]? = some (.byteArray ⟨#[0xCC]⟩)) (hk : k ≠ j) (hk1 : k ≠ j + 1)
    (hks : j < k ∨ 0 < l.size k) (hkl : k < prog.length) :
    prog.toExecutable.addrOf k ≠ prog.toExecutable.addrOf j := by
  rcases Nat.lt_or_gt_of_ne hk with h | h
  · rcases hks with h' | h'
    · omega
    · exact addrOf_lt_ne h h' hkl
  · rw [← label_pc hj]
    exact (addrOf_lt_ne (by omega) (by rw [size_stub hj1]; omega) (lt_length hj1)).symm

/-- Two stubs with the same address have the same label. -/
theorem stub_eq {j j' : Nat} {g g' : String} (hj : prog[j]? = some (.label g))
    (hj1 : prog[j + 1]? = some (.byteArray ⟨#[0xCC]⟩)) (hj' : prog[j']? = some (.label g'))
    (hj1' : prog[j' + 1]? = some (.byteArray ⟨#[0xCC]⟩))
    (h : prog.toExecutable.addrOf j = prog.toExecutable.addrOf j') : g = g' := by
  rcases Nat.lt_trichotomy j j' with hlt | rfl | hlt
  · have hne : j' ≠ j + 1 := fun e => by rw [e, hj1] at hj'; cases hj'
    exact absurd h.symm (addr_stub_ne hj hj1 (by omega) hne (Or.inl hlt) (lt_length hj'))
  · rw [hj] at hj'; cases hj'; rfl
  · have hne : j ≠ j' + 1 := fun e => by rw [e, hj1'] at hj; cases hj
    exact absurd h (addr_stub_ne hj' hj1' (by omega) hne (Or.inl hlt) (lt_length hj))

theorem toNat_addrOf {k : Nat} (h : l.start.toBitVec.toNat + Kraken.Program.size prog < 2 ^ 64) :
    (prog.toExecutable.addrOf k).toBitVec.toNat = l.start.toBitVec.toNat + prog.toExecutable.sizeBefore k := by
  have hle := prog.toExecutable.sizeBefore_le k
  rw [Kraken.Program.map_size_toExecutable_eq] at hle
  show (l.start + Int64.ofNat _).toBitVec.toNat = _
  rw [Int64.toBitVec_add, BitVec.toNat_add, Int64.toBitVec_ofNat', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := prog.toExecutable.sizeBefore k) (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

end

/-! ### The static facts -/

section
variable {P : Prog} {ga : String → Option Nat} {out : Output} [l : WellFormedLayout out.code]

omit l in
theorem stub_of_mem (hc : compile P ga = .ok out) {g : String}
    (hg : g ∈ out.externs.map (·.1) ++ [envRet]) :
    ∃ j, out.code[j]? = some (.label g) ∧ out.code[j + 1]? = some (.byteArray ⟨#[0xCC]⟩) := by
  obtain ⟨codes, n', -, hcode, hext, -, -, -⟩ := compile_ok hc
  rw [← hext] at hcode
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨s, t, hst⟩ := List.append_of_mem hg
    have e : out.code = (codes.flatten ++ (s.map fun l => [Kraken.Directive.label l, .byteArray ⟨#[0xCC]⟩]).flatten) ++
        [.label g, .byteArray ⟨#[0xCC]⟩] ++ ((t.map fun l => [Kraken.Directive.label l, .byteArray ⟨#[0xCC]⟩]).flatten ++
          [.label envRet, .byteArray ⟨#[0xCC]⟩]) := by
      rw [hcode, hst]; simp
    have := At.mid e
    exact ⟨_, this 0 (by simp), this 1 (by simp)⟩
  · rw [List.mem_singleton.mp hg]
    have := At.mid (prog := out.code) (X := codes.flatten ++ ((out.externs.map (·.1)).map
      fun l => [Kraken.Directive.label l, .byteArray ⟨#[0xCC]⟩]).flatten)
      (b := [.label envRet, .byteArray ⟨#[0xCC]⟩]) (Y := []) (by rw [hcode, List.append_nil])
    exact ⟨_, this 0 (by simp), this 1 (by simp)⟩

omit l in
theorem exts_nodup (hc : compile P ga = .ok out) : (out.externs.map (·.1)).Nodup := by
  obtain ⟨codes, n', -, -, hext, -, hlen, -⟩ := compile_ok hc
  rw [hext]
  exact nodup_of_eraseDups _ (by rw [hlen, List.length_map])

omit l in
theorem funcAt_of (hc : compile P ga = .ok out) (L : Flat.Layout) (hga : L.globalAddr = ga) {f : String} {fn : Func}
    (hf : P.funcs.lookup f = some fn) : ∃ j, FuncAt P L out.code out.externs f fn j := by
  obtain ⟨codes, n', hmap, hcode, hext, -, -, -⟩ := compile_ok hc
  obtain ⟨hlen, hall⟩ := mapM_ok P.funcs 0 (codes, n') hmap
  obtain ⟨i, hi, hfi⟩ := lookup_index hf
  obtain ⟨n₁, n₂, b, hb, hfb⟩ := hall i hi
  simp only [hfi] at hfb
  obtain ⟨hovg, hp6, cp, cb, hcp, hcb, hbe⟩ := func_ok hfb
  have hic : i < codes.length := by simp only at hlen; omega
  simp only at hb hbe
  have hcb : codes[i] = b := by rw [List.getElem?_eq_getElem hic] at hb; exact Option.some.inj hb
  have hcs : codes = codes.take i ++ b :: codes.drop (i + 1) := by
    conv => lhs; rw [← List.take_append_drop i codes]
    rw [List.drop_eq_getElem_cons hic, hcb]
  have e : out.code = (codes.take i).flatten ++ b ++ ((codes.drop (i + 1)).flatten ++
      ((out.externs.map (·.1)).map fun l => [Kraken.Directive.label l, .byteArray ⟨#[0xCC]⟩]).flatten ++
        [.label envRet, .byteArray ⟨#[0xCC]⟩]) := by
    rw [hcode, ← hext]
    conv => lhs; rw [hcs]
    simp
  have hat := At.mid e
  rw [hbe] at hat
  generalize (codes.take i).flatten.length = j at hat
  subst hga
  have hre : [Kraken.Directive.label f] ++ grow ((FrameInfo.of fn).overhead - 8) ++
      zeroSlots (fctx L.globalAddr (arityOf P) fn) ++ cp ++ cb ++ [movRaxImm 0] ++
        retSeq (fctx L.globalAddr (arityOf P) fn) =
      Kraken.Directive.label f :: ((grow ((FrameInfo.of fn).overhead - 8) ++
        zeroSlots (fctx L.globalAddr (arityOf P) fn) ++ cp) ++
          (cb ++ (movRaxImm 0 :: retSeq (fctx L.globalAddr (arityOf P) fn)))) := by simp
  rw [hre] at hat
  obtain ⟨hlab, hat⟩ := At.cons.mp hat
  obtain ⟨hpro, hat⟩ := At.append.mp hat
  obtain ⟨hbody, hepi⟩ := At.append.mp hat
  refine ⟨j, hlab, hovg, hp6, cp, _, hcp, hpro, ⟨cb, hcb, hbody, rfl, Nat.lt_succ_self _, fun e he => ?_⟩, hepi⟩
  rw [hext, List.mem_eraseDups]
  exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨(f, fn), mem_of_lookup hf, rfl⟩, he⟩

/-- The static facts, for an image of a compiled unit. -/
theorem setup_of_compile (hc : compile P ga = .ok out) {I : Image} {L : Flat.Layout}
    (hexe : I.exe = out.code.toExecutable) (hext : ∀ g, I.extArity g = out.externs.lookup g)
    (hexp : ∀ f, I.exported f ↔ ∃ fn, P.funcs.lookup f = some fn ∧ fn.exported = true)
    (henv : I.envRet = envRet)
    (hcode : I.codeLo ≤ l.start.toBitVec.toNat ∧ l.start.toBitVec.toNat + Kraken.Program.size out.code ≤ I.codeHi ∧
      I.codeHi < 2 ^ 64)
    (hguard : I.guardLo + guardSize ≤ I.stackLo) (htop : I.top < 2 ^ 64)
    (hov : ∀ f, L.overhead f = out.frame f) (hsl : L.stackLo = I.stackLo) (hga : L.globalAddr = ga) :
    ∃ eret, Setup P L I out.code out.externs eret := by
  obtain ⟨codes, n', -, -, hext', hframe, -, hnames⟩ := compile_ok hc
  have hnd := exts_nodup hc
  have hstub : ∀ g n, I.extArity g = some n → ∃ j, out.code[j]? = some (.label g) ∧
      out.code[j + 1]? = some (.byteArray ⟨#[0xCC]⟩) := fun g n h => by
    rw [hext] at h
    exact stub_of_mem hc (List.mem_append_left _ (List.mem_map.mpr ⟨_, mem_of_lookup h, rfl⟩))
  obtain ⟨je, hje, hje1⟩ := stub_of_mem hc (g := envRet) (List.mem_append_right _ (List.mem_singleton_self _))
  have haddr : ∀ {g j}, out.code[j]? = some (.label g) → I.addr g = some (out.code.toExecutable.addrOf j) :=
    fun h => by unfold Image.addr; rw [hexe]; exact label_at h
  have hint : ∀ pc, Intercepted I pc → ∃ g j, out.code[j]? = some (.label g) ∧
      out.code[j + 1]? = some (.byteArray ⟨#[0xCC]⟩) ∧ pc = out.code.toExecutable.addrOf j := by
    rintro pc (h | ⟨g, n, hg, h⟩)
    · rw [henv, haddr hje] at h; exact ⟨_, _, hje, hje1, (Option.some.inj h).symm⟩
    · obtain ⟨j, hj, hj1⟩ := hstub g n hg
      rw [haddr hj] at h; exact ⟨_, _, hj, hj1, (Option.some.inj h).symm⟩
  refine ⟨out.code.toExecutable.addrOf je, ⟨hexe, fun k hk => ?_, fun k hk => ?_, fun k i hk hi => ?_⟩, hsl, hguard, htop,
    fun f fn hf => by rw [hov, hframe, hf], fun f fn hf => funcAt_of hc L hga hf,
    fun g n h => by rw [hext]; exact lookup_of_mem hnd h, fun g n h => (hstub g n h).elim fun j hj => ⟨j, hj.1⟩,
    fun g g' n n' hg hg' h => ?_, by rw [henv]; exact haddr hje, fun g n hg h => ?_, hexp⟩
  · obtain ⟨h1, h2, h3⟩ := hcode
    have hlt : l.start.toBitVec.toNat + Kraken.Program.size out.code < 2 ^ 64 := by omega
    have hle := out.code.toExecutable.sizeBefore_le (k + 1)
    rw [Kraken.Program.map_size_toExecutable_eq] at hle
    have hsucc := out.code.toExecutable.sizeBefore_succ (n := k)
      (c := {directive := out.code[k], size := l.size k}) (by simp [Kraken.Layout.apply_getElem?, hk])
    dsimp only at hsucc
    show I.codeLo ≤ (out.code.toExecutable.addrOf k).toBitVec.toNat ∧
      (out.code.toExecutable.addrOf k).toBitVec.toNat + l.size k ≤ I.codeHi
    rw [toNat_addrOf hlt]
    omega
  · obtain ⟨h1, h2, h3⟩ := hcode
    have hlt : l.start.toBitVec.toNat + Kraken.Program.size out.code < 2 ^ 64 := by omega
    have hle := out.code.toExecutable.sizeBefore_le (k + 1)
    rw [Kraken.Program.map_size_toExecutable_eq] at hle
    have hmono := out.code.toExecutable.sizeBefore_mono (j := k) (k := k + 1) (by omega)
    show I.codeLo ≤ (out.code.toExecutable.addrOf k).toBitVec.toNat ∧
      (out.code.toExecutable.addrOf k).toBitVec.toNat ≤
        (out.code.toExecutable.addrOf k + Int64.ofNat (l.size k)).toBitVec.toNat ∧
      (out.code.toExecutable.addrOf k + Int64.ofNat (l.size k)).toBitVec.toNat ≤ I.codeHi
    rw [next_pc (List.getElem?_eq_getElem hk), toNat_addrOf hlt, toNat_addrOf hlt]
    omega
  · obtain ⟨g, j, hj, hj1, hpc⟩ := hint _ hi
    refine addr_stub_ne hj hj1 (fun e => ?_) (fun e => ?_) (Or.inr (size_pos hk)) (lt_length hk) hpc
    · rw [e, hj] at hk; cases hk
    · rw [e, hj1] at hk; cases hk
  · obtain ⟨j, hj, hj1⟩ := hstub g n hg
    obtain ⟨j', hj', hj1'⟩ := hstub g' n' hg'
    rw [haddr hj, haddr hj'] at h
    exact stub_eq hj hj1 hj' hj1' (Option.some.inj h)
  · obtain ⟨j, hj, hj1⟩ := hstub g n hg
    rw [haddr hj] at h
    have hge := stub_eq hj hj1 hje hje1 (Option.some.inj h)
    rw [hext] at hg
    have hmem : g ∈ out.externs.map (·.1) := List.mem_map.mpr ⟨_, mem_of_lookup hg, rfl⟩
    rw [← hext'] at hnames
    have := (List.nodup_append.mp hnames).2.2 g (List.mem_append_right _ hmem) envRet (List.mem_singleton_self _)
    exact this hge

end

end VerifiedCC.Spike.CodegenProof
