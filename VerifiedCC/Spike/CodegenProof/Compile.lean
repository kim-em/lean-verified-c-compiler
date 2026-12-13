/-
Copyright (c) 2026 Lean FRO, LLC.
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
(`Setup`). The same facts, with every exported function's label before an
instruction of its code and so at an address no stub has, and, given the
code range, at the address of the first instruction of its prologue, which
may be fetched, are the loader's `Boundary` of the image
(`boundary_of_compile`).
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

omit l in
/-- An exported function's label comes before an instruction of its code,
which comes before every stub. -/
theorem entry_before_stubs (hc : compile P ga = .ok out) {f : String} {fn : Func}
    (hf : P.funcs.lookup f = some fn) :
    ∃ (jf k : Nat) (i : Instr), out.code[jf]? = some (.label f) ∧ jf ≤ k ∧ out.code[k]? = some (.instr i) ∧
      ∀ g ∈ out.externs.map (·.1) ++ [envRet], ∃ j : Nat, k < j ∧ out.code[j]? = some (.label g) := by
  obtain ⟨codes, n', hmap, hcode, hext, -, -, -⟩ := compile_ok hc
  obtain ⟨hlen, hall⟩ := mapM_ok P.funcs 0 (codes, n') hmap
  obtain ⟨i, hi, hfi⟩ := lookup_index hf
  obtain ⟨n₁, n₂, b, hb, hfb⟩ := hall i hi
  simp only [hfi] at hfb
  obtain ⟨-, -, cp, cb, -, -, hbe⟩ := func_ok hfb
  have hic : i < codes.length := by simp only at hlen; omega
  simp only at hb hbe
  have hcb : codes[i] = b := by rw [List.getElem?_eq_getElem hic] at hb; exact Option.some.inj hb
  have hcs : codes = codes.take i ++ b :: codes.drop (i + 1) := by
    conv => lhs; rw [← List.take_append_drop i codes]
    rw [List.drop_eq_getElem_cons hic, hcb]
  obtain ⟨X, Y, hXY⟩ : ∃ X Y, b = [Kraken.Directive.label f] ++ X ++ [movRaxImm 0] ++ Y :=
    ⟨grow ((FrameInfo.of fn).overhead - 8) ++ zeroSlots (fctx ga (arityOf P) fn) ++ cp ++ cb,
      retSeq (fctx ga (arityOf P) fn), by rw [hbe]; simp only [List.append_assoc]⟩
  have hflat : codes.flatten = (codes.take i).flatten ++ b ++ (codes.drop (i + 1)).flatten := by
    conv => lhs; rw [hcs]
    simp
  have e : out.code = (codes.take i).flatten ++ [Kraken.Directive.label f] ++ X ++ [movRaxImm 0] ++
      (Y ++ (codes.drop (i + 1)).flatten ++ ((out.externs.map (·.1)).map
        fun l => [Kraken.Directive.label l, .byteArray ⟨#[0xCC]⟩]).flatten ++
          [.label envRet, .byteArray ⟨#[0xCC]⟩]) := by
    rw [hcode, ← hext, hflat, hXY]; simp
  have hlab := At.mid (prog := out.code) (X := (codes.take i).flatten) (b := [Kraken.Directive.label f])
    (Y := X ++ [movRaxImm 0] ++ (Y ++ (codes.drop (i + 1)).flatten ++ ((out.externs.map (·.1)).map
        fun l => [Kraken.Directive.label l, .byteArray ⟨#[0xCC]⟩]).flatten ++
          [.label envRet, .byteArray ⟨#[0xCC]⟩])) (by rw [e]; simp)
  have hmov := At.mid e (prog := out.code)
  have hblen : ((codes.take i).flatten ++ [Kraken.Directive.label f] ++ X).length < codes.flatten.length := by
    rw [hflat, hXY]; simp
  refine ⟨_, _, _, by simpa using hlab 0 (by simp), by simp, hmov 0 (by simp), fun g hg => ?_⟩
  rw [← hext] at hcode
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨s, t, hst⟩ := List.append_of_mem hg
    have e : out.code = (codes.flatten ++ (s.map fun l => [Kraken.Directive.label l, .byteArray ⟨#[0xCC]⟩]).flatten) ++
        [.label g, .byteArray ⟨#[0xCC]⟩] ++ ((t.map fun l => [Kraken.Directive.label l, .byteArray ⟨#[0xCC]⟩]).flatten ++
          [.label envRet, .byteArray ⟨#[0xCC]⟩]) := by
      rw [hcode, hst]; simp
    exact ⟨_, by simp only [List.length_append] at hblen ⊢ <;> omega, At.mid e 0 (by simp)⟩
  · rw [List.mem_singleton.mp hg]
    have := At.mid (prog := out.code) (X := codes.flatten ++ ((out.externs.map (·.1)).map
      fun l => [Kraken.Directive.label l, .byteArray ⟨#[0xCC]⟩]).flatten)
      (b := [.label envRet, .byteArray ⟨#[0xCC]⟩]) (Y := []) (by rw [hcode, List.append_nil])
    exact ⟨_, by simp only [List.length_append] at hblen ⊢ <;> omega, this 0 (by simp)⟩

/-- With the code laid out inside the image's code range, every directive
lies inside the code (`InCode`). -/
theorem inCode_of {I : Image}
    (hcode : I.codeLo ≤ l.start.toBitVec.toNat ∧ l.start.toBitVec.toNat + Kraken.Program.size out.code ≤ I.codeHi ∧
      I.codeHi < 2 ^ 64) {k : Nat} (hk : k < out.code.length) : InCode I out.code k := by
  obtain ⟨h1, h2, h3⟩ := hcode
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

omit l in
/-- Every external call of a compiled statement has at most six arguments
(`callSeq`). -/
theorem compiles_exts_le : ∀ {c : Ctx} {s : Stmt} {code : Code}, Compiles c s code → ∀ e ∈ stmtExts s, e.2 ≤ 6
  | c, .ext x f args, code, h, e, he => by
    simp only [stmtExts, List.mem_singleton] at he
    subst he; exact (callSeq_ok (compiles_ext h)).1
  | c, .seq s₁ s₂, code, h, e, he => by
    obtain ⟨c₁, c₂, h₁, h₂, -⟩ := compiles_seq h
    simp only [stmtExts, List.mem_append] at he
    exact he.elim (compiles_exts_le h₁ e) (compiles_exts_le h₂ e)
  | c, .ite e' s₁ s₂, code, h, e, he => by
    obtain ⟨-, -, -, c₁, c₂, -, h₁, h₂, -⟩ := compiles_ite h
    simp only [stmtExts, List.mem_append] at he
    exact he.elim (compiles_exts_le h₁ e) (compiles_exts_le h₂ e)
  | c, .loop e' b, code, h, e, he => by
    obtain ⟨-, -, -, cb, -, hb, -⟩ := compiles_loop h
    exact compiles_exts_le hb e he
  | c, .scope x sz b, code, h, e, he => by
    obtain ⟨-, -, -, cb, -, hb, -⟩ := compiles_scope h
    exact compiles_exts_le hb e he
  | _, .skip, _, _, _, he | _, .assign .., _, _, _, he | _, .ptrToInt .., _, _, _, he
  | _, .intToPtr .., _, _, _, he | _, .load .., _, _, _, he | _, .store .., _, _, _, he
  | _, .ptrAdd .., _, _, _, he | _, .ptrEq .., _, _, _, he | _, .addrOf .., _, _, _, he
  | _, .fop .., _, _, _, he | _, .call .., _, _, _, he | _, .ret .., _, _, _, he => by
    simp [stmtExts] at he

omit l in
/-- Every external of a compiled unit takes at most six arguments. -/
theorem externs_le (hc : compile P ga = .ok out) {g : String} {n : Nat} (h : (g, n) ∈ out.externs) : n ≤ 6 := by
  obtain ⟨codes, n', hmap, -, hext, -, -, -⟩ := compile_ok hc
  obtain ⟨-, hall⟩ := mapM_ok P.funcs 0 (codes, n') hmap
  rw [hext, List.mem_eraseDups] at h
  obtain ⟨_, hmem, he⟩ := List.mem_flatten.mp h
  obtain ⟨nf, hnf, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hnf
  obtain ⟨n₁, n₂, b, -, hfb⟩ := hall i hi
  obtain ⟨-, -, cp, cb, -, hcb, -⟩ := func_ok hfb
  exact compiles_exts_le hcb _ he

/-- **The boundary's addresses, for an image of a compiled unit**
(`Loaded.boundary`): every external and `envRet` has a stub of its own,
which holds no instruction, and every exported function's label precedes
an instruction of its code, which precedes every stub. The label of a
function is followed at once by the first instruction of its prologue
(`grow`), at the same address, which lies inside the code (`hcode`), so
the directives there may be fetched (twenty-first review). Every stub lies
inside the code (`Boundary.inCode`: a stub is a label and one byte of
the code; twenty-third review, which replaced the twenty-second's
`offStack`, derived now from `Loaded.codeSep` as `Loaded.offStack`); and
every external takes at most six arguments (`externs_le`; twenty-second
review). -/
theorem boundary_of_compile (hc : compile P ga = .ok out) {I : Image}
    (hexe : I.exe = out.code.toExecutable) (hext : ∀ g, I.extArity g = out.externs.lookup g)
    (hexp : ∀ f, I.exported f ↔ ∃ fn, P.funcs.lookup f = some fn ∧ fn.exported = true)
    (henv : I.envRet = envRet)
    (hcode : I.codeLo ≤ l.start.toBitVec.toNat ∧ l.start.toBitVec.toNat + Kraken.Program.size out.code ≤ I.codeHi ∧
      I.codeHi < 2 ^ 64) : Boundary I := by
  obtain ⟨codes, n', -, -, hext', -, -, hnames⟩ := compile_ok hc
  have hnd := exts_nodup hc
  have hmemx : ∀ g n, I.extArity g = some n → g ∈ out.externs.map (·.1) ++ [envRet] := fun g n h => by
    rw [hext] at h
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, mem_of_lookup h, rfl⟩)
  have hmeme : envRet ∈ out.externs.map (·.1) ++ [envRet] := List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨je, hje, hje1⟩ := stub_of_mem hc hmeme
  have haddr : ∀ {g j}, out.code[j]? = some (.label g) → I.addr g = some (out.code.toExecutable.addrOf j) :=
    fun h => by unfold Image.addr; rw [hexe]; exact label_at h
  have hint : ∀ pc, Intercepted I pc → ∃ g ∈ out.externs.map (·.1) ++ [envRet], I.addr g = some pc := by
    rintro pc (h | ⟨g, n, hg, h⟩)
    · rw [henv] at h; exact ⟨_, hmeme, h⟩
    · exact ⟨g, hmemx g n hg, h⟩
  refine ⟨fun pc hpc d hd i hi => ?_, fun pc hpc => ?_, fun g n hg => ?_, fun g g' n n' pc hg hg' h h' => ?_, fun g n pc hg h he => ?_,
    fun f pc hf h hi => ?_, fun g n hg => ?_, fun f _ => ⟨_, by rw [henv]; exact haddr hje⟩, fun f hf => ?_⟩
  · obtain ⟨g, hg, hgpc⟩ := hint pc hpc
    obtain ⟨j, hj, hj1⟩ := stub_of_mem hc hg
    rw [hexe] at hd
    obtain ⟨k, rfl, hk⟩ := Kraken.Program.mem_directivesAtAddress out.code hd
    have hki : out.code[k.1]? = some (.instr i) := by rw [List.getElem?_eq_getElem k.2]; exact congrArg some hi
    rw [haddr hj, ← hk] at hgpc
    refine addr_stub_ne hj hj1 (fun e => ?_) (fun e => ?_) (Or.inr (size_pos hki)) k.2 (Option.some.inj hgpc).symm
    · rw [e, hj] at hki; cases hki
    · rw [e, hj1] at hki; cases hki
  · obtain ⟨g, hg, hgpc⟩ := hint pc hpc
    obtain ⟨j, hj, hj1⟩ := stub_of_mem hc hg
    rw [haddr hj, ← label_pc hj] at hgpc
    have hin' := inCode_of hcode (lt_length hj1)
    unfold InCode at hin'
    rw [Option.some.inj hgpc] at hin'
    have hsz := size_stub hj1
    omega
  · rw [hext] at hg
    exact externs_le hc (mem_of_lookup hg)
  · obtain ⟨j, hj, hj1⟩ := stub_of_mem hc (hmemx g n hg)
    obtain ⟨j', hj', hj1'⟩ := stub_of_mem hc (hmemx g' n' hg')
    rw [haddr hj] at h; rw [haddr hj'] at h'
    exact stub_eq hj hj1 hj' hj1' (Option.some.inj (h.trans h'.symm))
  · obtain ⟨j, hj, hj1⟩ := stub_of_mem hc (hmemx g n hg)
    rw [haddr hj] at h; rw [henv, haddr hje] at he
    have hge := stub_eq hj hj1 hje hje1 (Option.some.inj (h.trans he.symm))
    rw [hext] at hg
    have hmem : g ∈ out.externs.map (·.1) := List.mem_map.mpr ⟨_, mem_of_lookup hg, rfl⟩
    rw [← hext'] at hnames
    exact (List.nodup_append.mp hnames).2.2 g (List.mem_append_right _ hmem) envRet (List.mem_singleton_self _) hge
  · obtain ⟨fn, hfn, -⟩ := (hexp f).mp hf
    obtain ⟨jf, k, i, hjf, hle, hk, hst⟩ := entry_before_stubs hc hfn
    obtain ⟨g, hg, hgpc⟩ := hint pc hi
    obtain ⟨j, hkj, hj⟩ := hst g hg
    rw [haddr hjf] at h; rw [haddr hj] at hgpc
    have heq : (Kraken.Program.toExecutable out.code).sizeBefore jf =
        (Kraken.Program.toExecutable out.code).sizeBefore j :=
      Kraken.Program.sizeBefore_eq_of_addrOf_eq out.code (Option.some.inj (h.trans hgpc.symm))
    have h1 : (Kraken.Program.toExecutable out.code).sizeBefore jf ≤
        (Kraken.Program.toExecutable out.code).sizeBefore k :=
      (Kraken.Program.toExecutable out.code).sizeBefore_mono hle
    have h2 : (Kraken.Program.toExecutable out.code).sizeBefore k <
        (Kraken.Program.toExecutable out.code).sizeBefore j :=
      sizeBefore_lt_of_lt hkj (size_pos hk) (lt_length hk)
    omega
  · obtain ⟨j, hj, -⟩ := stub_of_mem hc (hmemx g n hg)
    exact ⟨_, haddr hj⟩
  · obtain ⟨fn, hfn, -⟩ := (hexp f).mp hf
    obtain ⟨j, hlab, -, -, cp, -, -, hpro, -⟩ := funcAt_of hc { stackLo := 0, globalAddr := ga, overhead := out.frame }
      rfl hfn
    have hi := hpro 0 (by simp [grow])
    simp only [Nat.add_zero, List.append_assoc, grow, List.cons_append, List.getElem_cons_zero] at hi
    refine ⟨_, haddr hlab, ?_⟩
    rw [← label_pc hlab]
    exact fetch_at hexe hi (size_pos hi) (inCode_of hcode (lt_length hi))

omit l in
/-- **The executable's extent, for an image of a compiled unit**
(`Loaded.extent`; twenty-fourth review): the image's executable is the
unit's code laid out from `l.start`, whose directives' sizes sum to
`Program.size`, so the code range `hcode` that `compile_correct` takes is
the whole extent. -/
theorem extent_of_compile {prog : Program} [l : WellFormedLayout prog] {I : Image}
    (hexe : I.exe = prog.toExecutable)
    (hcode : I.codeLo ≤ l.start.toBitVec.toNat ∧ l.start.toBitVec.toNat + Kraken.Program.size prog ≤ I.codeHi) :
    I.codeLo ≤ I.exe.startAddr.toBitVec.toNat ∧
      I.exe.startAddr.toBitVec.toNat + (I.exe.program.map (·.size)).sum ≤ I.codeHi := by
  rw [hexe, Kraken.Program.map_size_toExecutable_eq]
  exact hcode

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
  · exact inCode_of hcode hk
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
