/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Frames

/-!
# Jumps into a statement keep the progress invariant

The path `seek` finds to a jump's target inside a statement satisfying
`GoodS` is good (`PathGood`, `seek_good`): its frames are those of the
statement's parts, its blocks' objects fresh and typed, and its target
`GoodS` in the scope of those blocks. Entering it (`Enter`) gives a
continuation satisfying `GoodK` (`enter_good`), and its blocks' objects
can be placed when the activation's can (`pathGood_sized`).

Owner: lane B.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep

variable {L : Linked} {P : Program} {a : Act} {fl : Bool} {vo : Bool} {va : Bool} {am : Bool}
variable {mem : Bool} {bf : Bool}

/-- The frames of a path into a statement of the activation `a` with
the names `B` in scope, and its target. -/
def PathGoodAt (F : Flags) (P : Program) (a : Act) : List String → List PathFrame → Stmt → (bf : Bool := false) → Prop
  | B, [], t, bf => GoodSAt F P a B t bf
  | B, .seq rest :: fs, t, bf => (∀ s ∈ rest, GoodSAt F P a B s bf) ∧ PathGoodAt F P a B fs t bf
  | B, .block xs :: fs, t, bf => (xs.Nodup ∧ ∀ x ∈ xs, x ∉ B) ∧ (∀ x ∈ xs, ((ctxOf P a).varTy x).isSome) ∧
      PathGoodAt F P a (xs ++ B) fs t bf
  | B, .loopWhile c b :: fs, t, bf => GoodSAt F P a B (.while c b) bf ∧ PathGoodAt F P a B fs t bf
  | B, .loopDo b c :: fs, t, bf => GoodSAt F P a B (.doWhile b c) bf ∧ PathGoodAt F P a B fs t bf
  | B, .loopFor c st b i :: fs, t, bf => GoodSAt F P a B (.for c st b i) bf ∧ PathGoodAt F P a B fs t bf
  | B, .endSwitch :: fs, t, bf => PathGoodAt F P a B fs t bf

/-- `PathGoodAt` without the floats slice. -/
abbrev PathGood := PathGoodAt {}

theorem PathGoodAt.congr {a' : Act} (hb : a'.body = a.body) (hf : a'.fn = a.fn) :
    ∀ {B : List String} {fs : List PathFrame} {t : Stmt}, PathGoodAt ⟨fl, vo, va, am, mem⟩ P a B fs t bf → PathGoodAt ⟨fl, vo, va, am, mem⟩ P a' B fs t bf
  | _, [], _, h => GoodSAt.congr hb hf h
  | _, .seq _ :: fs, _, h => ⟨fun s hs => (h.1 s hs).congr hb hf, PathGoodAt.congr hb hf (fs := fs) h.2⟩
  | _, .block _ :: fs, _, h =>
    ⟨h.1, by unfold ctxOf at *; rw [hb]; exact h.2.1, PathGoodAt.congr hb hf (fs := fs) h.2.2⟩
  | _, .loopWhile .. :: fs, _, h | _, .loopDo .. :: fs, _, h | _, .loopFor .. :: fs, _, h =>
    ⟨h.1.congr hb hf, PathGoodAt.congr hb hf (fs := fs) h.2⟩
  | _, .endSwitch :: fs, _, h => PathGoodAt.congr hb hf (fs := fs) h

mutual
/-- The path to a jump's target inside a statement satisfying `GoodS`. -/
theorem seek_good : ∀ {J : JumpTo} {B : List String} (s : Stmt) {fs : List PathFrame} {t : Stmt},
    GoodSAt ⟨fl, vo, va, am, mem⟩ P a B s bf → seek J s = some (fs, t) → PathGoodAt ⟨fl, vo, va, am, mem⟩ P a B fs t bf
  | _, _, .label _ s, _, _, hg, h => by
    simp only [seek] at h
    split at h
    · cases h; exact hg
    · exact seek_good s (hg.label (lo := 0) (hi := 0) (.inr (.inr rfl))) h
  | _, _, .case lo hi s, _, _, hg, h => by
    simp only [seek] at h
    split at h
    · cases h; exact hg
    · exact seek_good s (hg.label (l := "") (.inl rfl)) h
  | _, _, .default s, _, _, hg, h => by
    simp only [seek] at h
    split at h
    · cases h; exact hg
    · exact seek_good s (hg.label (lo := 0) (hi := 0) (l := "") (.inr (.inl rfl))) h
  | _, _, .block xs ⟨ss⟩, _, _, hg, h => by
    simp only [seek, seekArr, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    cases he
    obtain ⟨hfr, hty, hbody⟩ := hg.block
    exact ⟨⟨hg.block_nodup, hfr⟩, hty, seekList_good ss hbody h'⟩
  | J, _, .ite _ t e, _, _, hg, h => by
    simp only [seek] at h
    cases ht : seek J t with
    | some p => rw [ht] at h; cases h; exact seek_good t hg.ite.2.1 ht
    | none => rw [ht] at h; exact seek_good e hg.ite.2.2 h
  | _, _, .while _ b, _, _, hg, h => by
    simp only [seek, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    cases he
    exact ⟨hg, seek_good b hg.while.2 h'⟩
  | _, _, .doWhile b _, _, _, hg, h => by
    simp only [seek, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    cases he
    exact ⟨hg, seek_good b hg.doWhile.2 h'⟩
  | _, _, .for _ _ b _, _, _, hg, h => by
    simp only [seek, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    cases he
    exact ⟨hg, seek_good b hg.for.2.2 h'⟩
  | _, _, .switch _ b, _, _, hg, h => by
    simp only [seek] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨fs', t'⟩, h', he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact (seek_good b hg.switch.2 h' : PathGoodAt ⟨fl, vo, va, am, mem⟩ P a _ fs' t' bf)
    · cases h
  | _, _, .expr _, _, _, _, h | _, _, .init _ _, _, _, _, h | _, _, .goto _, _, _, _, h | _, _, .break, _, _, _, h
  | _, _, .continue, _, _, _, h | _, _, .ret _, _, _, _, h | _, _, .null, _, _, _, h => by simp [seek] at h

theorem seekList_good : ∀ {J : JumpTo} {B : List String} (ss : List Stmt) {fs : List PathFrame} {t : Stmt},
    (∀ s ∈ ss, GoodSAt ⟨fl, vo, va, am, mem⟩ P a B s bf) → seekList J ss = some (fs, t) → PathGoodAt ⟨fl, vo, va, am, mem⟩ P a B fs t bf
  | _, _, [], _, _, _, h => by simp [seekList] at h
  | _, _, s :: ss, _, _, hg, h => by
    simp only [seekList] at h
    split at h
    · rename_i fs' t' hs
      cases h
      exact ⟨fun s' hs' => hg s' (List.mem_cons_of_mem _ hs'), seek_good s (hg s (List.mem_cons_self ..)) hs⟩
    · exact seekList_good ss (fun s' hs' => hg s' (List.mem_cons_of_mem _ hs')) h
end

/-- The path a `switch` on `n` jumps along, in its body. -/
theorem selectCase_good {B : List String} {n : Int} {body t : Stmt} {fs : List PathFrame}
    (hg : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B body bf) (h : selectCase n body = some (fs, t)) : PathGoodAt ⟨fl, vo, va, am, mem⟩ P a B fs t bf := by
  unfold selectCase at h
  cases hc : seek (.case n) body with
  | some p => rw [hc] at h; cases h; exact seek_good body hg hc
  | none => rw [hc] at h; exact seek_good body hg h

/-- The blocks of a good path have objects that can be placed. -/
theorem pathGood_sized {m : Mem} (hact : ActOK L a m) :
    ∀ {B : List String} {fs : List PathFrame} {t : Stmt}, PathGoodAt ⟨fl, vo, va, am, mem⟩ P a B fs t bf → PathSized L a fs
  | _, [], _, _ => fun _ h => by cases h
  | _, .block ys :: fs, _, h => by
    intro xs hxs x hx
    rcases List.mem_cons.1 hxs with he | hxs
    · cases he
      obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 (h.2.1 x hx)
      obtain ⟨lv, hlv, -⟩ := varTy_localVar hty
      exact ⟨lv, hlv, hact.sizes lv (localVar_mem hlv)⟩
    · exact pathGood_sized hact (fs := fs) h.2.2 xs hxs x hx
  | _, .seq _ :: fs, _, h | _, .loopWhile .. :: fs, _, h | _, .loopDo .. :: fs, _, h
  | _, .loopFor .. :: fs, _, h => fun xs hxs x hx => by
    rcases List.mem_cons.1 hxs with he | hxs
    · cases he
    · exact pathGood_sized hact (fs := fs) h.2 xs hxs x hx
  | _, .endSwitch :: fs, _, h => fun xs hxs x hx => by
    rcases List.mem_cons.1 hxs with he | hxs
    · cases he
    · exact pathGood_sized hact (fs := fs) h xs hxs x hx

/-- **Entering a good path**: the target runs in a good continuation,
with the blocks entered among its scopes. -/
theorem enter_good {a : Act} {m : Mem} {fs : List PathFrame} {k : Cont} {a' : Act} {m' : Mem} {k' : Cont}
    (h : Enter L a m fs k a' m' k') :
    ∀ {B : List String} {t : Stmt} {stk : List Frame}, PathGoodAt ⟨fl, vo, va, am, mem⟩ P a B fs t bf → GoodKAt ⟨fl, vo, va, am, mem⟩ P a B k bf →
      MemOKAt ⟨fl, vo, va, am, mem⟩ L m k.scopes stk bf → ActOK L a m →
      MemOKAt ⟨fl, vo, va, am, mem⟩ L m' k'.scopes stk bf ∧ ActOK L a' m' ∧ a'.unit = a.unit ∧ a'.body = a.body ∧ a'.fn = a.fn ∧
        ∃ B', GoodSAt ⟨fl, vo, va, am, mem⟩ P a' B' t bf ∧ GoodKAt ⟨fl, vo, va, am, mem⟩ P a' B' k' bf := by
  induction h with
  | nil => exact fun hp hk hm hact => ⟨hm, hact, rfl, rfl, rfl, _, hp, hk⟩
  | seq _ ih => exact fun hp hk hm hact => ih hp.2 ⟨hp.1, hk⟩ hm hact
  | loopWhile _ ih | loopDo _ ih | loopFor _ ih => exact fun hp hk hm hact => ih hp.2 ⟨hp.1, hk⟩ hm hact
  | endSwitch _ ih => exact fun hp hk hm hact => ih hp hk hm hact
  | @block a m xs fs k a₁ m₁ bs a' m' k' hal _ ih =>
    intro B t stk hp hk hm hact
    have af := allocLocals_facts hal hm.1
    have hm₁ : MemOKAt ⟨fl, vo, va, am, mem⟩ L m₁ (Cont.endBlock bs k).scopes stk bf := hm.enter af.minv af.keep af.nodup af.fresh af.live
    have hact₁ : ActOK L a₁ m₁ := ⟨by rw [af.body, af.unit]; exact hact.sizes, af.boundOK hact.bound,
      by rw [af.unit, af.fn, af.body]; exact hact.defn, af.inj hact.inj (hact.lt_next hm.1),
      (by rw [af.resDest, af.unit, af.fn]; exact hact.resDest), af.outDest.trans hact.outDest, (hact.va_af hm.1 af).1, (hact.va_af hm.1 af).2⟩
    have hk₁ : GoodKAt ⟨fl, vo, va, am, mem⟩ P a₁ (xs ++ B) (.endBlock bs k) bf :=
      ⟨xs, B, rfl, af.bound, .inr (hk.congr af.body af.fn af.va (fun x hx => af.other x fun h => hp.1.2 x h hx))⟩
    obtain ⟨hm', hact', hu, hb, hf, rest⟩ := ih (hp.2.2.congr af.body af.fn) hk₁ hm₁ hact₁
    exact ⟨hm', hact', hu.trans af.unit, hb.trans af.body, hf.trans af.fn, rest⟩

end VerifiedCC.Proof.Progress
