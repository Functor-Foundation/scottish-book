/-
Copyright 2026 Functor Foundation.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjectures.ScottishBook.«13»
import FormalConjecturesForMathlib.Order.BooleanAlgebra.PowersetNatModFinite
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# A nontrivial automorphism of `P(ℕ)/fin` under CH (W. Rudin, 1956)

Back-and-forth of length `ω₁`. Index the stages by a well-order `W` whose initial segments are
countable, with surjections `e₁ : W → Set ℕ` and `e₂ : W → (ℕ → ℕ)` (under CH, `W = ω₁`). At stage
`i` the matching set built so far is countable; it is extended forth by `e₁ i`, back by `e₁ i`, and
by a pair `(x, y)` with `y` not almost equal to `e₂ i '' x`
(`PowersetNatModFinite.exists_match_insert_not_aeq`). The union of the chain
matches, its left and right components both exhaust `Set ℕ`, so it is the graph of an automorphism
of `P(ℕ)/fin` modulo finite sets; the diagonal pairs make it differ from every map induced by a
function `ℕ → ℕ`.
-/

open Set ScottishBook13 PowersetNatModFinite

namespace Funktor.ScottishBook13CH

lemma aEq_iff (A B : Set ℕ) : AEq A B ↔ (A ∩ Bᶜ).Finite ∧ (Aᶜ ∩ B).Finite := by
  rw [AEq, Set.symmDiff_def, finite_union, inter_comm Aᶜ]
  rfl

lemma aEq_trans {A B C : Set ℕ} (h₁ : AEq A B) (h₂ : AEq B C) : AEq A C :=
  (Finite.union h₁ h₂).subset (symmDiff_triangle _ _ _)

lemma aEq_symm {A B : Set ℕ} (h : AEq A B) : AEq B A := by
  rwa [AEq, symmDiff_comm]

/- ### The chain -/

/-- A valid state of the construction. -/
def Good (S : Set (Set ℕ × Set ℕ)) : Prop := S.Countable ∧ S.Nonempty ∧ Match S

lemma exists_step {S : Set (Set ℕ × Set ℕ)} (h : Good S) (A : Set ℕ) (g : Set ℕ → Set ℕ) :
    ∃ S', S ⊆ S' ∧ Good S' ∧ (∃ y, (A, y) ∈ S') ∧ (∃ x, (x, A) ∈ S') ∧
      ∃ x y, (x, y) ∈ S' ∧ ¬ (symmDiff y (g x)).Finite := by
  obtain ⟨y, hy⟩ := exists_match_insert h.1 h.2.1 h.2.2 A
  have g₁ : Good (insert (A, y) S) := ⟨h.1.insert _, insert_nonempty _ _, hy⟩
  obtain ⟨x, hx⟩ := exists_match_insert_back g₁.1 g₁.2.1 g₁.2.2 A
  have g₂ : Good (insert (x, A) (insert (A, y) S)) := ⟨g₁.1.insert _, insert_nonempty _ _, hx⟩
  obtain ⟨x', y', hxy, hne⟩ := exists_match_insert_not_aeq g₂.1 g₂.2.1 g₂.2.2 g
  refine ⟨insert (x', y') (insert (x, A) (insert (A, y) S)), fun p hp ↦ by simp [hp],
    ⟨g₂.1.insert _, insert_nonempty _ _, hxy⟩, ⟨y, by simp⟩, ⟨x, by simp⟩, x', y', by simp, hne⟩

open Classical in
/-- One stage: forth by `A`, back by `A`, and a pair escaping `g`. -/
noncomputable def step (S : Set (Set ℕ × Set ℕ)) (A : Set ℕ) (g : Set ℕ → Set ℕ) :
    Set (Set ℕ × Set ℕ) :=
  if h : Good S then Classical.choose (exists_step h A g) else S

lemma step_spec {S : Set (Set ℕ × Set ℕ)} (h : Good S) (A : Set ℕ) (g : Set ℕ → Set ℕ) :
    S ⊆ step S A g ∧ Good (step S A g) ∧ (∃ y, (A, y) ∈ step S A g) ∧
      (∃ x, (x, A) ∈ step S A g) ∧
      ∃ x y, (x, y) ∈ step S A g ∧ ¬ (symmDiff y (g x)).Finite := by
  rw [step, dif_pos h]
  exact Classical.choose_spec (exists_step h A g)

/-- A matching union of a directed family, together with a common diagonal pair `u`. -/
lemma match_insert_iUnion {ι : Type*} (C : ι → Set (Set ℕ × Set ℕ)) (u : Set ℕ × Set ℕ)
    (hu : u.1 = u.2) (huC : ∀ i, u ∈ C i) (hdir : ∀ i j, ∃ k, C i ⊆ C k ∧ C j ⊆ C k)
    (hM : ∀ i, Match (C i)) : Match (insert u (⋃ i, C i)) := by
  intro l hl
  have key : ∀ l : List ((Set ℕ × Set ℕ) × Bool), (∀ q ∈ l, q.1 ∈ insert u (⋃ i, C i)) →
      (∀ q ∈ l, q.1 = u) ∨ ∃ i, ∀ q ∈ l, q.1 ∈ C i := by
    intro l
    induction l with
    | nil => exact fun _ ↦ Or.inl (by simp)
    | cons q l ih =>
      intro hl
      have hq := hl q (by simp)
      rcases ih (fun q' hq' ↦ hl q' (by simp [hq'])) with h | ⟨i, hi⟩
      · rcases mem_insert_iff.1 hq with hq | hq
        · refine Or.inl fun q' hq' ↦ ?_
          rcases List.mem_cons.1 hq' with rfl | hq'
          exacts [hq, h q' hq']
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
          refine Or.inr ⟨j, ?_⟩
          simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨hj, fun q' hq' ↦ by rw [h q' hq']; exact huC j⟩
      · rcases mem_insert_iff.1 hq with hq | hq
        · refine Or.inr ⟨i, ?_⟩
          simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨by rw [hq]; exact huC i, hi⟩
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
          obtain ⟨k, hik, hjk⟩ := hdir i j
          refine Or.inr ⟨k, ?_⟩
          simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨hjk hj, fun q' hq' ↦ hik (hi q' hq')⟩
  rcases key l hl with h | ⟨i, hi⟩
  · exact match_of_fst_eq_snd (S := {u}) (by simp [hu]) l (by simpa using h)
  · exact hM i l hi

section Chain

variable {W : Type*} [LinearOrder W] [WellFoundedLT W] (e₁ : W → Set ℕ) (e₂ : W → ℕ → ℕ)

/-- The chain of matching sets. -/
noncomputable def chain : W → Set (Set ℕ × Set ℕ) :=
  wellFounded_lt.fix fun i rec ↦
    step (insert (univ, univ) (⋃ j : Iio i, rec j j.2)) (e₁ i) (fun K ↦ e₂ i '' K)

/-- What is built before stage `i`. -/
def pre (i : W) : Set (Set ℕ × Set ℕ) := insert (univ, univ) (⋃ j : Iio i, chain e₁ e₂ j)

lemma chain_eq (i : W) : chain e₁ e₂ i = step (pre e₁ e₂ i) (e₁ i) (fun K ↦ e₂ i '' K) :=
  wellFounded_lt.fix_eq _ i

variable (hcount : ∀ i : W, (Iio i).Countable)
include hcount

lemma chain_good (i : W) : Good (pre e₁ e₂ i) ∧ pre e₁ e₂ i ⊆ chain e₁ e₂ i ∧
    Good (chain e₁ e₂ i) := by
  induction i using WellFoundedLT.induction with
  | _ i IH =>
  have mono : ∀ j j' : W, j' < i → j ≤ j' → chain e₁ e₂ j ⊆ chain e₁ e₂ j' := by
    intro j j' hj' hjj'
    rcases hjj'.lt_or_eq with h | rfl
    · exact (subset_iUnion_of_subset ⟨j, h⟩ subset_rfl).trans
        ((subset_insert _ _).trans (IH j' hj').2.1)
    · exact subset_rfl
  have hpre : Good (pre e₁ e₂ i) := by
    have := (hcount i).to_subtype
    refine ⟨(countable_iUnion fun j : Iio i ↦ (IH j j.2).2.2.1).insert _,
      insert_nonempty _ _, ?_⟩
    refine match_insert_iUnion (fun j : Iio i ↦ chain e₁ e₂ j) _ rfl
      (fun j ↦ (IH j j.2).2.1 (mem_insert _ _)) (fun j j' ↦ ?_) (fun j ↦ (IH j j.2).2.2.2.2)
    rcases le_total (j : W) j' with h | h
    · exact ⟨j', mono j j' j'.2 h, subset_rfl⟩
    · exact ⟨j, subset_rfl, mono j' j j.2 h⟩
  have := step_spec hpre (e₁ i) (fun K ↦ e₂ i '' K)
  rw [← chain_eq] at this
  exact ⟨hpre, this.1, this.2.1⟩

lemma chain_mono {j j' : W} (h : j ≤ j') : chain e₁ e₂ j ⊆ chain e₁ e₂ j' := by
  rcases h.lt_or_eq with h | rfl
  · exact (subset_iUnion_of_subset ⟨j, h⟩ subset_rfl).trans
      ((subset_insert _ _).trans (chain_good e₁ e₂ hcount j').2.1)
  · exact subset_rfl

lemma chain_spec (i : W) : (∃ y, (e₁ i, y) ∈ chain e₁ e₂ i) ∧ (∃ x, (x, e₁ i) ∈ chain e₁ e₂ i) ∧
    ∃ x y, (x, y) ∈ chain e₁ e₂ i ∧ ¬ (symmDiff y (e₂ i '' x)).Finite := by
  have := step_spec (chain_good e₁ e₂ hcount i).1 (e₁ i) (fun K ↦ e₂ i '' K)
  rw [← chain_eq] at this
  exact this.2.2

lemma match_iUnion_chain [Nonempty W] : Match (⋃ i, chain e₁ e₂ i) := by
  refine Match.mono (subset_insert (univ, univ) _) (match_insert_iUnion _ _ rfl
    (fun i ↦ (chain_good e₁ e₂ hcount i).2.1 (mem_insert _ _)) (fun i j ↦ ?_)
    (fun i ↦ (chain_good e₁ e₂ hcount i).2.2.2.2))
  rcases le_total i j with h | h
  · exact ⟨j, chain_mono e₁ e₂ hcount h, subset_rfl⟩
  · exact ⟨i, subset_rfl, chain_mono e₁ e₂ hcount h⟩

end Chain

/- ### The automorphism -/

theorem exists_nonTrivial_autMod {W : Type*} [LinearOrder W] [WellFoundedLT W]
    (hcount : ∀ i : W, (Iio i).Countable) (e₁ : W → Set ℕ) (he₁ : Function.Surjective e₁)
    (e₂ : W → ℕ → ℕ) (he₂ : Function.Surjective e₂) :
    ∃ F : Set ℕ → Set ℕ, IsAutMod F ∧ ¬ IsTrivial F := by
  have : Nonempty W := ⟨(he₁ ∅).choose⟩
  set Ω := ⋃ i, chain e₁ e₂ i
  have hΩ : Match Ω := match_iUnion_chain e₁ e₂ hcount
  have forth : ∀ K, ∃ y, (K, y) ∈ Ω := fun K ↦ by
    obtain ⟨i, rfl⟩ := he₁ K
    obtain ⟨y, hy⟩ := (chain_spec e₁ e₂ hcount i).1
    exact ⟨y, mem_iUnion.2 ⟨i, hy⟩⟩
  choose F hF using forth
  -- (A, B), (A, B') ∈ Ω force B ≡ B'
  have uniq : ∀ {A B B'}, (A, B) ∈ Ω → (A, B') ∈ Ω → AEq B B' := fun h₁ h₂ ↦ by
    rw [aEq_iff]
    exact ⟨(hΩ.two h₁ h₂ true false).1 (by simp [sgn]),
      (hΩ.two h₁ h₂ false true).1 (by simp [sgn])⟩
  refine ⟨F, ⟨⟨fun A B hAB ↦ ?_, fun A B ↦ ?_, fun A ↦ ?_⟩, fun A hA ↦ ?_, fun B ↦ ?_⟩, ?_⟩
  · rw [aEq_iff] at hAB ⊢
    exact ⟨(hΩ.two (hF A) (hF B) true false).1 hAB.1, (hΩ.two (hF A) (hF B) false true).1 hAB.2⟩
  · rw [aEq_iff]
    constructor
    · have := (hΩ.three (hF (A ∪ B)) (hF A) (hF B) true false false).1 (by
        simp only [sgn]
        rw [inter_assoc, ← compl_union, inter_compl_self]
        exact finite_empty)
      simpa only [sgn, compl_union, inter_assoc] using this
    · have h₁ := (hΩ.two (hF (A ∪ B)) (hF A) false true).1 (by
        simp only [sgn]
        exact finite_empty.subset fun n hn ↦ hn.1 (Or.inl hn.2))
      have h₂ := (hΩ.two (hF (A ∪ B)) (hF B) false true).1 (by
        simp only [sgn]
        exact finite_empty.subset fun n hn ↦ hn.1 (Or.inr hn.2))
      simp only [sgn] at h₁ h₂
      rw [inter_union_distrib_left]
      exact h₁.union h₂
  · rw [aEq_iff]
    constructor
    · have := (hΩ.two (hF Aᶜ) (hF A) true true).1 (by simp [sgn])
      simpa only [sgn, compl_compl] using this
    · have := (hΩ.two (hF Aᶜ) (hF A) false false).1 (by simp [sgn])
      simpa only [sgn] using this
  · have e : ∀ X : Set ℕ, symmDiff X ∅ = X := fun X ↦ symmDiff_bot X
    rw [AEq, e] at hA ⊢
    exact (hΩ.one (hF A)).2 hA
  · obtain ⟨i, rfl⟩ := he₁ B
    obtain ⟨x, hx⟩ := (chain_spec e₁ e₂ hcount i).2.1
    exact ⟨x, uniq (hF x) (mem_iUnion.2 ⟨i, hx⟩)⟩
  · rintro ⟨f, hf⟩
    obtain ⟨i, rfl⟩ := he₂ f
    obtain ⟨x, y, hxy, hne⟩ := (chain_spec e₁ e₂ hcount i).2.2
    have h₁ : AEq (F x) y := uniq (hF x) (mem_iUnion.2 ⟨i, hxy⟩)
    exact hne (aEq_symm (aEq_trans (hf x) h₁))

end Funktor.ScottishBook13CH
