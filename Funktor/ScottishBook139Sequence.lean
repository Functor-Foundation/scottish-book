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
import FormalConjectures.ScottishBook.«139»
import FormalConjecturesForMathlib.MeasureTheory.Measure.OxtobyUlam.Euclid

/-!
# Scottish Book Problem 139: von Neumann's theorem (b) for a sequence of maps

Proof of `ScottishBook139.scottish_book_139.variants.sequence`; the main statement is its case of
a constant sequence (`Funktor.ScottishBook139Main`). For a word `w = fₖₘ ∘ ⋯ ∘ fₖ₁`
(the list `[k₁, …, kₘ]`) let `ρ = ∑_w 2^{-(code w + 1)} γ(w(·))`, where `γ` is a finite
measure without atoms and positive on open sets and the empty word gives the term `γ / 2`. Every
word is a measurable embedding (Lusin–Souslin), so `ρ(M) = 0` gives `γ(w(M)) = 0` for every word
`w`, hence `ρ(fₖ(M)) = 0` for every `k`. The Oxtoby–Ulam type theorem of the library gives one
homeomorphism `h` with `h_* ρ` and Lebesgue measure mutually absolutely continuous.
-/

namespace Funktor.ScottishBook139Sequence

open MeasureTheory Set OxtobyUlam
open scoped ENNReal

/-- The composition of the maps `f k` along a list: `word f [k₁, …, kₘ] = f kₘ ∘ ⋯ ∘ f k₁`. -/
def word {α : Type*} (f : ℕ → α → α) : List ℕ → α → α
  | [] => id
  | k :: l => word f l ∘ f k

theorem measurableEmbedding_word {α : Type*} [MeasurableSpace α] {f : ℕ → α → α}
    (hf : ∀ k, MeasurableEmbedding (f k)) (l : List ℕ) : MeasurableEmbedding (word f l) := by
  induction l with
  | nil => exact MeasurableEmbedding.id
  | cons k l ih => exact ih.comp (hf k)

theorem scottish_book_139.variants.sequence :
    type_of% ScottishBook139.scottish_book_139.variants.sequence := by
  intro n f hf hinj
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- dimension `0`: the space is a point
    refine ⟨Homeomorph.refl _, fun k N hN ↦ ?_⟩
    rcases N.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hNu : N = univ := eq_univ_of_forall fun y ↦ by
        have : y = x := Subsingleton.elim y x
        rw [this]; exact hx
      rw [hNu] at hN
      exact measure_mono_null (subset_univ _) hN
  have : NeZero n := ⟨hn.ne'⟩
  set e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  obtain ⟨γ, hγfin, hγnull, hγpos⟩ := exists_finite_pos_measure e
  have hemb : ∀ l, MeasurableEmbedding (word f l) :=
    measurableEmbedding_word fun k ↦ (hf k).measurableEmbedding (hinj k)
  set w : List ℕ → ℝ≥0∞ := fun l ↦ (2⁻¹ : ℝ≥0∞) ^ (Encodable.encode l + 1) with hw
  set ρ : Measure (EuclideanSpace ℝ (Fin n)) :=
    Measure.sum fun l : List ℕ ↦ w l • γ.comap (word f l) with hρ
  have hρapp : ∀ S, MeasurableSet S → ρ S = ∑' l : List ℕ, w l * γ (word f l '' S) := by
    intro S hS
    rw [hρ, Measure.sum_apply _ hS]
    congr 1
    funext l
    rw [Measure.smul_apply, (hemb l).comap_apply, smul_eq_mul]
  have hgeo : ∑' l : List ℕ, w l ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_
      (ENNReal.tsum_comp_le_tsum_of_injective Encodable.encode_injective
        fun m : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (m + 1))
    simp_rw [pow_succ']
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have : IsFiniteMeasure ρ := ⟨by
    rw [hρapp _ MeasurableSet.univ]
    calc ∑' l : List ℕ, w l * γ (word f l '' univ)
        ≤ ∑' l : List ℕ, w l * γ univ :=
          ENNReal.tsum_le_tsum fun l ↦
            mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) bot_le
      _ = (∑' l : List ℕ, w l) * γ univ := ENNReal.tsum_mul_right
      _ < ⊤ := ENNReal.mul_lt_top hgeo.lt_top (measure_lt_top _ _)⟩
  have : NullSingletonClass ρ := ⟨fun x ↦ by
    rw [hρapp _ (measurableSet_singleton x)]
    refine ENNReal.tsum_eq_zero.2 fun l ↦ ?_
    rw [Set.image_singleton, measure_singleton, mul_zero]⟩
  obtain ⟨H, hH1, hH2⟩ := exists_homeomorph_equiv_volume_of_homeomorph e
    (euclidean_equiv_volume n) ρ fun U hU hne ↦ by
      rw [hρapp _ hU.measurableSet]
      refine lt_of_lt_of_le ?_ (ENNReal.le_tsum ([] : List ℕ))
      refine ENNReal.mul_pos (by simp [hw]) ?_
      simpa [word] using (hγpos U hU hne).ne'
  have hmapH : ∀ S, ρ.map H S = ρ (H ⁻¹' S) := fun S ↦ by
    have := MeasurableEquiv.map_apply (μ := ρ) H.toMeasurableEquiv S
    simpa using this
  refine ⟨H, fun k N hN ↦ ?_⟩
  set N' := toMeasurable volume N
  have hN' : volume N' = 0 := by rw [measure_toMeasurable]; exact hN
  set M := H ⁻¹' N'
  have hMm : MeasurableSet M := H.continuous.measurable (measurableSet_toMeasurable _ _)
  have hρM : ρ M = 0 := by rw [← hmapH]; exact hH1 hN'
  have hγM : ∀ l, γ (word f l '' M) = 0 := by
    intro l
    rw [hρapp _ hMm] at hρM
    have := ENNReal.tsum_eq_zero.1 hρM l
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (by simp))
  have hfM : MeasurableSet (f k '' M) := (hemb [k]).measurableSet_image' hMm
  have hρfM : ρ (f k '' M) = 0 := by
    rw [hρapp _ hfM]
    refine ENNReal.tsum_eq_zero.2 fun l ↦ ?_
    rw [Set.image_image, show (fun x ↦ word f l (f k x)) = word f (k :: l) from rfl, hγM,
      mul_zero]
  have h0 : volume (H '' (f k '' M)) = 0 := by
    refine hH2 ?_
    rw [hmapH, H.preimage_image, hρfM]
  refine measure_mono_null ?_ h0
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨f k (H.symm x), ⟨H.symm x, ?_, rfl⟩, rfl⟩
  show H (H.symm x) ∈ N'
  rw [H.apply_symm_apply]
  exact subset_toMeasurable _ _ hx

end Funktor.ScottishBook139Sequence
