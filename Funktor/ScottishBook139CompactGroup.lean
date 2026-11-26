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
# Scottish Book Problem 139: von Neumann's theorem (a) for a compact group

Proof of `ScottishBook139.scottish_book_139.variants.compact_group`. Let `γ` be a finite measure
without atoms, positive on nonempty open sets, and `μ` the Haar probability measure of the compact
group `G`. The average `ρ = ∫ g_* γ dμ(g)`, the image of `μ ⊗ γ` under the action map, is a finite
measure without atoms, positive on nonempty open sets and invariant under `G` (left invariance
of `μ`). The Oxtoby–Ulam type theorem of the library gives a homeomorphism `h` with `h_* ρ` and
Lebesgue measure mutually absolutely continuous; then every `h ∘ g ∘ h⁻¹` maps Lebesgue null sets to null sets. We
have not seen von Neumann's proof; the argument is the standard Haar averaging of a measure
(written without a source), combined with the Oxtoby–Ulam type theorem of the library.
-/

namespace Funktor.ScottishBook139CompactGroup

open MeasureTheory Set OxtobyUlam
open scoped Pointwise

theorem scottish_book_139.variants.compact_group :
    type_of% ScottishBook139.scottish_book_139.variants.compact_group := by
  intro n G _ _ _ _ _ _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Homeomorph.refl _, fun g N hN ↦ ?_⟩
    rcases N.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hNu : N = univ := eq_univ_of_forall fun y ↦ by
        have : y = x := Subsingleton.elim y x
        rw [this]; exact hx
      rw [hNu] at hN
      exact measure_mono_null (subset_univ _) hN
  have : NeZero n := ⟨hn.ne'⟩
  borelize G
  set e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  obtain ⟨γ, hγfin, hγnull, hγpos⟩ := exists_finite_pos_measure e
  set μ : Measure G := Measure.haarMeasure ⊤
  have hμ1 : μ univ = 1 := by simp [μ]
  have : IsProbabilityMeasure μ := ⟨hμ1⟩
  have hact : Measurable fun p : G × EuclideanSpace ℝ (Fin n) ↦ p.1 • p.2 :=
    continuous_smul.measurable
  set ρ : Measure (EuclideanSpace ℝ (Fin n)) := (μ.prod γ).map fun p ↦ p.1 • p.2 with hρ
  have hρapp : ∀ S, MeasurableSet S → ρ S = ∫⁻ g, γ ((g • ·) ⁻¹' S) ∂μ := by
    intro S hS
    rw [hρ, Measure.map_apply hact hS, Measure.prod_apply (hact hS)]
    rfl
  have hmeas : ∀ S, MeasurableSet S → Measurable fun g : G ↦ γ ((g • ·) ⁻¹' S) := fun S hS ↦
    measurable_measure_prodMk_left (hact hS)
  have : IsFiniteMeasure ρ := by
    rw [hρ]; infer_instance
  have : NullSingletonClass ρ := ⟨fun x ↦ by
    rw [hρapp _ (measurableSet_singleton x)]
    refine lintegral_eq_zero_iff (hmeas _ (measurableSet_singleton x)) |>.2 ?_
    refine Filter.Eventually.of_forall fun g ↦ ?_
    dsimp only [Pi.zero_apply]
    rw [Set.preimage_smul, Set.smul_set_singleton]
    exact measure_singleton _⟩
  have hpos : ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → U.Nonempty → 0 < ρ U := by
    intro U hU hne
    rw [hρapp _ hU.measurableSet, pos_iff_ne_zero]
    intro h0
    have := (lintegral_eq_zero_iff (hmeas _ hU.measurableSet)).1 h0
    obtain ⟨g, hg⟩ := this.exists
    dsimp only [Pi.zero_apply] at hg
    rw [Set.preimage_smul] at hg
    exact (hγpos _ (hU.smul _) (hne.smul_set)).ne' hg
  have hinv : ∀ (c : G) (S : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet S →
      ρ ((c • ·) ⁻¹' S) = ρ S := by
    intro c S hS
    have hS' : MeasurableSet ((c • ·) ⁻¹' S) := (continuous_const_smul c).measurable hS
    rw [hρapp _ hS', hρapp _ hS]
    simp_rw [← Set.preimage_comp]
    simp_rw [show ∀ g : G, ((c • ·) ∘ (g • ·) : EuclideanSpace ℝ (Fin n) → _) = ((c * g) • ·)
      from fun g ↦ funext fun x ↦ (mul_smul c g x).symm]
    exact lintegral_mul_left_eq_self (fun g ↦ γ ((g • ·) ⁻¹' S)) c
  obtain ⟨H, hH1, hH2⟩ := exists_homeomorph_equiv_volume_of_homeomorph e
    (euclidean_equiv_volume n) ρ hpos
  have hmapH : ∀ S, ρ.map H S = ρ (H ⁻¹' S) := fun S ↦ by
    have := MeasurableEquiv.map_apply (μ := ρ) H.toMeasurableEquiv S
    simpa using this
  refine ⟨H, fun g N hN ↦ ?_⟩
  set N' := toMeasurable volume N
  have hN' : volume N' = 0 := by rw [measure_toMeasurable]; exact hN
  set M := H ⁻¹' N'
  have hMm : MeasurableSet M := H.continuous.measurable (measurableSet_toMeasurable _ _)
  have hρM : ρ M = 0 := by rw [← hmapH]; exact hH1 hN'
  have himg : (g • ·) '' M = (g⁻¹ • ·) ⁻¹' M := by
    ext y; simp [Set.mem_smul_set_iff_inv_smul_mem]
  have hρgM : ρ ((g • ·) '' M) = 0 := by rw [himg, hinv _ _ hMm, hρM]
  have h0 : volume (H '' ((g • ·) '' M)) = 0 := by
    refine hH2 ?_
    rw [hmapH, H.preimage_image, hρgM]
  refine measure_mono_null ?_ h0
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨g • H.symm x, ⟨H.symm x, ?_, rfl⟩, rfl⟩
  show H (H.symm x) ∈ N'
  rw [H.apply_symm_apply]
  exact subset_toMeasurable _ _ hx

end Funktor.ScottishBook139CompactGroup
