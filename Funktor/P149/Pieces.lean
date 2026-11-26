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
import Funktor.P149.Faces
import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# Scottish Book entry 149: the four quarters

The four symmetries `σ k` of the configuration fix `Q`. The pyramid surface `S` is covered by the
four images of the slanted face over the closed triangle `tri`, and the flat face `T` contains the
four pairwise disjoint images of the flat face over `triO`. Hence
`∫_S f ≤ 4 (25/24) ∫_tri FS` and `4 ∫_triO FT ≤ ∫_T f`, and the planar comparison gives
`∫_S f ≤ ∫_T f` (`lintegral_S_le_T`).
-/

namespace Funktor.P149

open MeasureTheory Set ScottishBook149

/-- The surface of the pyramid. -/
def S : Set E3 := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ x 2 = 7 / 24 * (1 - max |x 0| |x 1|)}

/-- The flat top face of the box. -/
def T : Set E3 := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ x 2 = 0}

/-- An isometry of `E3` from a coordinate formula. -/
noncomputable def mkIso (g h : E3 → E3) (hgh : ∀ x, h (g x) = x) (hhg : ∀ x, g (h x) = x)
    (hd : ∀ x y, dist (g x) (g y) = dist x y) : E3 ≃ᵢ E3 where
  toFun := g
  invFun := h
  left_inv := hgh
  right_inv := hhg
  isometry_toFun := Isometry.of_dist_eq hd

lemma dist_E3 (x y : E3) :
    dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

/-- The four symmetries: identity, `x₀ ↦ -x₀`, `x₀ ↔ x₁`, and `(x₀, x₁) ↦ (x₁, -x₀)`. -/
noncomputable def σ : Fin 4 → E3 ≃ᵢ E3 :=
  ![mkIso (fun x ↦ x) (fun x ↦ x) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl),
    mkIso (fun x ↦ !₂[-x 0, x 1, x 2]) (fun x ↦ !₂[-x 0, x 1, x 2])
      (fun x ↦ by ext i; fin_cases i <;> simp) (fun x ↦ by ext i; fin_cases i <;> simp)
      (fun x y ↦ by rw [dist_E3, dist_E3]; simp; ring_nf),
    mkIso (fun x ↦ !₂[x 1, x 0, x 2]) (fun x ↦ !₂[x 1, x 0, x 2])
      (fun x ↦ by ext i; fin_cases i <;> simp) (fun x ↦ by ext i; fin_cases i <;> simp)
      (fun x y ↦ by rw [dist_E3, dist_E3]; simp; ring_nf),
    mkIso (fun x ↦ !₂[x 1, -x 0, x 2]) (fun x ↦ !₂[-x 1, x 0, x 2])
      (fun x ↦ by ext i; fin_cases i <;> simp) (fun x ↦ by ext i; fin_cases i <;> simp)
      (fun x y ↦ by rw [dist_E3, dist_E3]; simp; ring_nf)]

lemma σ_Q (k : Fin 4) : σ k Q = Q := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [σ, mkIso, Q]

lemma f_σ (k : Fin 4) (M : E3) : f (σ k M) = f M := by
  rw [f, f, ← σ_Q k, (σ k).dist_eq, σ_Q k]

lemma lintegral_σ (k : Fin 4) (X : Set E3) :
    ∫⁻ M in σ k '' X, f M ∂(μH[2] : Measure E3) = ∫⁻ M in X, f M ∂(μH[2] : Measure E3) := by
  rw [IsometryEquiv.setLIntegral_image_hausdorffMeasure]
  simp only [f_σ]

/-- The slanted face over `tri`. -/
def S₀ : Set E3 := (fun p ↦ aS + LS p) '' tri

/-- The flat face over `triO`. -/
def T₀ : Set E3 := (fun p ↦ 0 + LT p) '' triO

lemma S_subset : S ⊆ ⋃ k, σ k '' S₀ := by
  rintro x ⟨h0, h1, h2⟩
  simp only [mem_iUnion, S₀, image_image]
  rcases le_total |x 1| |x 0| with h | h
  · rw [max_eq_left h] at h2
    rcases le_total 0 (x 0) with hx | hx
    · refine ⟨0, !₂[x 0, x 1], ⟨?_, ?_⟩, ?_⟩
      · simpa [abs_of_nonneg hx] using h
      · simpa using (le_abs_self _).trans h0
      · ext i; fin_cases i <;> simp [σ, mkIso, aS, LS_apply, abs_of_nonneg hx, h2]; ring
    · refine ⟨1, !₂[-x 0, x 1], ⟨?_, ?_⟩, ?_⟩
      · simpa [abs_of_nonpos hx] using h
      · simpa using (neg_le_abs _).trans h0
      · ext i; fin_cases i <;> simp [σ, mkIso, aS, LS_apply, abs_of_nonpos hx, h2]; ring
  · rw [max_eq_right h] at h2
    rcases le_total 0 (x 1) with hx | hx
    · refine ⟨2, !₂[x 1, x 0], ⟨?_, ?_⟩, ?_⟩
      · simpa [abs_of_nonneg hx] using h
      · simpa using (le_abs_self _).trans h1
      · ext i; fin_cases i <;> simp [σ, mkIso, aS, LS_apply, abs_of_nonneg hx, h2]; ring
    · refine ⟨3, !₂[-x 1, x 0], ⟨?_, ?_⟩, ?_⟩
      · simpa [abs_of_nonpos hx] using h
      · simpa using (neg_le_abs _).trans h1
      · ext i; fin_cases i <;> simp [σ, mkIso, aS, LS_apply, abs_of_nonpos hx, h2]; ring

/-- The coordinate condition satisfied by the `k`-th quarter of the flat face. -/
def quarter (k : Fin 4) (x : E3) : Prop :=
  ![|x 1| < x 0, |x 1| < -x 0, |x 0| < x 1, |x 0| < -x 1] k

lemma mem_quarter {k : Fin 4} {x : E3} (hx : x ∈ σ k '' T₀) : x ∈ T ∧ quarter k x := by
  obtain ⟨M, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩ := hx
  have hp0 : 0 ≤ p 0 := (abs_nonneg _).trans hp1.le
  have hb : |p 1| ≤ 1 := hp1.le.trans hp2
  have ha : |p 0| ≤ 1 := by rw [abs_of_nonneg hp0]; exact hp2
  fin_cases k <;> simp [σ, mkIso, LT_apply, T, quarter, ha, hb, hp1]

lemma T_quarters_disjoint : Pairwise (Function.onFun Disjoint fun k ↦ σ k '' T₀) := by
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  intro x hj hk
  have a := (mem_quarter hj).2
  have b := (mem_quarter hk).2
  have := abs_nonneg (x 0)
  have := abs_nonneg (x 1)
  have := le_abs_self (x 0)
  have := le_abs_self (x 1)
  have := neg_le_abs (x 0)
  have := neg_le_abs (x 1)
  fin_cases j <;> fin_cases k <;> simp [quarter] at a b hjk <;> linarith

lemma measurableSet_triO : MeasurableSet triO := by
  have h1 : Measurable fun p : U ↦ |p 1| :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.abs
  have h0 : Measurable fun p : U ↦ p 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  exact (measurableSet_lt h1 h0).inter (measurableSet_le h0 measurable_const)

lemma measurableSet_quarter (k : Fin 4) : MeasurableSet (σ k '' T₀) :=
  (σ k).toHomeomorph.measurableEmbedding.measurableSet_image.2
    ((LinearMap.measurableEmbedding_add_of_injective injective_LT 0).measurableSet_image.2
      measurableSet_triO)

lemma lintegral_S_le :
    ∫⁻ M in S, f M ∂(μH[2] : Measure E3) ≤
      4 * (ENNReal.ofReal (25 / 24) * ∫⁻ p in tri, FS p ∂(μH[2] : Measure U)) := by
  calc ∫⁻ M in S, f M ∂(μH[2] : Measure E3)
      ≤ ∫⁻ M in ⋃ k, σ k '' S₀, f M ∂(μH[2] : Measure E3) := lintegral_mono_set S_subset
    _ ≤ ∑' k, ∫⁻ M in σ k '' S₀, f M ∂(μH[2] : Measure E3) := lintegral_iUnion_le _ _
    _ = 4 * (ENNReal.ofReal (25 / 24) * ∫⁻ p in tri, FS p ∂(μH[2] : Measure U)) := by
        simp only [lintegral_σ, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, S₀, lintegral_slanted]
        norm_num

lemma lintegral_T_ge :
    4 * ∫⁻ p in triO, FT p ∂(μH[2] : Measure U) ≤ ∫⁻ M in T, f M ∂(μH[2] : Measure E3) := by
  calc 4 * ∫⁻ p in triO, FT p ∂(μH[2] : Measure U)
      = ∑' k, ∫⁻ M in σ k '' T₀, f M ∂(μH[2] : Measure E3) := by
        simp only [lintegral_σ, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, T₀, lintegral_flat]
        norm_num
    _ = ∫⁻ M in ⋃ k, σ k '' T₀, f M ∂(μH[2] : Measure E3) :=
        (lintegral_iUnion measurableSet_quarter T_quarters_disjoint _).symm
    _ ≤ ∫⁻ M in T, f M ∂(μH[2] : Measure E3) :=
        lintegral_mono_set (iUnion_subset fun k _ hx ↦ (mem_quarter hx).1)

instance : (μH[2] : Measure U).IsAddHaarMeasure := by
  have h : (μH[((2 : ℕ) : ℝ)] : Measure U).IsAddHaarMeasure := inferInstance
  simpa using h

/-- The pyramid surface carries less potential at `Q` than the flat face it replaces. -/
theorem lintegral_S_le_T :
    ∫⁻ M in S, f M ∂(μH[2] : Measure E3) ≤ ∫⁻ M in T, f M ∂(μH[2] : Measure E3) :=
  calc ∫⁻ M in S, f M ∂(μH[2] : Measure E3)
      ≤ 4 * (ENNReal.ofReal (25 / 24) * ∫⁻ p in tri, FS p ∂(μH[2] : Measure U)) := lintegral_S_le
    _ ≤ 4 * ∫⁻ p in triO, FT p ∂(μH[2] : Measure U) := by gcongr; exact planar _
    _ ≤ ∫⁻ M in T, f M ∂(μH[2] : Measure E3) := lintegral_T_ge

end Funktor.P149
