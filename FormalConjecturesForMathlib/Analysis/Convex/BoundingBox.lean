/-
Copyright 2026 The Formal Conjectures Authors.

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
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A bounding box of a convex body

Every compact convex set `K` with nonempty interior in a Euclidean space of dimension `k ≥ 1` lies
in a rectangular box (with respect to some orthonormal basis) whose half-sides `dⱼ > 0` are at most
the diameter of `K` and satisfy `∏ dⱼ ≤ kᵏ · vol K`.

The box comes from a greedy simplex: starting at `v₀ ∈ K`, the `j`-th point is a point of `K`
farthest from the span of the previous ones (after translating `v₀` to the origin). In the
Gram–Schmidt basis of these points, `K - v₀` lies in the box of half-sides `dⱼ = ⟪bⱼ, uⱼ⟫`, and `K`
contains `v₀ +` the parallelepiped spanned by `uⱼ / k`, of volume `k⁻ᵏ ∏ dⱼ`.

## Main statements

* `Convex.exists_boundingBox`.
* `BoundingBox.volume_parallelepiped_smul`: the volume of the parallelepiped spanned by `c • fᵢ`
  is `|c|ᵏ ∏ ‖gramSchmidt ℝ f i‖`.
* `BoundingBox.gramSchmidt_ne_zero_of_greedy`: the Gram–Schmidt vectors of the first `k` points of
  a greedy sequence for a set with nonempty interior in dimension `k` are nonzero.
* `BoundingBox.norm_gramSchmidt_le`: `‖gramSchmidt ℝ f j‖ ≤ ‖f j‖`.
-/

@[expose] public section

open Metric Set InnerProductSpace MeasureTheory Module
open scoped Pointwise

namespace BoundingBox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A greedy sequence in a compact set: each point is a farthest point of `K` from the span of the
previous ones. -/
theorem exists_greedy_seq {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ u : ℕ → E, (∀ j, u j ∈ K) ∧ ∀ j, ∀ x ∈ K,
      infDist x (Submodule.span ℝ (u '' Iio j)) ≤
        infDist (u j) (Submodule.span ℝ (u '' Iio j)) := by
  have := fun W : Submodule ℝ E ↦
    hK.exists_isMaxOn hne (continuous_infDist_pt (W : Set E)).continuousOn
  choose F hFK hFmax using this
  obtain ⟨W, hW0, hWs⟩ : ∃ W : ℕ → Submodule ℝ E, W 0 = ⊥ ∧
      ∀ n, W (n + 1) = W n ⊔ Submodule.span ℝ {F (W n)} :=
    ⟨fun n ↦ Nat.rec ⊥ (fun _ V ↦ V ⊔ Submodule.span ℝ {F V}) n, rfl, fun _ ↦ rfl⟩
  have hW : ∀ j, Submodule.span ℝ ((fun j ↦ F (W j)) '' Iio j) = W j := by
    intro j
    induction j with
    | zero => simp [hW0]
    | succ j ih =>
      rw [show Iio (j + 1) = insert j (Iio j) by ext i; simp [le_iff_lt_or_eq, or_comm],
        Set.image_insert_eq, Submodule.span_insert, ih, hWs, sup_comm]
  refine ⟨fun j ↦ F (W j), fun j ↦ hFK _, fun j x hx ↦ ?_⟩
  rw [hW j]
  exact isMaxOn_iff.1 (hFmax (W j)) x hx

section GramSchmidt

variable [FiniteDimensional ℝ E] {k : ℕ} (hk : finrank ℝ E = Fintype.card (Fin k)) (f : Fin k → E)

omit [FiniteDimensional ℝ E] in
/-- `f j` minus its Gram–Schmidt vector lies in the span of the previous vectors. -/
theorem sub_gramSchmidt_mem_span (j : Fin k) :
    f j - gramSchmidt ℝ f j ∈ Submodule.span ℝ (f '' Iio j) := by
  rw [← span_gramSchmidt_Iio ℝ f j]
  nth_rewrite 1 [gramSchmidt_def' ℝ f j]
  rw [add_sub_cancel_left]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  rw [Submodule.starProjection_singleton]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_Iio.1 hi, rfl⟩)

omit [FiniteDimensional ℝ E] in
theorem mem_span_of_gramSchmidt_eq_zero {j : Fin k} (h : gramSchmidt ℝ f j = 0) :
    f j ∈ Submodule.span ℝ (f '' Iio j) := by
  simpa [h] using sub_gramSchmidt_mem_span f j

omit [FiniteDimensional ℝ E] in
theorem infDist_le_norm_gramSchmidt (j : Fin k) :
    infDist (f j) (Submodule.span ℝ (f '' Iio j)) ≤ ‖gramSchmidt ℝ f j‖ := by
  refine (infDist_le_dist_of_mem (sub_gramSchmidt_mem_span f j)).trans_eq ?_
  rw [dist_eq_norm, sub_sub_cancel]

omit [FiniteDimensional ℝ E] in
theorem inner_gramSchmidt_self (j : Fin k) :
    ⟪gramSchmidt ℝ f j, f j⟫_ℝ = ‖gramSchmidt ℝ f j‖ ^ 2 := by
  nth_rewrite 1 [gramSchmidt_def'' ℝ f j]
  rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq, add_eq_left]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [inner_smul_right, gramSchmidt_orthogonal ℝ f (Finset.mem_Iio.1 hi).ne', mul_zero]

omit [FiniteDimensional ℝ E] in
/-- A Gram–Schmidt vector is no longer than the vector it comes from. -/
theorem norm_gramSchmidt_le (j : Fin k) : ‖gramSchmidt ℝ f j‖ ≤ ‖f j‖ := by
  have h := real_inner_le_norm (gramSchmidt ℝ f j) (f j)
  rw [inner_gramSchmidt_self, sq] at h
  rcases (norm_nonneg (gramSchmidt ℝ f j)).eq_or_lt with h0 | h0
  · exact h0 ▸ norm_nonneg _
  · exact le_of_mul_le_mul_left h h0

theorem inner_gramSchmidtOrthonormalBasis_eq_zero_of_mem_span {j : Fin k} {w : E}
    (hw : w ∈ Submodule.span ℝ (f '' Iio j)) : ⟪gramSchmidtOrthonormalBasis hk f j, w⟫_ℝ = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact gramSchmidtOrthonormalBasis_inv_triangular hk f hi
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- The `j`-th vector of the Gram–Schmidt orthonormal basis has inner product
`‖gramSchmidt ℝ f j‖` with `f j` (both sides vanish when `gramSchmidt ℝ f j = 0`). -/
theorem inner_gramSchmidtOrthonormalBasis_self (j : Fin k) :
    ⟪gramSchmidtOrthonormalBasis hk f j, f j⟫_ℝ = ‖gramSchmidt ℝ f j‖ := by
  by_cases hj : gramSchmidt ℝ f j = 0
  · rw [hj, norm_zero]
    exact inner_gramSchmidtOrthonormalBasis_eq_zero_of_mem_span hk f
      (mem_span_of_gramSchmidt_eq_zero f hj)
  have hn : gramSchmidtNormed ℝ f j ≠ 0 := by
    simp [gramSchmidtNormed, hj]
  rw [gramSchmidtOrthonormalBasis_apply hk hn, gramSchmidtNormed, real_inner_smul_left,
    inner_gramSchmidt_self]
  have : 0 < ‖gramSchmidt ℝ f j‖ := norm_pos_iff.2 hj
  simp only [RCLike.ofReal_real_eq_id, id]
  field_simp

theorem abs_inner_gramSchmidtOrthonormalBasis_le (j : Fin k) (y : E) :
    |⟪gramSchmidtOrthonormalBasis hk f j, y⟫_ℝ| ≤ infDist y (Submodule.span ℝ (f '' Iio j)) := by
  refine (le_infDist ⟨0, Submodule.zero_mem _⟩).2 fun w hw ↦ ?_
  have h0 := inner_gramSchmidtOrthonormalBasis_eq_zero_of_mem_span hk f hw
  calc |⟪gramSchmidtOrthonormalBasis hk f j, y⟫_ℝ|
      = |⟪gramSchmidtOrthonormalBasis hk f j, y - w⟫_ℝ| := by rw [inner_sub_right, h0, sub_zero]
    _ ≤ ‖gramSchmidtOrthonormalBasis hk f j‖ * ‖y - w‖ := abs_real_inner_le_norm _ _
    _ = dist y w := by rw [(gramSchmidtOrthonormalBasis hk f).orthonormal.1 j, one_mul,
          dist_eq_norm]

include hk in
/-- The volume of the parallelepiped spanned by the vectors `c • f i` is `|c|ᵏ` times the product
of the norms of the Gram–Schmidt vectors of `f`. -/
theorem volume_parallelepiped_smul [MeasurableSpace E] [BorelSpace E] (c : ℝ) :
    volume (parallelepiped fun i ↦ c • f i) =
      ENNReal.ofReal (|c| ^ k * ∏ j, ‖gramSchmidt ℝ f j‖) := by
  rw [← (gramSchmidtOrthonormalBasis hk f).addHaar_eq_volume, Measure.addHaar_parallelepiped,
    AlternatingMap.map_smul_univ, gramSchmidtOrthonormalBasis_det, smul_eq_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin,
    Finset.prod_congr rfl fun j _ ↦ inner_gramSchmidtOrthonormalBasis_self hk f j, abs_mul,
    abs_pow, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ norm_nonneg _)]

end GramSchmidt

section Greedy

/-! ### The Gram–Schmidt vectors of a greedy sequence -/

variable {K : Set E} {u : ℕ → E}

omit [InnerProductSpace ℝ E] in
/-- The first `k` points of a sequence, as a family indexed by `Fin k`, have the same initial
segments as the sequence. -/
theorem image_fin_Iio {α : Type*} (u : ℕ → α) {k : ℕ} (j : Fin k) :
    (fun i : Fin k ↦ u i) '' Iio j = u '' Iio (j : ℕ) := by
  rw [← Fin.image_val_Iio, Set.image_image]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem finrank_span_image_Iio_le [AddCommGroup E] [Module ℝ E] (u : ℕ → E) (j : ℕ) :
    finrank ℝ (Submodule.span ℝ (u '' Iio j)) ≤ j := by
  classical
  have := finrank_span_finset_le_card (R := ℝ) ((Finset.range j).image u)
  rw [Finset.coe_image, Finset.coe_range] at this
  exact this.trans (Finset.card_image_le.trans (Finset.card_range j).le)

/-- If the farthest point `u j` of `K` from the span of `u '' Iio j` lies in that span, then all
of `K` does. -/
theorem subset_span_of_greedy {j : ℕ}
    (hu : ∀ x ∈ K, infDist x (Submodule.span ℝ (u '' Iio j)) ≤
      infDist (u j) (Submodule.span ℝ (u '' Iio j)))
    (h : u j ∈ Submodule.span ℝ (u '' Iio j)) : K ⊆ Submodule.span ℝ (u '' Iio j) := by
  have := FiniteDimensional.span_of_finite ℝ ((finite_Iio j).image u)
  intro x hx
  refine ((Submodule.closed_of_finiteDimensional _).mem_iff_infDist_zero
    ⟨0, Submodule.zero_mem _⟩).2 ?_
  exact le_antisymm ((hu x hx).trans (infDist_zero_of_mem h).le) infDist_nonneg

/-- In a space of dimension `k`, the first `k` Gram–Schmidt vectors of a greedy sequence for a set
with nonempty interior are nonzero. -/
theorem gramSchmidt_ne_zero_of_greedy {k : ℕ} (hk : finrank ℝ E = k)
    (hKi : (interior K).Nonempty)
    (hu : ∀ j, ∀ x ∈ K, infDist x (Submodule.span ℝ (u '' Iio j)) ≤
      infDist (u j) (Submodule.span ℝ (u '' Iio j))) (j : Fin k) :
    gramSchmidt ℝ (fun i : Fin k ↦ u i) j ≠ 0 := by
  intro h
  have hmem := mem_span_of_gramSchmidt_eq_zero _ h
  rw [image_fin_Iio] at hmem
  have hW := Submodule.eq_top_of_nonempty_interior' _
    (hKi.mono (interior_mono (subset_span_of_greedy (hu j) hmem)))
  have hle := finrank_span_image_Iio_le u j
  rw [hW, finrank_top, hk] at hle
  exact j.2.not_ge hle

/-- Every point `y` that is not farther than `u j` from the span of `u '' Iio j` has a `j`-th
coordinate in the Gram–Schmidt basis of absolute value at most `‖gramSchmidt ℝ u j‖`. -/
theorem abs_inner_le_norm_gramSchmidt_of_greedy [FiniteDimensional ℝ E] {k : ℕ}
    (hk : finrank ℝ E = Fintype.card (Fin k)) (j : Fin k) {y : E}
    (hy : infDist y (Submodule.span ℝ (u '' Iio j)) ≤
      infDist (u j) (Submodule.span ℝ (u '' Iio j))) :
    |⟪gramSchmidtOrthonormalBasis hk (fun i : Fin k ↦ u i) j, y⟫_ℝ| ≤
      ‖gramSchmidt ℝ (fun i : Fin k ↦ u i) j‖ := by
  calc _ ≤ infDist y (Submodule.span ℝ ((fun i : Fin k ↦ u i) '' Iio j)) :=
        abs_inner_gramSchmidtOrthonormalBasis_le hk _ j y
    _ ≤ _ := by rw [image_fin_Iio]; exact hy
    _ ≤ _ := infDist_le_norm_gramSchmidt _ j

end Greedy

omit [InnerProductSpace ℝ E] in
/-- `v₀ + ∑ tᵢ k⁻¹ (wᵢ - v₀) ∈ K` for `tᵢ ∈ [0, 1]` and `v₀, wᵢ ∈ K`, `K` convex. -/
theorem add_sum_smul_sub_mem [Module ℝ E] {K : Set E} (hK : Convex ℝ K) {k : ℕ} (hk : 0 < k)
    {v₀ : E} (hv₀ : v₀ ∈ K) {w : Fin k → E} (hw : ∀ i, w i ∈ K) {t : Fin k → ℝ}
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) :
    v₀ + ∑ i, t i • ((k : ℝ)⁻¹ • (w i - v₀)) ∈ K := by
  have hz : ∀ i, v₀ + t i • (w i - v₀) ∈ K := fun i ↦ hK.add_smul_sub_mem hv₀ (hw i) (ht i)
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have := hK.sum_mem (t := Finset.univ) (w := fun _ ↦ (k : ℝ)⁻¹)
    (z := fun i ↦ v₀ + t i • (w i - v₀)) (fun _ _ ↦ by positivity)
    (by simp [Finset.card_univ, hk']) (fun i _ ↦ hz i)
  convert this using 1
  simp only [smul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hk', one_smul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_smul, mul_comm]

omit [InnerProductSpace ℝ E] in
/-- A convex set contains `v₀ +` the parallelepiped spanned by the vectors `k⁻¹ (wᵢ - v₀)`,
`i < k`, for `v₀, wᵢ` in the set. -/
theorem vadd_parallelepiped_subset [Module ℝ E] {K : Set E} (hK : Convex ℝ K) {k : ℕ}
    (hk : 0 < k) {v₀ : E} (hv₀ : v₀ ∈ K) {w : Fin k → E} (hw : ∀ i, w i ∈ K) :
    v₀ +ᵥ parallelepiped (fun i ↦ (k : ℝ)⁻¹ • (w i - v₀)) ⊆ K := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨t, ht, rfl⟩ := (mem_parallelepiped_iff _ _).1 hp
  simpa [vadd_eq_add] using add_sum_smul_sub_mem hK hk hv₀ hw fun i ↦ ⟨ht.1 i, ht.2 i⟩

theorem _root_.ENNReal.ofReal_eq_natCast_pow_mul_ofReal {c : ℕ} (hc : c ≠ 0) (n : ℕ) (p : ℝ) :
    ENNReal.ofReal p = (c : ENNReal) ^ n * ENNReal.ofReal ((c : ℝ)⁻¹ ^ n * p) := by
  have hc' : (c : ENNReal) ≠ 0 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by positivity
  rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos hc0, ENNReal.ofReal_natCast, ← mul_pow,
    ENNReal.mul_inv_cancel hc' (by simp), one_pow, one_mul]

end BoundingBox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open BoundingBox in
/-- **Bounding box of a convex body.** A compact convex set `K` with nonempty interior in a
Euclidean space of dimension `k ≥ 1` lies, for some orthonormal basis `b` and point `v₀ ∈ K`, in the
box `{x | |⟪bⱼ, x - v₀⟫| ≤ dⱼ}` with `0 < dⱼ ≤ diam K` and `∏ dⱼ ≤ kᵏ · vol K`. -/
theorem Convex.exists_boundingBox [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (hk : finrank ℝ E = k) (hk0 : 0 < k) {K : Set E} (hKc : Convex ℝ K)
    (hK : IsCompact K) (hKi : (interior K).Nonempty) :
    ∃ (b : OrthonormalBasis (Fin k) ℝ E) (v₀ : E) (d : Fin k → ℝ), v₀ ∈ K ∧ (∀ j, 0 < d j) ∧
      (∀ j, d j ≤ diam K) ∧ (∀ x ∈ K, ∀ j, |⟪b j, x - v₀⟫_ℝ| ≤ d j) ∧
      ENNReal.ofReal (∏ j, d j) ≤ (k : ENNReal) ^ k * volume K := by
  obtain ⟨v₀, hv₀⟩ : K.Nonempty := hKi.mono interior_subset
  obtain ⟨u, huK, hu⟩ := exists_greedy_seq (K := (· - v₀) '' K) (hK.image (by fun_prop))
    ⟨_, mem_image_of_mem _ hv₀⟩
  choose w hwK hwu using huK
  have hKi' : (interior ((· - v₀) '' K)).Nonempty := by
    obtain ⟨x, hx⟩ := hKi
    exact ⟨x - v₀, (Homeomorph.subRight v₀).isOpenMap.image_interior_subset K ⟨x, hx, rfl⟩⟩
  have hkc : finrank ℝ E = Fintype.card (Fin k) := by simp [hk]
  have hgs := gramSchmidt_ne_zero_of_greedy hk hKi' hu
  refine ⟨gramSchmidtOrthonormalBasis hkc fun i : Fin k ↦ u i, v₀,
    fun j ↦ ‖gramSchmidt ℝ (fun i : Fin k ↦ u i) j‖, hv₀, fun j ↦ norm_pos_iff.2 (hgs j),
    fun j ↦ ?_, fun x hx j ↦ abs_inner_le_norm_gramSchmidt_of_greedy hkc j
      (hu j _ (mem_image_of_mem _ hx)), ?_⟩
  · calc _ ≤ ‖u j‖ := norm_gramSchmidt_le _ j
      _ = dist (w j) v₀ := by rw [dist_eq_norm, ← hwu]
      _ ≤ diam K := dist_le_diam_of_mem hK.isBounded (hwK j) hv₀
  · have hP := vadd_parallelepiped_subset hKc hk0 hv₀ fun i : Fin k ↦ hwK i
    simp only [hwu] at hP
    grw [← hP, measure_vadd, volume_parallelepiped_smul hkc, abs_inv, Nat.abs_cast,
      ← ENNReal.ofReal_eq_natCast_pow_mul_ofReal hk0.ne']
