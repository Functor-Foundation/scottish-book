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

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Orthogonal sequences adapted to an unbounded functional

Let `V` be a dense subspace of a real inner product space `E`, let `ℓ : E →ₗ[ℝ] ℝ` be a linear
functional that is unbounded on `V` in the strong sense that `ℓ q = 1` for vectors `q ∈ V` of
arbitrarily small norm, and let `f ∈ E \ V`. Then every sequence in `V` lies in the span of an
orthogonal sequence of nonzero vectors of `V` each of which is either in `ker ℓ` or orthogonal
to `f`.

The construction adds two vectors at a time. Given a finite-dimensional `W ≤ V` and a new vector
`p`, it takes the component `x` of `p` orthogonal to `W` and a vector `y ⟂ W, x` with
`⟪f, y⟫ ℓ y = -⟪f, x⟫ ℓ x ‖y‖² / ‖x‖²` (a quadratic condition solved with a vector of small norm
and large `ℓ`). In the plane spanned by `x` and `y` the projection `s` of `f` and the vector `r`
representing `ℓ` are then orthogonal, `ℓ s = 0` and `⟪f, r⟫ = 0`.

The result is used for Problem 154 of the Scottish Book (an orthogonal system closed in `C[0, 1]`
without spectrum-preserving uniform approximation), with `ℓ` the evaluation at `0`.

## Main results

* `AdaptedOrthogonal.exists_orthogonal_seq`: the orthogonal sequence described above.
* `AdaptedOrthogonal.exists_pair_of_quadratic`: the plane step, an orthogonal pair `(r, s)` in
  `span {x, y}` with `⟪f, r⟫ = 0`, `ℓ s = 0` and `x ∈ span {r, s}`.
* `AdaptedOrthogonal.exists_mem_eq_one_norm_lt_of_approx`: in any real normed space, if a linear
  functional takes the value `1` at points of arbitrarily small norm and a map `T` moves the
  functional and the norm only boundedly, the same holds on the target submodule of `T`.
  `AdaptedOrthogonal.exists_small` applies it to `q ↦ x - ⟪f, x⟫ • z` with `x = q - P_W q`,
  bounded by `Submodule.norm_sub_starProjection_le`, `Submodule.exists_abs_map_starProjection_le`,
  `norm_sub_inner_smul_le` and `abs_map_sub_inner_smul_sub_le`.
* `exists_mul_sq_add_add_eq_zero`: the real quadratic `a t² + t + b` has a root when `4ab ≤ 1`;
  with `norm_add_smul_sq_of_inner_eq_zero` (`‖u + t • v‖² = ‖u‖² + t² ‖v‖²` for `u ⟂ v`) it
  solves the quadratic condition in `AdaptedOrthogonal.exists_quadratic`.
* `inner_smul_add_smul_of_inner_eq_zero` (`⟪a₁ x + b₁ y, a₂ x + b₂ y⟫ = a₁ a₂ ‖x‖² + b₁ b₂ ‖y‖²`
  for `x ⟂ y`) and `smul_add_smul_ne_zero_of_inner_eq_zero` (`a x + b y ≠ 0` for `x ⟂ y`, `y ≠ 0`,
  `b ≠ 0`) are the plane computations behind `AdaptedOrthogonal.exists_pair_of_quadratic`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Submodule

/-- The quadratic `a t² + t + b` has a real root as soon as `4ab ≤ 1` (including `a = 0`). -/
theorem exists_mul_sq_add_add_eq_zero {a b : ℝ} (h : 4 * a * b ≤ 1) :
    ∃ t : ℝ, a * t ^ 2 + t + b = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨-b, by ring⟩
  obtain ⟨t, ht⟩ := exists_quadratic_eq_zero ha ⟨√(discrim a 1 b), by
    rw [Real.mul_self_sqrt (by rw [discrim]; linarith)]⟩
  exact ⟨t, by linear_combination ht⟩

/-- **Pythagoras along a line**: if `⟪u, v⟫ = 0`, then `‖u + t • v‖² = ‖u‖² + t² ‖v‖²`. -/
theorem norm_add_smul_sq_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (huv : ⟪u, v⟫ = 0) (t : ℝ) :
    ‖u + t • v‖ ^ 2 = ‖u‖ ^ 2 + t ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, huv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- For orthogonal `x`, `y`, the inner product of `a₁ • x + b₁ • y` and `a₂ • x + b₂ • y` is
`a₁ a₂ ‖x‖² + b₁ b₂ ‖y‖²`. -/
theorem inner_smul_add_smul_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hxy : ⟪x, y⟫ = 0) (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪a₁ • x + b₁ • y, a₂ • x + b₂ • y⟫ = a₁ * a₂ * ‖x‖ ^ 2 + b₁ * b₂ * ‖y‖ ^ 2 := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hxy, real_inner_comm x y]
  ring

/-- For orthogonal `x`, `y` with `y ≠ 0`, the vector `a • x + b • y` is nonzero as soon as
`b ≠ 0`. -/
theorem smul_add_smul_ne_zero_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hxy : ⟪x, y⟫ = 0) (hy : y ≠ 0) (a : ℝ) {b : ℝ}
    (hb : b ≠ 0) : a • x + b • y ≠ 0 := by
  intro h
  have := inner_smul_add_smul_of_inner_eq_zero hxy a b 0 1
  rw [h, inner_zero_left] at this
  exact mul_ne_zero hb (pow_ne_zero 2 (norm_ne_zero_iff.2 hy)) (by linear_combination -this)

/-- Correcting `x` along `z` to kill `⟪f, x⟫` costs at most a factor `1 + ‖f‖ ‖z‖`: if
`‖x‖ ≤ ‖q‖`, then `‖x - ⟪f, x⟫ • z‖ ≤ (1 + ‖f‖ ‖z‖) ‖q‖`. -/
theorem norm_sub_inner_smul_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f z : E) {x q : E} (hx : ‖x‖ ≤ ‖q‖) : ‖x - ⟪f, x⟫ • z‖ ≤ (1 + ‖f‖ * ‖z‖) * ‖q‖ :=
  calc ‖x - ⟪f, x⟫ • z‖ ≤ ‖x‖ + |⟪f, x⟫| * ‖z‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_sub_le _ _
    _ ≤ ‖q‖ + ‖f‖ * ‖q‖ * ‖z‖ := by
        gcongr; exact (abs_real_inner_le_norm _ _).trans (by gcongr)
    _ = (1 + ‖f‖ * ‖z‖) * ‖q‖ := by ring

/-- Correcting `x` along `z` to kill `⟪f, x⟫` moves a linear functional `ℓ` by at most
`‖f‖ |ℓ z| ‖q‖` when `‖x‖ ≤ ‖q‖`: if `|ℓ x - ℓ q| ≤ C ‖q‖`, then
`|ℓ (x - ⟪f, x⟫ • z) - ℓ q| ≤ (C + ‖f‖ |ℓ z|) ‖q‖`. -/
theorem abs_map_sub_inner_smul_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℓ : E →ₗ[ℝ] ℝ) (f z : E) {x q : E} {C : ℝ} (hx : ‖x‖ ≤ ‖q‖)
    (hℓ : |ℓ x - ℓ q| ≤ C * ‖q‖) : |ℓ (x - ⟪f, x⟫ • z) - ℓ q| ≤ (C + ‖f‖ * |ℓ z|) * ‖q‖ := by
  have hfx : |⟪f, x⟫| ≤ ‖f‖ * ‖q‖ := (abs_real_inner_le_norm _ _).trans (by gcongr)
  rw [map_sub, map_smul, smul_eq_mul, sub_right_comm]
  calc |ℓ x - ℓ q - ⟪f, x⟫ * ℓ z| ≤ |ℓ x - ℓ q| + |⟪f, x⟫| * |ℓ z| :=
        (abs_sub _ _).trans_eq (by rw [abs_mul])
    _ ≤ C * ‖q‖ + ‖f‖ * ‖q‖ * |ℓ z| := by gcongr
    _ = (C + ‖f‖ * |ℓ z|) * ‖q‖ := by ring

/-- The component of `q` orthogonal to a subspace `K` is no longer than `q`. -/
theorem Submodule.norm_sub_starProjection_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Submodule ℝ E) [K.HasOrthogonalProjection] (q : E) :
    ‖q - K.starProjection q‖ ≤ ‖q‖ := by
  rw [← starProjection_orthogonal_val]; exact Kᗮ.norm_starProjection_apply_le q

/-- A linear functional composed with the orthogonal projection onto a finite-dimensional
subspace `W` is bounded: `|ℓ (W.starProjection q)| ≤ C ‖q‖` for some `C`. -/
theorem Submodule.exists_abs_map_starProjection_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : Submodule ℝ E) [FiniteDimensional ℝ W] (ℓ : E →ₗ[ℝ] ℝ) :
    ∃ C, ∀ q, |ℓ (W.starProjection q)| ≤ C * ‖q‖ := by
  let M : E →L[ℝ] ℝ := (LinearMap.toContinuousLinearMap (ℓ.domRestrict W)).comp
    W.orthogonalProjectionOnto
  exact ⟨‖M‖, fun q ↦ by rw [← Real.norm_eq_abs]; exact M.le_opNorm q⟩

namespace AdaptedOrthogonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {ℓ : E →ₗ[ℝ] ℝ} {f : E}

/-- If `f ∉ V` and `V` is dense, then `⟪f, ·⟫` does not vanish on `V ∩ Wᗮ` for finite-dimensional
`W ≤ V`. -/
theorem exists_mem_orthogonal_inner_eq_one (hV : Dense (V : Set E)) (hf : f ∉ V)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (hW : W ≤ V) :
    ∃ z ∈ V, z ∈ Wᗮ ∧ ⟪f, z⟫ = 1 := by
  by_contra! h
  have h0 : ∀ q ∈ (V : Set E), ⟪f - W.starProjection f, q⟫ = 0 := by
    intro q hq
    have hz : q - W.starProjection q ∈ V := V.sub_mem hq (hW (W.starProjection_apply_mem q))
    have hzW : q - W.starProjection q ∈ Wᗮ := W.sub_starProjection_mem_orthogonal q
    have h1 : ⟪f, q - W.starProjection q⟫ = 0 := by
      by_contra hne
      apply h ((⟪f, q - W.starProjection q⟫)⁻¹ • (q - W.starProjection q)) (V.smul_mem _ hz)
        (Wᗮ.smul_mem _ hzW)
      rw [inner_smul_right, inv_mul_cancel₀ hne]
    rw [inner_sub_left, W.inner_starProjection_left_eq_right]
    rw [inner_sub_right] at h1
    linarith
  have hall : ∀ q, ⟪f - W.starProjection f, q⟫ = 0 := by
    intro q
    have hc : IsClosed {q : E | ⟪f - W.starProjection f, q⟫ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    exact hc.closure_subset_iff.2 h0 (hV.closure_eq ▸ Set.mem_univ q)
  have := hall (f - W.starProjection f)
  rw [inner_self_eq_zero, sub_eq_zero] at this
  exact hf (this ▸ hW (W.starProjection_apply_mem f))

/-- If `C * x` is to be made smaller than `a`, it suffices that `0 ≤ x < a / (|C| + 1)`. -/
theorem mul_lt_of_lt_div_abs_add_one {C x a : ℝ} (hx : 0 ≤ x) (h : x < a / (|C| + 1)) :
    C * x < a := by
  have hC : 0 < |C| + 1 := by positivity
  calc C * x ≤ |C| * x := mul_le_mul_of_nonneg_right (le_abs_self C) hx
    _ ≤ (|C| + 1) * x := by nlinarith
    _ < a := by rwa [lt_div_iff₀ hC, mul_comm] at h

/-- **Normalising an approximate solution.** Suppose `ℓ` takes the value `1` at points of `V` of
arbitrarily small norm, and `T` sends `V` into a submodule `S`, moving `ℓ` by at most `C ‖q‖` and
enlarging norms by at most the factor `D`. Then `ℓ` takes the value `1` at points of `S` of
arbitrarily small norm. -/
theorem exists_mem_eq_one_norm_lt_of_approx {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ℓ : F →ₗ[ℝ] ℝ} {V : Set F} {S : Submodule ℝ F}
    (hS : ∀ ε > 0, ∃ q ∈ V, ‖q‖ < ε ∧ ℓ q = 1) {T : F → F} {C D : ℝ}
    (hT : ∀ q ∈ V, T q ∈ S) (hTℓ : ∀ q ∈ V, |ℓ (T q) - ℓ q| ≤ C * ‖q‖)
    (hTn : ∀ q ∈ V, ‖T q‖ ≤ D * ‖q‖) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v ∈ S, ℓ v = 1 ∧ ‖v‖ < δ := by
  obtain ⟨q, hqV, hqn, hq1⟩ :=
    hS (min (1 / 2 / (|C| + 1)) (δ / 2 / (|D| + 1))) (by positivity)
  have hC := mul_lt_of_lt_div_abs_add_one (norm_nonneg q) (hqn.trans_le (min_le_left _ _))
  have hD := mul_lt_of_lt_div_abs_add_one (norm_nonneg q) (hqn.trans_le (min_le_right _ _))
  have hl : 1 / 2 ≤ ℓ (T q) := by
    have := (abs_le.1 ((hTℓ q hqV).trans hC.le)).1
    linarith
  have hlpos : 0 < ℓ (T q) := by linarith
  refine ⟨(ℓ (T q))⁻¹ • T q, S.smul_mem _ (hT q hqV), ?_, ?_⟩
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlpos.ne']
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlpos]
    have h1 : (ℓ (T q))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hlpos (by norm_num)]; linarith
    calc (ℓ (T q))⁻¹ * ‖T q‖ ≤ 2 * (D * ‖q‖) := by gcongr; exact hTn q hqV
      _ < δ := by linarith

/-- Vectors of `V ∩ Wᗮ` orthogonal to `f`, with `ℓ = 1` and arbitrarily small norm. -/
theorem exists_small (hV : Dense (V : Set E)) (hf : f ∉ V)
    (hS : ∀ ε > 0, ∃ q ∈ V, ‖q‖ < ε ∧ ℓ q = 1)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (hW : W ≤ V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v ∈ V, v ∈ Wᗮ ∧ ⟪f, v⟫ = 0 ∧ ℓ v = 1 ∧ ‖v‖ < δ := by
  obtain ⟨z, hzV, hzW, hfz⟩ := exists_mem_orthogonal_inner_eq_one hV hf W hW
  obtain ⟨C, hC⟩ := W.exists_abs_map_starProjection_le ℓ
  set T : E → E := fun q ↦ (q - W.starProjection q) - ⟪f, q - W.starProjection q⟫ • z
  have hT : ∀ q ∈ V, T q ∈ V ⊓ Wᗮ ⊓ (ℝ ∙ f)ᗮ := fun q hq ↦
    ⟨⟨V.sub_mem (V.sub_mem hq (hW (W.starProjection_apply_mem q))) (V.smul_mem _ hzV),
      Wᗮ.sub_mem (W.sub_starProjection_mem_orthogonal q) (Wᗮ.smul_mem _ hzW)⟩,
      mem_orthogonal_singleton_iff_inner_right.2 (by
        rw [inner_sub_right, inner_smul_right, hfz, mul_one, sub_self])⟩
  have hTℓ : ∀ q ∈ V, |ℓ (T q) - ℓ q| ≤ (C + ‖f‖ * |ℓ z|) * ‖q‖ := fun q _ ↦
    abs_map_sub_inner_smul_sub_le ℓ f z (W.norm_sub_starProjection_le q)
      (by rw [map_sub, sub_sub_cancel_left, abs_neg]; exact hC q)
  obtain ⟨v, ⟨⟨hvV, hvW⟩, hvf⟩, hv1, hvn⟩ := exists_mem_eq_one_norm_lt_of_approx hS hT hTℓ
    (fun q _ ↦ norm_sub_inner_smul_le f z (W.norm_sub_starProjection_le q)) hδ
  exact ⟨v, hvV, hvW, mem_orthogonal_singleton_iff_inner_right.1 hvf, hv1, hvn⟩

/-- A vector of `V ∩ Wᗮ` in `ker ℓ` with `⟪f, u⟫ = 1`. -/
theorem exists_ker (hV : Dense (V : Set E)) (hf : f ∉ V)
    (hS : ∀ ε > 0, ∃ q ∈ V, ‖q‖ < ε ∧ ℓ q = 1)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (hW : W ≤ V) :
    ∃ u ∈ V, u ∈ Wᗮ ∧ ℓ u = 0 ∧ ⟪f, u⟫ = 1 := by
  obtain ⟨z, hzV, hzW, hfz⟩ := exists_mem_orthogonal_inner_eq_one hV hf W hW
  obtain ⟨w, hwV, hwW, hfw, hlw, -⟩ := exists_small hV hf hS W hW one_pos
  refine ⟨z - ℓ z • w, V.sub_mem hzV (V.smul_mem _ hwV), Wᗮ.sub_mem hzW (Wᗮ.smul_mem _ hwW),
    ?_, ?_⟩
  · rw [map_sub, map_smul, hlw, smul_eq_mul, mul_one, sub_self]
  · rw [inner_sub_right, inner_smul_right, hfz, hfw, mul_zero, sub_zero]

/-- A vector `y` of `V ∩ Wᗮ` with `⟪f, y⟫ = 1` and `ℓ y = -c ‖y‖²`, for any `c`. -/
theorem exists_quadratic (hV : Dense (V : Set E)) (hf : f ∉ V)
    (hS : ∀ ε > 0, ∃ q ∈ V, ‖q‖ < ε ∧ ℓ q = 1)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (hW : W ≤ V) (c : ℝ) :
    ∃ y ∈ V, y ∈ Wᗮ ∧ ⟪f, y⟫ = 1 ∧ ℓ y = -c * ‖y‖ ^ 2 := by
  obtain ⟨u, huV, huW, hlu, hfu⟩ := exists_ker hV hf hS W hW
  have hW' : W ⊔ span ℝ {u} ≤ V := sup_le hW ((span_singleton_le_iff_mem _ _).2 huV)
  obtain ⟨v, hvV, hvW', hfv, hlv, hvn⟩ := exists_small hV hf hS (W ⊔ span ℝ {u}) hW'
    (δ := 1 / (2 * |c| * ‖u‖ + 1)) (by positivity)
  have huv : ⟪u, v⟫ = 0 :=
    inner_right_of_mem_orthogonal (mem_sup_right (mem_span_singleton_self u)) hvW'
  rw [lt_div_iff₀ (by positivity)] at hvn
  have h4 : 4 * (c * ‖v‖ ^ 2) * (c * ‖u‖ ^ 2) = (2 * |c| * ‖u‖ * ‖v‖) ^ 2 := by
    linear_combination (-4 * ‖u‖ ^ 2 * ‖v‖ ^ 2) * sq_abs c
  obtain ⟨t, ht⟩ := exists_mul_sq_add_add_eq_zero
    (h4.trans_le (pow_le_one₀ (by positivity) (by nlinarith [norm_nonneg v])))
  refine ⟨u + t • v, V.add_mem huV (V.smul_mem _ hvV),
    Wᗮ.add_mem huW (Wᗮ.smul_mem _ (orthogonal_le le_sup_left hvW')), ?_, ?_⟩
  · rw [inner_add_right, inner_smul_right, hfu, hfv, mul_zero, add_zero]
  · rw [map_add, map_smul, hlu, hlv, norm_add_smul_sq_of_inner_eq_zero huv, smul_eq_mul]
    linear_combination ht

/-- The pair `(a, b)` is a valid step after `W` for the new vector `p`: both are nonzero vectors of
`V ∩ Wᗮ`, orthogonal to each other, each lies in `ker ℓ` or is orthogonal to `f`, and `p` lies in
`W ⊔ span {a, b}`. -/
def IsAdaptedPair (V : Submodule ℝ E) (ℓ : E →ₗ[ℝ] ℝ) (f : E) (W : Submodule ℝ E) (p a b : E) :
    Prop :=
  a ∈ V ∧ b ∈ V ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ∈ Wᗮ ∧ b ∈ Wᗮ ∧ ⟪a, b⟫ = 0 ∧
    (ℓ a = 0 ∨ ⟪f, a⟫ = 0) ∧ (ℓ b = 0 ∨ ⟪f, b⟫ = 0) ∧ p ∈ W ⊔ span ℝ {a, b}

/-- Every vector `p` lies in `W ⊔ span {p - W.starProjection p}`. -/
theorem _root_.Submodule.mem_sup_span_singleton_sub_starProjection (W : Submodule ℝ E)
    [W.HasOrthogonalProjection] (p : E) : p ∈ W ⊔ span ℝ {p - W.starProjection p} := by
  have h := add_mem (mem_sup_left (W.starProjection_apply_mem p))
    (mem_sup_right (mem_span_singleton_self (p - W.starProjection p)) :
      p - W.starProjection p ∈ W ⊔ span ℝ {p - W.starProjection p})
  rwa [add_sub_cancel] at h

/-- The first vector of a step: a nonzero `x ∈ V ∩ Wᗮ` with `p ∈ W ⊔ span {x}`. -/
theorem exists_mem_orthogonal_mem_sup_span (hV : Dense (V : Set E)) (hf : f ∉ V)
    (hS : ∀ ε > 0, ∃ q ∈ V, ‖q‖ < ε ∧ ℓ q = 1)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (hW : W ≤ V) {p : E} (hp : p ∈ V) :
    ∃ x ∈ V, x ∈ Wᗮ ∧ x ≠ 0 ∧ p ∈ W ⊔ span ℝ {x} := by
  by_cases hg : p - W.starProjection p = 0
  · obtain ⟨u, huV, huW, -, hfu⟩ := exists_ker hV hf hS W hW
    refine ⟨u, huV, huW, ?_, ?_⟩
    · rintro rfl; simp at hfu
    · rw [sub_eq_zero] at hg
      exact mem_sup_left (hg ▸ W.starProjection_apply_mem p)
  · exact ⟨_, V.sub_mem hp (hW (W.starProjection_apply_mem p)),
      W.sub_starProjection_mem_orthogonal p, hg, mem_sup_span_singleton_sub_starProjection W p⟩

/-- If `r = a₁ • x + b₁ • y` and `s = a₂ • x + b₂ • y` are orthogonal, `s ≠ 0` and `b₁ ≠ 0`, then
`x ∈ span {r, s}`. -/
theorem mem_span_pair_of_inner_eq_zero {x y : E} {a₁ b₁ a₂ b₂ : ℝ}
    (h : ⟪a₁ • x + b₁ • y, a₂ • x + b₂ • y⟫ = 0) (hb₁ : b₁ ≠ 0) (hs : a₂ • x + b₂ • y ≠ 0) :
    x ∈ span ℝ {a₁ • x + b₁ • y, a₂ • x + b₂ • y} := by
  set d := b₂ * a₁ - b₁ * a₂ with hd
  have hcomb : b₂ • (a₁ • x + b₁ • y) - b₁ • (a₂ • x + b₂ • y) = d • x := by
    rw [hd]; module
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hcomb
    have := congrArg (fun z => ⟪z, a₂ • x + b₂ • y⟫) hcomb
    simp only [inner_sub_left, real_inner_smul_left, h, inner_zero_left, mul_zero,
      zero_sub, neg_eq_zero] at this
    rcases mul_eq_zero.1 this with h | h
    · exact hb₁ h
    · exact hs (inner_self_eq_zero.1 h)
  have hmem : d⁻¹ • (b₂ • (a₁ • x + b₁ • y) - b₁ • (a₂ • x + b₂ • y)) ∈
      span ℝ {a₁ • x + b₁ • y, a₂ • x + b₂ • y} :=
    smul_mem _ _ (sub_mem (smul_mem _ _ (subset_span (Set.mem_insert _ _)))
      (smul_mem _ _ (subset_span (Set.mem_insert_of_mem _ rfl))))
  rwa [hcomb, smul_smul, inv_mul_cancel₀ hd0, one_smul] at hmem

/-- The plane step: if `x ⟂ y` are nonzero, `⟪f, y⟫ = 1` and `ℓ y = -c ‖y‖²` with
`c = ⟪f, x⟫ ℓ x / ‖x‖² ≠ 0`, then the plane spanned by `x` and `y` contains orthogonal nonzero
vectors `r`, `s` with `⟪f, r⟫ = 0`, `ℓ s = 0` and `x ∈ span {r, s}`. -/
theorem exists_pair_of_quadratic {x y : E} (hxy : ⟪x, y⟫ = 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hfy : ⟪f, y⟫ = 1) (hly : ℓ y = -(⟪f, x⟫ * ℓ x / ‖x‖ ^ 2) * ‖y‖ ^ 2)
    (hc0 : ⟪f, x⟫ * ℓ x / ‖x‖ ^ 2 ≠ 0) :
    ∃ r s, r ∈ span ℝ {x, y} ∧ s ∈ span ℝ {x, y} ∧ r ≠ 0 ∧ s ≠ 0 ∧ ⟪r, s⟫ = 0 ∧
      ⟪f, r⟫ = 0 ∧ ℓ s = 0 ∧ x ∈ span ℝ {r, s} := by
  have hxn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx0)
  have hyn : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hy0)
  have hrs : ⟪(ℓ x / ‖x‖ ^ 2) • x + (-(⟪f, x⟫ * ℓ x / ‖x‖ ^ 2)) • y,
      (⟪f, x⟫ / ‖x‖ ^ 2) • x + (1 / ‖y‖ ^ 2) • y⟫ = 0 := by
    rw [inner_smul_add_smul_of_inner_eq_zero hxy]
    field_simp
    ring
  have hs0 := smul_add_smul_ne_zero_of_inner_eq_zero hxy hy0 (⟪f, x⟫ / ‖x‖ ^ 2)
    (one_div_ne_zero hyn)
  refine ⟨_, _, mem_span_pair.2 ⟨_, _, rfl⟩, mem_span_pair.2 ⟨_, _, rfl⟩,
    smul_add_smul_ne_zero_of_inner_eq_zero hxy hy0 _ (neg_ne_zero.2 hc0), hs0, hrs, ?_, ?_,
    mem_span_pair_of_inner_eq_zero hrs (neg_ne_zero.2 hc0) hs0⟩
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hfy]
    field_simp
    ring
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hly]
    field_simp
    ring

/-- A valid pair exists after every finite-dimensional `W ≤ V`, for every new vector `p ∈ V`. -/
theorem exists_isAdaptedPair (hV : Dense (V : Set E)) (hf : f ∉ V)
    (hS : ∀ ε > 0, ∃ q ∈ V, ‖q‖ < ε ∧ ℓ q = 1)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (hW : W ≤ V) {p : E} (hp : p ∈ V) :
    ∃ a b, IsAdaptedPair V ℓ f W p a b := by
  obtain ⟨x, hxV, hxW, hx0, hpx⟩ := exists_mem_orthogonal_mem_sup_span hV hf hS W hW hp
  have hW' : W ⊔ span ℝ {x} ≤ V := sup_le hW ((span_singleton_le_iff_mem _ _).2 hxV)
  obtain ⟨y, hyV, hyW', hfy, hly⟩ :=
    exists_quadratic hV hf hS (W ⊔ span ℝ {x}) hW' (⟪f, x⟫ * ℓ x / ‖x‖ ^ 2)
  have hyW : y ∈ Wᗮ := orthogonal_le le_sup_left hyW'
  have hxy : ⟪x, y⟫ = 0 :=
    inner_right_of_mem_orthogonal (mem_sup_right (mem_span_singleton_self x)) hyW'
  have hy0 : y ≠ 0 := by rintro rfl; simp at hfy
  by_cases hc0 : ⟪f, x⟫ * ℓ x / ‖x‖ ^ 2 = 0
  · refine ⟨x, y, hxV, hyV, hx0, hy0, hxW, hyW, hxy, ?_, Or.inl (by rw [hly, hc0]; ring),
      SetLike.le_def.1 (sup_le_sup_left (span_mono
        (Set.singleton_subset_iff.2 (Set.mem_insert _ _))) W) hpx⟩
    rw [div_eq_zero_iff, mul_eq_zero] at hc0
    exact (hc0.resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 hx0))).symm
  obtain ⟨r, s, hr, hs, hr0, hs0, hrs, hfr, hls, hxrs⟩ :=
    exists_pair_of_quadratic hxy hx0 hy0 hfy hly hc0
  have hle : ∀ K : Submodule ℝ E, x ∈ K → y ∈ K → span ℝ {x, y} ≤ K := fun K hx hy =>
    span_le.2 (Set.insert_subset_iff.2 ⟨hx, Set.singleton_subset_iff.2 hy⟩)
  exact ⟨r, s, hle V hxV hyV hr, hle V hxV hyV hs, hr0, hs0, hle _ hxW hyW hr,
    hle _ hxW hyW hs, hrs, Or.inr hfr, Or.inl hls,
    SetLike.le_def.1 (sup_le_sup_left ((span_singleton_le_iff_mem _ _).2 hxrs) W) hpx⟩

open Classical in
/-- The pair added after `W` for the new vector `p` (junk `(0, 0)` when no valid pair exists). -/
noncomputable def adaptedPair (V : Submodule ℝ E) (ℓ : E →ₗ[ℝ] ℝ) (f : E) (W : Submodule ℝ E)
    (p : E) : E × E :=
  if h : ∃ a b, IsAdaptedPair V ℓ f W p a b then (h.choose, h.choose_spec.choose) else (0, 0)

/-- Under the hypotheses of `exists_isAdaptedPair`, `adaptedPair` is a valid pair. -/
theorem isAdaptedPair_adaptedPair (hV : Dense (V : Set E)) (hf : f ∉ V)
    (hS : ∀ ε > 0, ∃ q ∈ V, ‖q‖ < ε ∧ ℓ q = 1)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (hW : W ≤ V) {p : E} (hp : p ∈ V) :
    IsAdaptedPair V ℓ f W p (adaptedPair V ℓ f W p).1 (adaptedPair V ℓ f W p).2 := by
  have h := exists_isAdaptedPair hV hf hS W hW hp
  simp only [adaptedPair, dif_pos h]
  exact h.choose_spec.choose_spec

/-- The span of the pairs added for `p 0, …, p (k - 1)`. -/
noncomputable def pairSpan (V : Submodule ℝ E) (ℓ : E →ₗ[ℝ] ℝ) (f : E) (p : ℕ → E) :
    ℕ → Submodule ℝ E
  | 0 => ⊥
  | k + 1 => pairSpan V ℓ f p k ⊔
      span ℝ {(adaptedPair V ℓ f (pairSpan V ℓ f p k) (p k)).1,
        (adaptedPair V ℓ f (pairSpan V ℓ f p k) (p k)).2}

/-- The resulting sequence: the pair added for `p k` sits at the indices `2 k` and `2 k + 1`. -/
noncomputable def adaptedSeq (V : Submodule ℝ E) (ℓ : E →ₗ[ℝ] ℝ) (f : E) (p : ℕ → E) (n : ℕ) :
    E :=
  if n % 2 = 0 then (adaptedPair V ℓ f (pairSpan V ℓ f p (n / 2)) (p (n / 2))).1
  else (adaptedPair V ℓ f (pairSpan V ℓ f p (n / 2)) (p (n / 2))).2

/-- Each `pairSpan` is finite-dimensional. -/
theorem finiteDimensional_pairSpan (V : Submodule ℝ E) (ℓ : E →ₗ[ℝ] ℝ) (f : E) (p : ℕ → E)
    (k : ℕ) : FiniteDimensional ℝ (pairSpan V ℓ f p k) := by
  induction k with
  | zero => exact finiteDimensional_bot ℝ E
  | succ k ih =>
    have : FiniteDimensional ℝ (span ℝ {(adaptedPair V ℓ f (pairSpan V ℓ f p k) (p k)).1,
        (adaptedPair V ℓ f (pairSpan V ℓ f p k) (p k)).2}) :=
      FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
    exact Submodule.finiteDimensional_sup _ _

instance (V : Submodule ℝ E) (ℓ : E →ₗ[ℝ] ℝ) (f : E) (p : ℕ → E) (k : ℕ) :
    FiniteDimensional ℝ (pairSpan V ℓ f p k) := finiteDimensional_pairSpan V ℓ f p k

section
variable (hV : Dense (V : Set E)) (hf : f ∉ V) (hS : ∀ ε > 0, ∃ q ∈ V, ‖q‖ < ε ∧ ℓ q = 1)
  {p : ℕ → E} (hp : ∀ n, p n ∈ V)
include hV hf hS hp

/-- Every `pairSpan` lies in `V`. -/
theorem pairSpan_le (k : ℕ) : pairSpan V ℓ f p k ≤ V := by
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    have hg := isAdaptedPair_adaptedPair hV hf hS _ ih (hp k)
    exact sup_le ih (span_le.2 (Set.insert_subset hg.1 (Set.singleton_subset_iff.2 hg.2.1)))

/-- The pair added at step `k` is valid after `pairSpan V ℓ f p k`. -/
theorem isAdaptedPair_pairSpan (k : ℕ) :
    IsAdaptedPair V ℓ f (pairSpan V ℓ f p k) (p k) (adaptedPair V ℓ f (pairSpan V ℓ f p k) (p k)).1
      (adaptedPair V ℓ f (pairSpan V ℓ f p k) (p k)).2 :=
  isAdaptedPair_adaptedPair hV hf hS _ (pairSpan_le hV hf hS hp k) (hp k)

omit hV hf hS hp in
theorem pairSpan_mono : Monotone (pairSpan V ℓ f p) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

omit hV hf hS hp in
theorem adaptedSeq_mem_pairSpan_succ (n : ℕ) :
    adaptedSeq V ℓ f p n ∈ pairSpan V ℓ f p (n / 2 + 1) := by
  simp only [pairSpan]
  apply mem_sup_right
  apply subset_span
  unfold adaptedSeq
  split_ifs
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ rfl

theorem adaptedSeq_mem_orthogonal (n : ℕ) :
    adaptedSeq V ℓ f p n ∈ (pairSpan V ℓ f p (n / 2))ᗮ := by
  have hg := isAdaptedPair_pairSpan hV hf hS hp (n / 2)
  unfold adaptedSeq
  split_ifs
  · exact hg.2.2.2.2.1
  · exact hg.2.2.2.2.2.1

theorem adaptedSeq_mem (n : ℕ) : adaptedSeq V ℓ f p n ∈ V := by
  have hg := isAdaptedPair_pairSpan hV hf hS hp (n / 2)
  unfold adaptedSeq
  split_ifs
  · exact hg.1
  · exact hg.2.1

theorem adaptedSeq_ne_zero (n : ℕ) : adaptedSeq V ℓ f p n ≠ 0 := by
  have hg := isAdaptedPair_pairSpan hV hf hS hp (n / 2)
  unfold adaptedSeq
  split_ifs
  · exact hg.2.2.1
  · exact hg.2.2.2.1

theorem adaptedSeq_dichotomy (n : ℕ) :
    ℓ (adaptedSeq V ℓ f p n) = 0 ∨ ⟪f, adaptedSeq V ℓ f p n⟫ = 0 := by
  have hg := isAdaptedPair_pairSpan hV hf hS hp (n / 2)
  unfold adaptedSeq
  split_ifs
  · exact hg.2.2.2.2.2.2.2.1
  · exact hg.2.2.2.2.2.2.2.2.1

theorem adaptedSeq_inner (m n : ℕ) (hmn : m ≠ n) :
    ⟪adaptedSeq V ℓ f p m, adaptedSeq V ℓ f p n⟫ = 0 := by
  rcases lt_trichotomy (m / 2) (n / 2) with h | h | h
  · exact inner_right_of_mem_orthogonal
      (pairSpan_mono (Nat.succ_le_of_lt h) (adaptedSeq_mem_pairSpan_succ m))
      (adaptedSeq_mem_orthogonal hV hf hS hp n)
  · have hg := isAdaptedPair_pairSpan hV hf hS hp (n / 2)
    have hab := hg.2.2.2.2.2.2.1
    unfold adaptedSeq
    rw [h]
    have hm2 : m % 2 ≠ n % 2 := by
      intro h2; apply hmn; rw [← Nat.div_add_mod m 2, ← Nat.div_add_mod n 2, h, h2]
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hm2
    · exact hab
    · rw [real_inner_comm]; exact hab
    · omega
  · exact inner_left_of_mem_orthogonal
      (pairSpan_mono (Nat.succ_le_of_lt h) (adaptedSeq_mem_pairSpan_succ n))
      (adaptedSeq_mem_orthogonal hV hf hS hp m)

omit hV hf hS hp in
theorem pairSpan_le_span_adaptedSeq (k : ℕ) :
    pairSpan V ℓ f p k ≤ span ℝ (Set.range (adaptedSeq V ℓ f p)) := by
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    refine sup_le ih (span_le.2 (Set.insert_subset ?_ (Set.singleton_subset_iff.2 ?_)))
    · have : adaptedSeq V ℓ f p (2 * k) = (adaptedPair V ℓ f (pairSpan V ℓ f p k) (p k)).1 := by
        simp [adaptedSeq]
      exact subset_span ⟨2 * k, this⟩
    · have : adaptedSeq V ℓ f p (2 * k + 1) = (adaptedPair V ℓ f (pairSpan V ℓ f p k) (p k)).2 := by
        have h1 : (2 * k + 1) % 2 = 1 := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp only [adaptedSeq, h1, h2, one_ne_zero, if_false]
      exact subset_span ⟨2 * k + 1, this⟩

theorem mem_span_adaptedSeq (k : ℕ) : p k ∈ span ℝ (Set.range (adaptedSeq V ℓ f p)) :=
  pairSpan_le_span_adaptedSeq (k + 1) (SetLike.le_def.1 le_rfl (by
    have := (isAdaptedPair_pairSpan hV hf hS hp k).2.2.2.2.2.2.2.2.2
    simpa [pairSpan] using this))

end

/-- **Orthogonal sequences adapted to an unbounded functional.** If `V` is dense in `E`, `f ∉ V`
and `ℓ` takes the value `1` at vectors of `V` of arbitrarily small norm, then every sequence `p` in
`V` lies in the span of an orthogonal sequence of nonzero vectors of `V`, each of which lies in
`ker ℓ` or is orthogonal to `f`. -/
theorem exists_orthogonal_seq (hV : Dense (V : Set E)) (hf : f ∉ V)
    (hS : ∀ ε > 0, ∃ q ∈ V, ‖q‖ < ε ∧ ℓ q = 1) (p : ℕ → E) (hp : ∀ n, p n ∈ V) :
    ∃ φ : ℕ → E, (∀ n, φ n ∈ V) ∧ (∀ n, φ n ≠ 0) ∧ (∀ m n, m ≠ n → ⟪φ m, φ n⟫ = 0) ∧
      (∀ n, p n ∈ span ℝ (Set.range φ)) ∧ ∀ n, ℓ (φ n) = 0 ∨ ⟪f, φ n⟫ = 0 :=
  ⟨adaptedSeq V ℓ f p, adaptedSeq_mem hV hf hS hp, adaptedSeq_ne_zero hV hf hS hp,
    adaptedSeq_inner hV hf hS hp, mem_span_adaptedSeq hV hf hS hp, adaptedSeq_dichotomy hV hf hS hp⟩

end AdaptedOrthogonal
