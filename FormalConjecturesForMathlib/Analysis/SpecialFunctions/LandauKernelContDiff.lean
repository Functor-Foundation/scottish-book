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

public import FormalConjecturesForMathlib.Analysis.SpecialFunctions.LandauKernel
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Polynomial approximation in `Cʳ` via Landau kernels

* `HasCompactSupport.fderiv_convolution_lsmul_right`,
  `HasCompactSupport.iteratedFDeriv_convolution_lsmul_right`: the (iterated) derivative of the
  convolution `f ⋆ g` of a locally integrable scalar function `f` with a smooth compactly
  supported vector-valued `g` is `f ⋆ Dᵏ g`;
* `MvPolynomial.exists_norm_iteratedFDeriv_eval_sub_le`: a smooth compactly supported function
  on `ℝⁿ` is approximated by polynomials together with all derivatives of order `≤ r`, uniformly
  on every closed ball, assembled from `LandauKernel.exists_eventuallyEq_integral_mul_kernel`
  (a polynomial equal to a Landau convolution near a ball),
  `LandauKernel.iteratedFDeriv_integral_mul_kernel` (derivatives of a Landau convolution) and
  `LandauKernel.eventually_forall_norm_conv_iteratedFDeriv_sub_le` (uniform convergence of the
  convolutions of all derivatives of order `≤ r`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric ContinuousLinearMap
open scoped ContDiff Convolution

section Convolution

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
  [BorelSpace G] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant]

omit [CompleteSpace F] in
/-- The derivative of the convolution of a locally integrable scalar function with a `C¹`
compactly supported function is the convolution with the derivative. -/
theorem HasCompactSupport.fderiv_convolution_lsmul_right {f : G → ℝ} {g : G → F}
    (hcg : HasCompactSupport g) (hf : LocallyIntegrable f μ) (hg : ContDiff ℝ 1 g) :
    _root_.fderiv ℝ (f ⋆[lsmul ℝ ℝ, μ] g) = f ⋆[lsmul ℝ ℝ, μ] _root_.fderiv ℝ g := by
  funext x
  rw [(hcg.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf hg x).fderiv]
  simp only [convolution_def]
  congr 1 with t

/-- The `k`-th derivative of the convolution of a locally integrable scalar function with a
smooth compactly supported function is the convolution with the `k`-th derivative. -/
theorem HasCompactSupport.iteratedFDeriv_convolution_lsmul_right {f : G → ℝ} {g : G → F}
    (hcg : HasCompactSupport g) (hf : LocallyIntegrable f μ) (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    _root_.iteratedFDeriv ℝ k (f ⋆[lsmul ℝ ℝ, μ] g) =
      f ⋆[lsmul ℝ ℝ, μ] _root_.iteratedFDeriv ℝ k g := by
  induction k with
  | zero =>
    funext x
    have e := (continuousMultilinearCurryFin0 ℝ G F).symm.toLinearIsometry.integral_comp_comm
      (μ := μ) (fun t ↦ f t • g (x - t))
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, convolution_lsmul]
    simpa using e.symm
  | succ k ih =>
    have hk : ContDiff ℝ ∞ (_root_.iteratedFDeriv ℝ k g) :=
      hg.iteratedFDeriv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + k ≤ ⊤))
    rw [iteratedFDeriv_succ_eq_comp_left, ih,
      (hcg.iteratedFDeriv k).fderiv_convolution_lsmul_right hf (hk.of_le (by simp)),
      iteratedFDeriv_succ_eq_comp_left]
    funext x
    have e := LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ G) F).symm.toLinearIsometry
      (fun t ↦ f t • _root_.fderiv ℝ (_root_.iteratedFDeriv ℝ k g) (x - t))
    simp only [Function.comp_apply, convolution_lsmul]
    simpa using e.symm

end Convolution

/- ### Landau convolutions of a smooth function -/

namespace LandauKernel

variable {n : ℕ}

/-- For a smooth compactly supported `φ`, the Landau convolutions of the derivatives of `φ` of
every order `≤ r` are eventually uniformly within `η` of those derivatives. -/
theorem eventually_forall_norm_conv_iteratedFDeriv_sub_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {φ : (Fin n → ℝ) → F} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) {R : ℝ} (hR : 0 < R) {η : ℝ} (hη : 0 < η) (r : ℕ) :
    ∀ᶠ N in atTop, ∀ k ≤ r, ∀ x,
      ‖(∫ z, kernel R N z • iteratedFDeriv ℝ k φ (x - z)) - iteratedFDeriv ℝ k φ x‖ ≤ η :=
  (eventually_all_finite (Set.finite_Iic r)).2 fun k _ ↦ eventually_norm_conv_sub_le
    (hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top)) (hφc.iteratedFDeriv k) hR hη

/-- The `k`-th derivative of the Landau convolution `x ↦ ∫ z, φ (x - z) * kernel R N z` of a
smooth compactly supported `φ` is the Landau convolution of the `k`-th derivative of `φ`. -/
theorem iteratedFDeriv_integral_mul_kernel {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) {R : ℝ} (hR : 0 < R) (N k : ℕ) (x : Fin n → ℝ) :
    iteratedFDeriv ℝ k (fun x ↦ ∫ z, φ (x - z) * kernel R N z) x =
      ∫ z, kernel R N z • iteratedFDeriv ℝ k φ (x - z) := by
  have hconv : (fun x ↦ ∫ z, φ (x - z) * kernel R N z) = kernel R N ⋆[lsmul ℝ ℝ, volume] φ := by
    funext x
    rw [convolution_lsmul]
    congr 1 with t
    rw [smul_eq_mul, mul_comm]
  rw [hconv, hφc.iteratedFDeriv_convolution_lsmul_right
    ((integrable_kernel hR N).locallyIntegrable) hφ k, convolution_lsmul]

/-- For a continuous compactly supported `φ` and a radius `R₀` there is a scale `R > 0` such that,
for every `N`, some polynomial coincides with the Landau convolution
`x ↦ ∫ w, φ (x - w) * kernel R N w` near every point of the closed ball of radius `R₀`. -/
theorem exists_eventuallyEq_integral_mul_kernel {φ : (Fin n → ℝ) → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (R₀ : ℝ) :
    ∃ R > 0, ∀ N : ℕ, ∃ P : MvPolynomial (Fin n) ℝ, ∀ z ∈ closedBall (0 : Fin n → ℝ) R₀,
      (fun x ↦ MvPolynomial.eval x P) =ᶠ[𝓝 z] fun x ↦ ∫ w, φ (x - w) * kernel R N w := by
  obtain ⟨R₁, hR₁⟩ := hφc.isBounded.subset_closedBall 0
  have hφs : tsupport φ ⊆ closedBall 0 |R₁| :=
    hR₁.trans (closedBall_subset_closedBall (le_abs_self R₁))
  refine ⟨|R₀| + |R₁| + 1, by positivity, fun N ↦ ?_⟩
  obtain ⟨P, hP⟩ := exists_eqOn_conv (R := |R₀| + |R₁| + 1) (by positivity) N hφ hφs
  refine ⟨P, fun z hz ↦ ?_⟩
  have hzb : z ∈ ball (0 : Fin n → ℝ) (|R₀| + |R₁| + 1 - |R₁|) := by
    rw [mem_ball_zero_iff]
    linarith [mem_closedBall_zero_iff.1 hz, le_abs_self R₀]
  filter_upwards [isOpen_ball.mem_nhds hzb] with y hy using hP hy

end LandauKernel

/- ### Polynomial approximation -/

/-- **Polynomials approximate a smooth compactly supported function in `Cʳ`.** For a smooth
compactly supported `φ : ℝⁿ → ℝ`, every radius `R₀`, order `r` and `η > 0`, some polynomial has
all derivatives of order `≤ r` within `η` of those of `φ` on the closed ball of radius `R₀`. -/
theorem MvPolynomial.exists_norm_iteratedFDeriv_eval_sub_le {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (R₀ : ℝ) (r : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ P : MvPolynomial (Fin n) ℝ, ∀ k ≤ r, ∀ z ∈ closedBall (0 : Fin n → ℝ) R₀,
      ‖iteratedFDeriv ℝ k (fun x ↦ MvPolynomial.eval x P) z - iteratedFDeriv ℝ k φ z‖ ≤ η := by
  obtain ⟨R, hR, hP⟩ := LandauKernel.exists_eventuallyEq_integral_mul_kernel hφ.continuous hφc R₀
  obtain ⟨N, hN⟩ :=
    (LandauKernel.eventually_forall_norm_conv_iteratedFDeriv_sub_le hφ hφc hR hη r).exists
  obtain ⟨P, hP⟩ := hP N
  refine ⟨P, fun k hk z hz ↦ ?_⟩
  rw [((hP z hz).iteratedFDeriv ℝ k).eq_of_nhds,
    LandauKernel.iteratedFDeriv_integral_mul_kernel hφ hφc hR]
  exact hN k hk z
