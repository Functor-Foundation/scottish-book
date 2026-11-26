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
import FormalConjectures.ScottishBook.«151»

/-!
# Scottish Book Problem 151: a harmonic function vanishing on the edges of the cube

Proof of `ScottishBook151.scottish_book_151` with `Ω = ℝ³` and
`f x = sin (π x₀) sin (π x₁) sinh (√2 π x₂)`. Each edge of `[0,1]³` has two coordinates in
`{0, 1}`, one of which is `x₀` or `x₁`, so `f` vanishes there. The Laplacian is computed as the sum
of second derivatives along the coordinate lines: `-π² - π² + (√2 π)² = 0`.
-/

open ScottishBook151

namespace Funktor.ScottishBook151

open InnerProductSpace Real Laplacian

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Second derivative along a line, for a `C²` function. -/
lemma iteratedFDeriv_two_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (x v : E) :
    iteratedFDeriv ℝ 2 f x ![v, v] = iteratedDeriv 2 (fun t : ℝ ↦ f (x + t • v)) 0 := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hL : (fun t : ℝ ↦ f (x + t • v)) = (fun z ↦ f (x + z)) ∘ L := by
    ext t; simp [L]
  have hfx : ContDiff ℝ 2 (fun z ↦ f (x + z)) := hf.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, hL,
    ContinuousLinearMap.iteratedFDeriv_comp_right L hfx 0 le_rfl, iteratedFDeriv_comp_add_left]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, add_zero]
  congr 1
  ext i
  fin_cases i <;> simp [L]

/-- Second derivative of `t ↦ φ (a + t) * K` at `0`. -/
lemma iteratedDeriv_two_shift {φ φ' φ'' : ℝ → ℝ} (h1 : ∀ t, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t, HasDerivAt φ' (φ'' t) t) (a K : ℝ) :
    iteratedDeriv 2 (fun t ↦ φ (a + t) * K) 0 = φ'' a * K := by
  have d1 : deriv (fun t ↦ φ (a + t) * K) = fun t ↦ φ' (a + t) * K := by
    ext t; exact (((h1 (a + t)).comp_const_add a t).mul_const K).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, d1]
  simpa using (((h2 (a + 0)).comp_const_add a 0).mul_const K).deriv

lemma hasDerivAt_sin_mul (c t : ℝ) : HasDerivAt (fun t ↦ sin (c * t)) (c * cos (c * t)) t :=
  (((hasDerivAt_id' t).const_mul c).sin).congr_deriv (by ring)

lemma hasDerivAt_cos_mul (c t : ℝ) :
    HasDerivAt (fun t ↦ c * cos (c * t)) (-(c ^ 2) * sin (c * t)) t :=
  ((((hasDerivAt_id' t).const_mul c).cos).const_mul c).congr_deriv (by ring)

lemma hasDerivAt_sinh_mul (c t : ℝ) : HasDerivAt (fun t ↦ sinh (c * t)) (c * cosh (c * t)) t :=
  (((hasDerivAt_id' t).const_mul c).sinh).congr_deriv (by ring)

lemma hasDerivAt_cosh_mul (c t : ℝ) :
    HasDerivAt (fun t ↦ c * cosh (c * t)) (c ^ 2 * sinh (c * t)) t :=
  ((((hasDerivAt_id' t).const_mul c).cosh).const_mul c).congr_deriv (by ring)

/-- The witness `sin (π x₀) sin (π x₁) sinh (√2 π x₂)`. -/
noncomputable def f (y : E3) : ℝ := sin (π * y 0) * sin (π * y 1) * sinh (√2 * π * y 2)

lemma contDiff_f : ContDiff ℝ 2 f := by
  unfold f; fun_prop

lemma coord (x : E3) (t : ℝ) (i j : Fin 3) :
    (x + t • EuclideanSpace.basisFun (Fin 3) ℝ i) j = x j + if j = i then t else 0 := by
  simp [EuclideanSpace.basisFun_apply]

lemma laplacian_f (x : E3) : Δ f x = 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [Fin.sum_univ_three, iteratedFDeriv_two_line contDiff_f]
  have e0 : (fun t : ℝ ↦ f (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 0)) =
      fun t ↦ sin (π * (x 0 + t)) * (sin (π * x 1) * sinh (√2 * π * x 2)) := by
    ext t; simp only [f, coord]; simp; ring
  have e1 : (fun t : ℝ ↦ f (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 1)) =
      fun t ↦ sin (π * (x 1 + t)) * (sin (π * x 0) * sinh (√2 * π * x 2)) := by
    ext t; simp only [f, coord]; simp; ring
  have e2 : (fun t : ℝ ↦ f (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 2)) =
      fun t ↦ sinh (√2 * π * (x 2 + t)) * (sin (π * x 0) * sin (π * x 1)) := by
    ext t; simp only [f, coord]; simp; ring
  rw [e0, e1, e2,
    iteratedDeriv_two_shift (φ := fun t ↦ sin (π * t)) (hasDerivAt_sin_mul π)
      (hasDerivAt_cos_mul π),
    iteratedDeriv_two_shift (φ := fun t ↦ sin (π * t)) (hasDerivAt_sin_mul π)
      (hasDerivAt_cos_mul π),
    iteratedDeriv_two_shift (φ := fun t ↦ sinh (√2 * π * t)) (hasDerivAt_sinh_mul _)
      (hasDerivAt_cosh_mul _)]
  have h2 : (√2 * π) ^ 2 = 2 * π ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h2]; ring

lemma harmonic_f : HarmonicOnNhd f Set.univ := fun _ _ ↦
  ⟨contDiff_f.contDiffAt, Filter.Eventually.of_forall fun y ↦ laplacian_f y⟩

lemma sin_pi_mul_eq_zero {a : ℝ} (h : a = 0 ∨ a = 1) : sin (π * a) = 0 := by
  rcases h with rfl | rfl <;> simp

lemma f_edges : ∀ x ∈ edges, f x = 0 := by
  rintro x ⟨-, i, j, hij, hi, hj⟩
  have h0 : ∀ k : Fin 3, (k = 0 ∨ k = 1) → (x k = 0 ∨ x k = 1) → f x = 0 := by
    intro k hk hx
    rcases hk with rfl | rfl
    · simp [f, sin_pi_mul_eq_zero hx]
    · simp [f, sin_pi_mul_eq_zero hx]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact h0 _ (by decide) hi
    | exact h0 _ (by decide) hj

/-- Scottish Book Problem 151 (Wavre), literal reading: the positive answer. -/
theorem scottish_book_151 :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℝ),
      IsOpen Ω ∧ IsConnected Ω ∧ cube ⊆ Ω ∧ HarmonicOnNhd f Ω ∧ (∀ x ∈ edges, f x = 0) ∧
        ∃ x ∈ Ω, f x ≠ 0 := by
  refine ⟨Set.univ, f, isOpen_univ, isConnected_univ, Set.subset_univ _, harmonic_f, f_edges,
    !₂[1 / 2, 1 / 2, 1], Set.mem_univ _, ?_⟩
  have hs : sin (π * 2⁻¹) = 1 := by rw [← div_eq_mul_inv, Real.sin_pi_div_two]
  simp only [f]
  simp [hs]

/- The polynomial variant. -/

/-- Derivative of the product `((s - 1/2)² - B) ((s - 1/2)² - C)` in `s`. -/
lemma hasDerivAt_quartic (B C s : ℝ) :
    HasDerivAt (fun s ↦ ((s - 1 / 2) ^ 2 - B) * ((s - 1 / 2) ^ 2 - C))
      (2 * (s - 1 / 2) * (2 * (s - 1 / 2) ^ 2 - B - C)) s := by
  have h : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 2) (2 * (s - 1 / 2)) s :=
    (((hasDerivAt_id' s).sub_const (1 / 2 : ℝ)).fun_pow 2).congr_deriv (by norm_num)
  exact ((h.sub_const B).mul (h.sub_const C)).congr_deriv (by ring)

/-- Second derivative of the product in `hasDerivAt_quartic`. -/
lemma hasDerivAt_quartic' (B C s : ℝ) :
    HasDerivAt (fun s ↦ 2 * (s - 1 / 2) * (2 * (s - 1 / 2) ^ 2 - B - C))
      (12 * (s - 1 / 2) ^ 2 - 2 * B - 2 * C) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 s := (hasDerivAt_id' s).sub_const _
  have h : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 2) (2 * (s - 1 / 2)) s :=
    (h1.fun_pow 2).congr_deriv (by norm_num)
  exact ((h1.const_mul 2).mul (((h.const_mul 2).sub_const B).sub_const C)).congr_deriv (by ring)

/-- `g = ∏_{i<j} ((xᵢ - 1/2)² - (xⱼ - 1/2)²)`, Vasilyev's polynomial shifted to `[0,1]³`. -/
noncomputable def g (y : E3) : ℝ :=
  ((y 0 - 1 / 2) ^ 2 - (y 1 - 1 / 2) ^ 2) * ((y 0 - 1 / 2) ^ 2 - (y 2 - 1 / 2) ^ 2) *
    ((y 1 - 1 / 2) ^ 2 - (y 2 - 1 / 2) ^ 2)

lemma contDiff_g : ContDiff ℝ 2 g := by
  unfold g; fun_prop

lemma laplacian_g (x : E3) : Δ g x = 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [Fin.sum_univ_three, iteratedFDeriv_two_line contDiff_g]
  set A := (x 0 - 1 / 2) ^ 2
  set B := (x 1 - 1 / 2) ^ 2
  set C := (x 2 - 1 / 2) ^ 2
  have e0 : (fun t : ℝ ↦ g (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 0)) =
      fun t ↦ (fun s ↦ ((s - 1 / 2) ^ 2 - B) * ((s - 1 / 2) ^ 2 - C) * (B - C)) (x 0 + t) := by
    ext t; simp only [g, coord]; simp [B, C]
  have e1 : (fun t : ℝ ↦ g (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 1)) =
      fun t ↦ (fun s ↦ ((s - 1 / 2) ^ 2 - A) * ((s - 1 / 2) ^ 2 - C) * (-(A - C))) (x 1 + t) := by
    ext t; simp only [g, coord]; simp [A, C]; ring
  have e2 : (fun t : ℝ ↦ g (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 2)) =
      fun t ↦ (fun s ↦ ((s - 1 / 2) ^ 2 - A) * ((s - 1 / 2) ^ 2 - B) * (A - B)) (x 2 + t) := by
    ext t; simp only [g, coord]; simp [A, B]; ring
  have key : ∀ (P Q K a : ℝ), iteratedDeriv 2
      (fun t ↦ (fun s ↦ ((s - 1 / 2) ^ 2 - P) * ((s - 1 / 2) ^ 2 - Q) * K) (a + t)) 0 =
      (12 * (a - 1 / 2) ^ 2 - 2 * P - 2 * Q) * K := fun P Q K a ↦
    iteratedDeriv_two_shift (hasDerivAt_quartic P Q) (hasDerivAt_quartic' P Q) a K
  rw [e0, e1, e2, key, key, key]
  ring

lemma g_edges : ∀ x ∈ edges, g x = 0 := by
  rintro x ⟨-, i, j, hij, hi, hj⟩
  have hsq : ∀ k, (x k = 0 ∨ x k = 1) → (x k - 1 / 2) ^ 2 = 1 / 4 := by
    rintro k (h | h) <;> rw [h] <;> norm_num
  have hi' := hsq i hi
  have hj' := hsq j hj
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | simp only [g]; simp_all

/-- Vasilyev's polynomial `∏_{i<j} (xᵢ - xⱼ)(xᵢ + xⱼ - 1)`. -/
noncomputable def poly : MvPolynomial (Fin 3) ℝ :=
  open MvPolynomial in
  ((X 0 - X 1) * (X 0 + X 1 - 1)) * ((X 0 - X 2) * (X 0 + X 2 - 1)) *
    ((X 1 - X 2) * (X 1 + X 2 - 1))

lemma eval_poly (x : E3) : MvPolynomial.eval (fun i ↦ x i) poly = g x := by
  simp [poly, g]; ring

/-- Scottish Book Problem 151, polynomial variant (Vasilyev 2025, shifted to `[0,1]³`). -/
theorem scottish_book_151.variants.polynomial :
    ∃ p : MvPolynomial (Fin 3) ℝ, p ≠ 0 ∧
      HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval (fun i ↦ x i) p)
        Set.univ ∧
      ∀ x ∈ edges, MvPolynomial.eval (fun i ↦ x i) p = 0 := by
  have hfun : (fun x : E3 ↦ MvPolynomial.eval (fun i ↦ x i) poly) = g := funext eval_poly
  refine ⟨poly, ?_, ?_, ?_⟩
  · intro h
    have := eval_poly !₂[0, 1 / 4, 1 / 8]
    rw [h, map_zero] at this
    simp [g] at this
    norm_num at this
  · rw [hfun]
    exact fun _ _ ↦ ⟨contDiff_g.contDiffAt, Filter.Eventually.of_forall fun y ↦ laplacian_g y⟩
  · intro x hx
    rw [eval_poly]
    exact g_edges x hx

end Funktor.ScottishBook151
