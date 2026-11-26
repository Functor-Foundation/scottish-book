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
import Funktor.Open.P104.Approx

/-!
# Scottish Book Problem 104 (Schauder): the literal reading is false

Schauder's entry asks to prove that a regular double integral `∬_Ω f(x, y, z, z_x, z_y) dx dy`
with `f > M (|p|^{2+a} + |q|^{2+a})` attains its minimum among the functions with continuous first
(possibly also second) derivatives and prescribed boundary values. In
`FormalConjectures/ScottishBook/104.lean` this was recorded literally: `f` smooth on `ℝ⁵` with the
growth and Legendre conditions, `Ω` the unit disc, a smooth boundary datum, competitors of class
`C¹` (variant: `C²`) on the plane. This file proves that the literal statement is false
(`main`, `main_c2`); since 2026-11-19 that file records the negations.

**The example.** With `r = √(x² + y²)`: the integrand is

  `f(x, y, z, p, q) = 1 + |P|² / 2 + |P|⁴ / 4 + B(x, y) θ(2 ⟨P, τ(x, y)⟩ / m(x, y) - 1)`,

where `P = (p, q)`, `θ` is a smooth convex function vanishing on `(-∞, 0]`, and `τ`, `m`, `B` are
built from the gradient `V` of the singular function `u₀ = y r^(-1/4)` so that the last term
vanishes for `|P| ≤ r^(-1/4) / 24` (hence `f` is smooth also over the origin) and so that `u₀` is
calibrated by a divergence-free field `σ`: `f(X, P) ≥ f(X, V) + ⟨σ, P - V⟩ + |P - V|² / 2`.
The boundary datum is `φ(x, y) = y`.

**The proof.**
* `isRegularIntegrand_f` (`Regular.lean`): `f` satisfies the conditions of the statement.
* `lower_E2` (from `lower`, `Lower.lean`, and `parts`, `Parts.lean`): every `C¹` competitor has
  energy strictly larger than `J₀ = ∫_D f(X, V)`, the energy of `u₀`.
* `approx` (`Approx.lean`): the smooth competitors `c_δ y (r² + δ)^(-1/8)` have energies tending to
  `J₀`.
Hence the infimum `J₀` is not attained in the class `C¹` (nor in `C²`).

This is a remark on the wording of the entry, not a solution of a research problem: the entry
most likely intends additional hypotheses (for instance control of the derivatives of `f` in
`(x, y)`, which here grow like `|P|⁸` along `|P| ~ r^(-1/4)`) or a wider class of
competitors, as in the existence theory developed since (Morrey). Singular minimisers and
non-attainment under one-sided growth conditions are a known phenomenon; we have not checked
whether this particular example appears in the literature.
-/

namespace Funktor.Open.P104

open Real MeasureTheory Set Filter Topology ScottishBook104
open scoped ContDiff

/-- The plane as a Euclidean space. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The integrand does not depend on the variable `z`. -/
lemma f_z (x y z z' p q : ℝ) : f x y z p q = f x y z' p q := rfl

/-- The boundary datum `φ(x, y) = y`. -/
noncomputable def φ₀ : E2 → ℝ := fun w ↦ w 1

lemma contDiff_φ₀ : ContDiff ℝ ∞ φ₀ := by
  unfold φ₀
  fun_prop

/-- Transfer of the energy to the plane `ℝ × ℝ`. -/
lemma integral_eq (u : E2 → ℝ) : ScottishBook104.integral f u =
    ∫⁻ z in D, ENNReal.ofReal (f z.1 z.2 (u (Φ.symm z))
      (fderiv ℝ u (Φ.symm z) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      (fderiv ℝ u (Φ.symm z) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))) := by
  have h := lintegral_disc (fun z : ℝ × ℝ ↦ ENNReal.ofReal (f z.1 z.2 (u (Φ.symm z))
      (fderiv ℝ u (Φ.symm z) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      (fderiv ℝ u (Φ.symm z) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))))
  simp only [MeasurableEquiv.symm_apply_apply] at h
  simp only [Φ_apply] at h
  rw [← h]
  rfl

/-- Every `C¹` function on the plane equal to `φ₀` on the unit circle has energy strictly larger
than `J₀`. -/
theorem lower_E2 {u : E2 → ℝ} (hu : ContDiff ℝ 1 u) (hb : EqOn u φ₀ ScottishBook104.Circle) :
    ENNReal.ofReal J₀ < ScottishBook104.integral f u := by
  rw [integral_eq]
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  refine lower (U := fun z ↦ u (Φ.symm z))
    (P := fun z ↦ fderiv ℝ u (Φ.symm z) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
    (Q := fun z ↦ fderiv ℝ u (Φ.symm z) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact hu.continuous.comp continuous_Φ_symm
  · exact (hfd.comp continuous_Φ_symm).clm_apply continuous_const
  · exact (hfd.comp continuous_Φ_symm).clm_apply continuous_const
  · intro x y
    exact hasDerivAt_line_x (hd _)
  · intro x y
    exact hasDerivAt_line_y (hd _)
  · intro z hz
    have hc : Φ.symm z ∈ ScottishBook104.Circle :=
      (mem_circle_iff _).2 (by rw [Φ_symm_apply_zero, Φ_symm_apply_one]; exact hz)
    have h1 : u (Φ.symm z) = φ₀ (Φ.symm z) := hb hc
    rw [h1]
    exact Φ_symm_apply_one z

/- ### The approximating competitors on `E2` -/

/-- The regularised competitor `c_δ y (r² + δ)^(-1/8)` on `E2`. -/
noncomputable def ue (δ : ℝ) : E2 → ℝ := fun w ↦ Ue δ (w 0) (w 1)

variable {δ : ℝ}

lemma contDiff_ue (hδ : 0 < δ) : ContDiff ℝ ∞ (ue δ) := by
  have hA : ContDiff ℝ ∞ (fun w : E2 ↦ Ae δ (w 0) (w 1)) := by
    unfold Ae s
    exact (by fun_prop : ContDiff ℝ ∞ fun w : E2 ↦ w 0 ^ 2 + w 1 ^ 2 + δ).rpow_const_of_ne
      fun w ↦ (sδ_pos hδ (w 0) (w 1)).ne'
  unfold ue Ue
  fun_prop

lemma ue_circle (hδ : 0 < δ) : EqOn (ue δ) φ₀ ScottishBook104.Circle := fun w hw ↦
  Ue_of_s_eq_one hδ ((mem_circle_iff w).1 hw)

lemma ue_comp (δ : ℝ) (z : ℝ × ℝ) : ue δ (Φ.symm z) = Ue δ z.1 z.2 := by
  unfold ue
  rw [Φ_symm_apply_zero, Φ_symm_apply_one]

lemma fderiv_ue_x (hδ : 0 < δ) (z : ℝ × ℝ) :
    fderiv ℝ (ue δ) (Φ.symm z) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = Pe δ z.1 z.2 := by
  have hd : DifferentiableAt ℝ (ue δ) (Φ.symm (z.1, z.2)) :=
    ((contDiff_ue hδ).differentiable (by simp)).differentiableAt
  have h1 := hasDerivAt_line_x (x := z.1) (y := z.2) hd
  have e : (fun t ↦ ue δ (Φ.symm (t, z.2))) = fun t ↦ Ue δ t z.2 :=
    funext fun t ↦ ue_comp δ (t, z.2)
  rw [e] at h1
  exact h1.unique (hasDerivAt_Ue_x hδ z.1 z.2)

lemma fderiv_ue_y (hδ : 0 < δ) (z : ℝ × ℝ) :
    fderiv ℝ (ue δ) (Φ.symm z) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = Qe δ z.1 z.2 := by
  have hd : DifferentiableAt ℝ (ue δ) (Φ.symm (z.1, z.2)) :=
    ((contDiff_ue hδ).differentiable (by simp)).differentiableAt
  have h1 := hasDerivAt_line_y (x := z.1) (y := z.2) hd
  have e : (fun t ↦ ue δ (Φ.symm (z.1, t))) = fun t ↦ Ue δ z.1 t :=
    funext fun t ↦ ue_comp δ (z.1, t)
  rw [e] at h1
  exact h1.unique (hasDerivAt_Ue_y hδ z.1 z.2)

/-- The energy of the regularised competitor, on the plane. -/
lemma integral_ue (hδ : 0 < δ) : ScottishBook104.integral f (ue δ) =
    ∫⁻ z in D, ENNReal.ofReal (f z.1 z.2 0 (Pe δ z.1 z.2) (Qe δ z.1 z.2)) := by
  rw [integral_eq]
  refine lintegral_congr fun z ↦ ?_
  rw [fderiv_ue_x hδ, fderiv_ue_y hδ, f_z _ _ _ 0]

/- ### The main statements -/

/-- For the integrand `f` and the boundary datum `φ₀` the integral has no minimiser in the class
`C^k`, for any `k ≥ 1`. -/
theorem no_minimizer (k : ℕ) (hk : 1 ≤ k) :
    ¬ ∃ v₀, Admissible k φ₀ v₀ ∧ ∀ u, Admissible k φ₀ u →
      ScottishBook104.integral f v₀ ≤ ScottishBook104.integral f u := by
  rintro ⟨v₀, ⟨hv₀, hb⟩, hmin⟩
  have hlow := lower_E2 (hv₀.of_le (by exact_mod_cast hk)) hb
  have hev := (tendsto_order.1 approx).2 _ hlow
  obtain ⟨n, hn⟩ := hev.exists
  have hadm : Admissible k φ₀ (ue (dl n)) :=
    ⟨(contDiff_ue (dl_pos n)).of_le (by exact_mod_cast le_top), ue_circle (dl_pos n)⟩
  have h := hmin _ hadm
  rw [integral_ue (dl_pos n)] at h
  exact absurd hn (not_lt.2 h)

/-- The statement `scottish_book_104`: existence of a minimiser of class `C¹` for every integrand
satisfying Schauder's conditions, in the literal reading, is false (until 2026-11-19 that file
recorded the claim itself, as an open statement). -/
theorem main : type_of% @scottish_book_104 := fun h ↦
  no_minimizer 1 le_rfl (h f isRegularIntegrand_f φ₀ contDiff_φ₀)

/-- The variant `scottish_book_104.variants.c2`: with competitors of class `C²` the claim is false
as well. -/
theorem main_c2 : type_of% @scottish_book_104.variants.c2 := fun h ↦
  no_minimizer 2 (by norm_num) (h f isRegularIntegrand_f φ₀ contDiff_φ₀)

end Funktor.Open.P104
