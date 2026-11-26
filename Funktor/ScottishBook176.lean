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
import FormalConjectures.ScottishBook.«176»

/-!
# Scottish Book Problem 176: an inverse that is not a limit of polynomials

Proof of `ScottishBook176.scottish_book_176` with a counterexample simpler than Eidelheit's: the
real Banach algebra `C(𝕋, ℂ)` of continuous complex functions on the circle `𝕋 = ℝ/ℤ`, and the
invertible element `a = e(t) = exp(2πit)` (`fourier 1`), with inverse `e(-t)`. The Fourier
coefficient `φ(f) = ∫ e(t) f(t) dt` of index `-1` satisfies `|φ f| ≤ ‖f‖`, vanishes on every
polynomial in `a` (a combination of `e(kt)`, `k ≥ 0`, with real or complex coefficients) and
equals `1` at `a⁻¹`. The same example answers the complex variant. The positive variant
`near_one` is the Neumann series.
-/

open ScottishBook176

namespace Funktor.ScottishBook176

open AddCircle Polynomial MeasureTheory

local notation "𝕋" => AddCircle (1 : ℝ)

local instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

lemma integrable_of_cont (f : C(𝕋, ℂ)) : Integrable f haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma fourierCoeff_fourier_eq_ite (n m : ℤ) :
    fourierCoeff (T := 1) (fourier n : 𝕋 → ℂ) m = if n = m then 1 else 0 := by
  simp [fourierCoeff_fourier, Pi.single_apply, eq_comm]

lemma fourier_one_pow (k : ℕ) : (fourier 1 : C(𝕋, ℂ)) ^ k = fourier (k : ℤ) := by
  induction k with
  | zero => ext t; simp
  | succ k ih =>
    ext t
    rw [pow_succ, ContinuousMap.mul_apply, ih, ← fourier_add]
    push_cast; rfl

/-- The `(-1)`-st Fourier coefficient vanishes on complex polynomials in `e(t)`. -/
lemma fourierCoeff_aeval_complex (p : ℂ[X]) :
    fourierCoeff (T := 1) (⇑(aeval (fourier 1 : C(𝕋, ℂ)) p)) (-1) = 0 := by
  rw [aeval_eq_sum_range (x := (fourier 1 : C(𝕋, ℂ))), ContinuousMap.coe_sum,
    fourierCoeff.sum _ _ (fun i _ ↦ integrable_of_cont _), Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have e : ⇑(p.coeff i • (fourier 1 : C(𝕋, ℂ)) ^ i) =
      fun t ↦ p.coeff i * (fourier (i : ℤ) : C(𝕋, ℂ)) t := by
    ext t; rw [fourier_one_pow]; simp
  rw [e, fourierCoeff.const_mul (⇑(fourier (i : ℤ) : C(𝕋, ℂ))) (p.coeff i) (-1),
    fourierCoeff_fourier_eq_ite, if_neg (by omega), mul_zero]

/-- The `(-1)`-st Fourier coefficient vanishes on real polynomials in `e(t)`. -/
lemma fourierCoeff_aeval (p : ℝ[X]) :
    fourierCoeff (T := 1) (⇑(aeval (fourier 1 : C(𝕋, ℂ)) p)) (-1) = 0 := by
  rw [← aeval_map_algebraMap ℂ]
  exact fourierCoeff_aeval_complex _

lemma norm_fourierCoeff_le (f : C(𝕋, ℂ)) : ‖fourierCoeff (T := 1) (⇑f) (-1)‖ ≤ ‖f‖ := by
  rw [fourierCoeff]
  refine (norm_integral_le_of_norm_le_const (C := ‖f‖) (.of_forall fun t ↦ ?_)).trans_eq (by simp)
  simpa [norm_smul, fourier_apply, Circle.norm_coe] using f.norm_coe_le_norm t

lemma fourierCoeff_sub (f g : C(𝕋, ℂ)) :
    fourierCoeff (T := 1) (⇑(f - g)) (-1) =
      fourierCoeff (T := 1) (⇑f) (-1) - fourierCoeff (T := 1) (⇑g) (-1) := by
  simp only [fourierCoeff, ContinuousMap.coe_sub, Pi.sub_apply, smul_sub]
  exact integral_sub ((integrable_of_cont f).fourier_smul _) ((integrable_of_cont g).fourier_smul _)

/-- The unit `e(t)` of `C(𝕋, ℂ)` with inverse `e(-t)`. -/
noncomputable def a : C(𝕋, ℂ)ˣ where
  val := fourier 1
  inv := fourier (-1)
  val_inv := by ext t; rw [ContinuousMap.mul_apply, ← fourier_add]; simp
  inv_val := by ext t; rw [ContinuousMap.mul_apply, ← fourier_add]; simp

/-- `a⁻¹ = e(-t)` is not in the closure of a set on which the `(-1)`-st Fourier coefficient
vanishes. -/
lemma inv_notMem_closure (s : Set C(𝕋, ℂ))
    (hs : ∀ f ∈ s, fourierCoeff (T := 1) (⇑f) (-1) = 0) : (↑a⁻¹ : C(𝕋, ℂ)) ∉ closure s := by
  intro h
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.1 h (1 / 2) (by norm_num)
  have h1 : fourierCoeff (T := 1) (⇑(↑a⁻¹ : C(𝕋, ℂ))) (-1) = 1 := by
    change fourierCoeff (T := 1) (⇑(fourier (-1) : C(𝕋, ℂ))) (-1) = 1
    rw [fourierCoeff_fourier_eq_ite, if_pos rfl]
  have h2 := norm_fourierCoeff_le ((↑a⁻¹ : C(𝕋, ℂ)) - g)
  rw [fourierCoeff_sub, h1, hs g hg, sub_zero, norm_one, ← dist_eq_norm] at h2
  linarith

/-- Scottish Book Problem 176 (Eidelheit): the negative answer. -/
theorem scottish_book_176 :
    ¬ ∀ (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (a : Aˣ),
      (↑a⁻¹ : A) ∈ closure (Set.range fun p : Polynomial ℝ ↦ Polynomial.aeval (a : A) p) :=
  fun H ↦ inv_notMem_closure _ (by rintro _ ⟨p, rfl⟩; exact fourierCoeff_aeval p) (H C(𝕋, ℂ) a)

/-- The complex variant: also negative, with the same example. -/
theorem scottish_book_176.variants.complex :
    ¬ ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (a : Aˣ),
      (↑a⁻¹ : A) ∈ closure (Set.range fun p : Polynomial ℂ ↦ Polynomial.aeval (a : A) p) :=
  fun H ↦ inv_notMem_closure _ (by rintro _ ⟨p, rfl⟩; exact fourierCoeff_aeval_complex p)
    (H C(𝕋, ℂ) a)

/-- If `‖1 - a‖ < 1`, the partial sums of the Neumann series `∑ (1 - a)ⁿ` are polynomials in `a`
converging to `a⁻¹`. -/
theorem scottish_book_176.variants.near_one (A : Type) [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (a : Aˣ) (ha : ‖1 - (a : A)‖ < 1) :
    (↑a⁻¹ : A) ∈ closure (Set.range fun p : Polynomial ℝ ↦ Polynomial.aeval (a : A) p) := by
  have hs := (summable_geometric_of_norm_lt_one ha).hasSum
  have hinv : ∑' n : ℕ, (1 - (a : A)) ^ n = ↑a⁻¹ := by
    have h := geom_series_mul_neg (1 - (a : A)) ha
    rw [sub_sub_cancel] at h
    calc ∑' n : ℕ, (1 - (a : A)) ^ n = (∑' n : ℕ, (1 - (a : A)) ^ n) * a * ↑a⁻¹ := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = ↑a⁻¹ := by rw [h, one_mul]
  rw [← hinv]
  refine mem_closure_of_tendsto hs.tendsto_sum_nat (Filter.Eventually.of_forall fun N ↦ ?_)
  exact ⟨∑ n ∈ Finset.range N, (1 - X) ^ n, by simp⟩

end Funktor.ScottishBook176
