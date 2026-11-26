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
import Funktor.Open.P56.Theta

/-!
# Scottish Book Problem 56: every degree, finite-dimensional spaces

If for no vector `v`, no irrational `r > 0` and no base point the unperturbed polynomial `gFun`
depends on `ν`, then `F (z + t • v) = ∑_{i ≤ m} B_i(t) (Δ_v^i F)(z)` for all real `t`
(`eval_newton_real`), so `F` is an ordinary real polynomial on every real line. In a
finite-dimensional space such an `F` is continuous (`continuous_of_newton`). Together with
`strong_of_gFun` this proves `scottish_book_56.variants.finite_dimensional`.
-/

namespace Funktor.Open.P56

open ScottishBook56 Finset

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem gFun_nat {F : E → ℝ} {m : ℕ} (hF : IsOfDegree F m) (v : E) (r : ℝ) (z : E) (a n : ℕ) :
    gFun F v r m z (n : ℝ) ((a : ℝ) - n * r) = F (z + a • v + n • (-(r • v))) := by
  unfold gFun
  rw [lattice_repr hF v (-(r • v)) z a n]
  have e : r * (n : ℝ) + ((a : ℝ) - n * r) = (a : ℝ) := by ring
  rw [e]
  simp only [binomPoly_eval_nat]

/-- The Newton polynomial `∑_{i ≤ m} (Δ_v^i F)(z) B_i`. -/
noncomputable def newtonPoly (F : E → ℝ) (v z : E) (m : ℕ) : Polynomial ℝ :=
  ∑ i ∈ range (m + 1), Polynomial.C ((fwdDiff v)^[i] F z) * binomPoly i

omit [NormedSpace ℝ E] in
theorem newtonPoly_eval (F : E → ℝ) (v z : E) (m : ℕ) (t : ℝ) :
    (newtonPoly F v z m).eval t =
      ∑ i ∈ range (m + 1), (fwdDiff v)^[i] F z * (binomPoly i).eval t := by
  unfold newtonPoly
  rw [Polynomial.eval_finsetSum]
  exact sum_congr rfl fun i _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C]

theorem gFun_zero (F : E → ℝ) (v : E) (r : ℝ) (m : ℕ) (z : E) (δ : ℝ) :
    gFun F v r m z 0 δ = (newtonPoly F v z m).eval δ := by
  unfold gFun
  rw [newtonPoly_eval, sum_eq_single 0]
  · have h0 : (binomPoly 0).eval (0 : ℝ) = 1 := by
      have := binomPoly_eval_nat 0 0
      simpa using this
    rw [h0, one_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_zero, zero_add, mul_comm]
    rfl
  · intro j _ hj
    have h0 : (binomPoly j).eval (0 : ℝ) = 0 := by
      have := binomPoly_eval_nat j 0
      rw [Nat.cast_zero] at this
      rw [this]
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      simp
    rw [h0, zero_mul]
  · intro h
    exact absurd (mem_range.mpr (Nat.succ_pos m)) h

theorem eval_newton_lattice {F : E → ℝ} {m : ℕ} (hF : IsOfDegree F m) (v : E) (r : ℝ)
    (hN : ∀ (z : E) (ν ν' δ : ℝ), gFun F v r m z ν δ = gFun F v r m z ν' δ) (z : E) (a n : ℕ) :
    F (z + a • v + n • (-(r • v))) = (newtonPoly F v z m).eval ((a : ℝ) - n * r) := by
  rw [← gFun_nat hF v r z a n, hN z n 0 _, gFun_zero]

/-- If no generator works, `F` is given by its Newton polynomial on every real line. -/
theorem eval_newton_real {F : E → ℝ} {m : ℕ} (hF : IsOfDegree F m)
    (hN : ∀ (v : E) (r : ℝ), Irrational r → 0 < r →
      ∀ (z : E) (ν ν' δ : ℝ), gFun F v r m z ν δ = gFun F v r m z ν' δ)
    (v z : E) (t : ℝ) : F (z + t • v) = (newtonPoly F v z m).eval t := by
  by_cases ht : Irrational t
  · -- `t = a - r` with `a` a natural number and `r > 0` irrational
    obtain ⟨a, ha⟩ := exists_nat_gt |t|
    have hr : Irrational ((a : ℝ) - t) := ht.natCast_sub a
    have hr0 : 0 < (a : ℝ) - t := by linarith [le_abs_self t]
    have h := eval_newton_lattice hF v ((a : ℝ) - t) (hN v _ hr hr0) z a 1
    have e1 : z + a • v + 1 • (-(((a : ℝ) - t) • v)) = z + t • v := by
      rw [← Nat.cast_smul_eq_nsmul ℝ a, one_smul]
      module
    have e2 : (a : ℝ) - ((1 : ℕ) : ℝ) * ((a : ℝ) - t) = t := by push_cast; ring
    rw [e1, e2] at h
    exact h
  · -- rational `t`: the line polynomial agrees with the Newton polynomial on the naturals
    rw [Irrational, not_not] at ht
    obtain ⟨q, rfl⟩ := ht
    obtain ⟨L, hL⟩ := exists_linePoly hF z v
    have hagree : ∀ a : ℕ, L.eval (a : ℝ) = (newtonPoly F v z m).eval (a : ℝ) := by
      intro a
      have h1 := hL (a : ℚ)
      rw [Rat.cast_natCast] at h1
      have h2 := eval_newton_lattice hF v (√2) (hN v _ irrational_sqrt_two (by positivity)) z a 0
      rw [zero_smul, add_zero, Nat.cast_zero, zero_mul, sub_zero,
        ← Nat.cast_smul_eq_nsmul ℝ a] at h2
      rw [h1, h2]
    have heq : L = newtonPoly F v z m := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.infinite_of_injective_forall_mem (f := fun a : ℕ ↦ (a : ℝ)) Nat.cast_injective
      intro a
      exact hagree a
    rw [← heq, hL q]

/-- A function which is given by its Newton polynomials on all real lines is continuous in the
coordinates with respect to any finite family of vectors. -/
theorem continuous_coords {F : E → ℝ} {m : ℕ}
    (hNew : ∀ (v z : E) (t : ℝ), F (z + t • v) = (newtonPoly F v z m).eval t)
    {ι : Type} (b : ι → E) (S : Finset ι) :
    ∀ w : E, Continuous fun t : ι → ℝ ↦ F (w + ∑ i ∈ S, t i • b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro w
    simp only [sum_empty, add_zero]
    exact continuous_const
  | insert i₀ S hi₀ ih =>
    intro w
    have e : (fun t : ι → ℝ ↦ F (w + ∑ i ∈ insert i₀ S, t i • b i)) =
        fun t : ι → ℝ ↦ ∑ i ∈ range (m + 1),
          (∑ l ∈ range (i + 1), ((-1 : ℤ) ^ (i - l) * (i.choose l : ℤ)) •
            F (w + l • b i₀ + ∑ j ∈ S, t j • b j)) * (binomPoly i).eval (t i₀) := by
      funext t
      rw [sum_insert hi₀]
      have e1 : w + (t i₀ • b i₀ + ∑ j ∈ S, t j • b j) =
          (w + ∑ j ∈ S, t j • b j) + t i₀ • b i₀ := by abel
      rw [e1, hNew, newtonPoly_eval]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [fwdDiff_iter_eq_sum_shift]
      congr 1
      refine sum_congr rfl fun l _ ↦ ?_
      congr 2
      abel
    rw [e]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    refine Continuous.mul ?_ ?_
    · refine continuous_finsetSum _ fun l _ ↦ ?_
      exact (ih (w + l • b i₀)).const_smul ((-1 : ℤ) ^ (i - l) * (i.choose l : ℤ))
    · exact (binomPoly i).continuous.comp (continuous_apply i₀)

theorem continuous_of_newton [FiniteDimensional ℝ E] {F : E → ℝ} {m : ℕ}
    (hNew : ∀ (v z : E) (t : ℝ), F (z + t • v) = (newtonPoly F v z m).eval t) :
    Continuous F := by
  let bs := Module.finBasis ℝ E
  have h1 := continuous_coords hNew (fun i ↦ bs i) Finset.univ 0
  have h2 : Continuous fun x : E ↦ fun i ↦ bs.repr x i :=
    continuous_pi fun i ↦ (bs.coord i).continuous_of_finiteDimensional
  have e : F = (fun t : Fin (Module.finrank ℝ E) → ℝ ↦ F (0 + ∑ i, t i • bs i)) ∘
      fun x : E ↦ fun i ↦ bs.repr x i := by
    funext x
    simp only [Function.comp_apply, zero_add]
    rw [bs.sum_repr]
  rw [e]
  exact h1.comp h2

/-- Scottish Book Problem 56, the strong property in finite-dimensional spaces for every degree,
as stated in `FormalConjectures/ScottishBook/56.lean`. -/
theorem finite_dimensional_all : type_of% scottish_book_56.variants.finite_dimensional := by
  intro E _ _ _ m F hF hcont
  by_cases hgen : ∃ (v : E) (r : ℝ), Irrational r ∧ 0 < r ∧
      ∃ (z : E) (ν ν' δ : ℝ), gFun F v r m z ν δ ≠ gFun F v r m z ν' δ
  · obtain ⟨v, r, hr, hr0, hdep⟩ := hgen
    exact strong_of_gFun hF v hr hr0 hdep
  · exfalso
    apply hcont
    push Not at hgen
    exact continuous_of_newton
      (eval_newton_real hF fun v r hr hr0 z ν ν' δ ↦ hgen v r hr hr0 z ν ν' δ)

end Funktor.Open.P56

#print axioms Funktor.Open.P56.finite_dimensional_all
