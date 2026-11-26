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
import Mathlib

/-!
# A counting form of Hoeffding's inequality (step D2 of `Funktor/Goose/PLAN.md`)

Davie's construction needs two "random choice" lemmas: a partition of the characters of a finite
abelian group and a choice of signs, both with small character sums. We prove the underlying
probabilistic estimate by plain counting over all choice functions `σ → R`, without measure
theory.

* `Funktor.Goose.sum_exp_le`: exponential moment bound
  `∑_r exp (t ∑ₛ xₛ(rₛ)) ≤ |R|^N exp (N t² / 2)` for `|x| ≤ 1` with mean zero in each coordinate.
* `Funktor.Goose.card_le_of_ge`: the corresponding tail bound (Hoeffding).
* `Funktor.Goose.exists_good_choice`: if `4 |K| exp (-μ² / (2N)) < 1`, then some choice
  `r : σ → R` makes all `|K|` complex sums `∑ₛ c k s * ρ (r s)` at most `2μ` in norm.
-/

namespace Funktor.Goose

open Finset Real

variable {K R σ : Type*} [Fintype K] [Fintype R] [Fintype σ] [DecidableEq σ]

/-- Exponential moment bound for sums of independent, mean-zero, `[-1,1]`-valued coordinates,
written as a sum over all choice functions. -/
theorem sum_exp_le (x : σ → R → ℝ) (hx : ∀ s ρ, |x s ρ| ≤ 1)
    (hmean : ∀ s, ∑ ρ, x s ρ = 0) (t : ℝ) :
    ∑ r : σ → R, exp (t * ∑ s, x s (r s)) ≤
      (Fintype.card R : ℝ) ^ Fintype.card σ * exp (Fintype.card σ * t ^ 2 / 2) := by
  classical
  have h1 : ∀ r : σ → R, exp (t * ∑ s, x s (r s)) = ∏ s, exp (x s (r s) * t) := by
    intro r
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun s _ ↦ by rw [mul_comm]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun s ρ ↦ exp (x s ρ * t))]
  have h2 : ∀ s, ∑ ρ, exp (x s ρ * t) ≤ (Fintype.card R : ℝ) * exp (t ^ 2 / 2) := by
    intro s
    calc ∑ ρ, exp (x s ρ * t) ≤ ∑ ρ, (cosh t + x s ρ * sinh t) :=
          Finset.sum_le_sum fun ρ _ ↦ Real.exp_mul_le_cosh_add_mul_sinh (hx s ρ) t
      _ = Fintype.card R * cosh t := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hmean s]; simp
      _ ≤ Fintype.card R * exp (t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq t) (by positivity)
  calc ∏ s, ∑ ρ, exp (x s ρ * t) ≤ ∏ _s : σ, ((Fintype.card R : ℝ) * exp (t ^ 2 / 2)) :=
        Finset.prod_le_prod (fun s _ ↦ Finset.sum_nonneg fun ρ _ ↦ (exp_pos _).le)
          fun s _ ↦ h2 s
    _ = (Fintype.card R : ℝ) ^ Fintype.card σ * exp (Fintype.card σ * t ^ 2 / 2) := by
        rw [Finset.prod_const, Finset.card_univ, mul_pow, ← Real.exp_nat_mul]
        ring_nf

/-- Hoeffding's tail bound, in counting form. -/
theorem card_le_of_ge (hN : 0 < Fintype.card σ) (x : σ → R → ℝ) (hx : ∀ s ρ, |x s ρ| ≤ 1)
    (hmean : ∀ s, ∑ ρ, x s ρ = 0) (μ : ℝ) (hμ : 0 ≤ μ) :
    ((univ.filter fun r : σ → R ↦ μ ≤ ∑ s, x s (r s)).card : ℝ) ≤
      (Fintype.card R : ℝ) ^ Fintype.card σ * exp (-(μ ^ 2) / (2 * Fintype.card σ)) := by
  classical
  set N := Fintype.card σ
  set A := univ.filter fun r : σ → R ↦ μ ≤ ∑ s, x s (r s)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set t := μ / N with ht
  have ht0 : 0 ≤ t := div_nonneg hμ hNr.le
  have key : (A.card : ℝ) * exp (t * μ) ≤ (Fintype.card R : ℝ) ^ N * exp (N * t ^ 2 / 2) := by
    calc (A.card : ℝ) * exp (t * μ) = ∑ _r ∈ A, exp (t * μ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ A, exp (t * ∑ s, x s (r s)) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [Finset.mem_filter] at hr
          exact exp_le_exp.2 (mul_le_mul_of_nonneg_left hr.2 ht0)
      _ ≤ ∑ r : σ → R, exp (t * ∑ s, x s (r s)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ (exp_pos _).le
      _ ≤ _ := sum_exp_le x hx hmean t
  have hexp : exp (N * t ^ 2 / 2) = exp (-(μ ^ 2) / (2 * N)) * exp (t * μ) := by
    rw [← Real.exp_add]; congr 1; rw [ht]; field_simp; ring
  rw [hexp, ← mul_assoc] at key
  exact le_of_mul_le_mul_right key (exp_pos _)

/-- If `‖z‖ > 2μ` then one of `Re z`, `-Re z`, `Im z`, `-Im z` exceeds `μ`. -/
lemma exists_dir_of_norm_gt {z : ℂ} {μ : ℝ} (h : 2 * μ < ‖z‖) :
    ∃ θ ∈ ({1, -1, -Complex.I, Complex.I} : Finset ℂ), μ ≤ (θ * z).re := by
  have hz := Complex.norm_le_abs_re_add_abs_im z
  have : μ < |z.re| ∨ μ < |z.im| := by
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    linarith [hcon.1, hcon.2]
  rcases this with h1 | h1
  · rcases le_or_gt 0 z.re with h2 | h2
    · exact ⟨1, by simp, by rw [abs_of_nonneg h2] at h1; simpa using h1.le⟩
    · exact ⟨-1, by simp, by rw [abs_of_neg h2] at h1; simpa using h1.le⟩
  · rcases le_or_gt 0 z.im with h2 | h2
    · exact ⟨-Complex.I, by simp, by rw [abs_of_nonneg h2] at h1; simpa using h1.le⟩
    · exact ⟨Complex.I, by simp, by rw [abs_of_neg h2] at h1; simpa using h1.le⟩

/-- **Counting lemma (D2).** Given `|K|` families of complex coefficients of norm at most one and
a finite family `ρ` of complex numbers of norm at most one summing to zero, if
`4 |K| exp (-μ²/(2N)) < 1` then some choice `r : σ → R` makes every sum
`∑ₛ c k s * ρ (r s)` at most `2μ` in norm. -/
theorem exists_good_choice [Nonempty R] (hN : 0 < Fintype.card σ) (c : K → σ → ℂ)
    (hc : ∀ k s, ‖c k s‖ ≤ 1) (ρ : R → ℂ) (hρ : ∀ i, ‖ρ i‖ ≤ 1) (hsum : ∑ i, ρ i = 0)
    (μ : ℝ) (hμ : 0 ≤ μ)
    (h : 4 * Fintype.card K * exp (-(μ ^ 2) / (2 * Fintype.card σ)) < 1) :
    ∃ r : σ → R, ∀ k, ‖∑ s, c k s * ρ (r s)‖ ≤ 2 * μ := by
  classical
  set N := Fintype.card σ
  set D : Finset ℂ := {1, -1, -Complex.I, Complex.I}
  -- the real coordinates in direction `θ`
  let x : K → ℂ → σ → R → ℝ := fun k θ s i ↦ (θ * (c k s * ρ i)).re
  have hD : ∀ θ ∈ D, ‖θ‖ = 1 := by
    intro θ hθ; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl | rfl | rfl <;> simp
  have hx : ∀ k, ∀ θ ∈ D, ∀ s i, |x k θ s i| ≤ 1 := by
    intro k θ hθ s i
    calc |x k θ s i| ≤ ‖θ * (c k s * ρ i)‖ := Complex.abs_re_le_norm _
      _ = ‖c k s‖ * ‖ρ i‖ := by rw [norm_mul, norm_mul, hD θ hθ, one_mul]
      _ ≤ 1 * 1 := mul_le_mul (hc k s) (hρ i) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hmean : ∀ k θ s, ∑ i, x k θ s i = 0 := by
    intro k θ s
    simp only [x, ← Complex.re_sum, ← Finset.mul_sum, hsum, mul_zero, Complex.zero_re]
  have hsumx : ∀ k θ (r : σ → R),
      ∑ s, x k θ s (r s) = (θ * ∑ s, c k s * ρ (r s)).re := by
    intro k θ r
    simp only [x, ← Complex.re_sum, Finset.mul_sum]
  -- the set of bad choices
  set Bad := univ.filter fun r : σ → R ↦ ∃ k, 2 * μ < ‖∑ s, c k s * ρ (r s)‖
  have hsub : Bad ⊆ univ.biUnion fun k : K ↦ D.biUnion fun θ ↦
      univ.filter fun r : σ → R ↦ μ ≤ ∑ s, x k θ s (r s) := by
    intro r hr
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨k, hk⟩ := hr
    obtain ⟨θ, hθ, hre⟩ := exists_dir_of_norm_gt hk
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨k, θ, hθ, by rw [hsumx]; exact hre⟩
  have hcardR : (0 : ℝ) < (Fintype.card R : ℝ) ^ N := by
    have : 0 < Fintype.card R := Fintype.card_pos
    positivity
  have hbound : (Bad.card : ℝ) < (Fintype.card R : ℝ) ^ N := by
    calc (Bad.card : ℝ)
        ≤ ((univ.biUnion fun k : K ↦ D.biUnion fun θ ↦
            univ.filter fun r : σ → R ↦ μ ≤ ∑ s, x k θ s (r s)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ k : K, ∑ θ ∈ D, ((univ.filter fun r : σ → R ↦
            μ ≤ ∑ s, x k θ s (r s)).card : ℝ) := by
          refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
          push_cast
          exact Finset.sum_le_sum fun k _ ↦ by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _k : K, ∑ _θ ∈ D, (Fintype.card R : ℝ) ^ N * exp (-(μ ^ 2) / (2 * N)) := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun θ hθ ↦ ?_
          exact card_le_of_ge hN (x k θ) (hx k θ hθ) (hmean k θ) μ hμ
      _ ≤ Fintype.card K * (4 * ((Fintype.card R : ℝ) ^ N * exp (-(μ ^ 2) / (2 * N)))) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
          gcongr
          exact_mod_cast Finset.card_le_four
      _ = (Fintype.card R : ℝ) ^ N * (4 * Fintype.card K * exp (-(μ ^ 2) / (2 * N))) := by ring
      _ < (Fintype.card R : ℝ) ^ N * 1 := mul_lt_mul_of_pos_left h hcardR
      _ = (Fintype.card R : ℝ) ^ N := mul_one _
  have hlt : Bad.card < (univ : Finset (σ → R)).card := by
    rw [Finset.card_univ, Fintype.card_fun]
    exact_mod_cast hbound
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨r, fun k ↦ ?_⟩
  by_contra hcon
  exact hr (Finset.mem_filter.2 ⟨Finset.mem_univ _, k, lt_of_not_ge hcon⟩)

end Funktor.Goose
