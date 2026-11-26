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
import Funktor.P130.CosProd
import FormalConjecturesForMathlib.Probability.Lacunary.Estimates

/-!
# The two-factor trigonometric system

`f (pair j k) x = 2 cos (2π N(2j) x) cos (2π N(2k+1) x)`: bounded by `2`, continuous, orthonormal on
`[0, 1]` (the frequencies `N t` are dissociated: `N t > 4 (t + 1) (N 0 + ⋯ + N (t-1))`).
-/

open Complex Real MeasureTheory intervalIntegral Finset

namespace Funktor.P130

/-- If a signed sum of frequencies vanishes, every fiber sum from `t₀` on vanishes. -/
theorem fiber_sum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {t₀ : ℕ}
    (hm : Fintype.card ι ≤ 4 * (t₀ + 1)) (idx : ι → ℕ) (ε : ι → Bool)
    (h0 : ∑ t, sgn (ε t) * (N (idx t) : ℤ) = 0) :
    ∀ i, t₀ ≤ i → ∑ t ∈ univ.filter (fun t ↦ idx t = i), sgn (ε t) = 0 := by
  intro i hi
  set S := univ.image idx
  set δ : ℕ → ℤ := fun i ↦ ∑ t ∈ univ.filter (fun t ↦ idx t = i), sgn (ε t)
  have hsgn : ∀ b, |sgn b| = 1 := fun b ↦ by cases b <;> simp [sgn]
  have hsum : ∑ i ∈ S, δ i * N i = 0 := by
    rw [← h0, ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := S) (g := idx)
      (fun t _ ↦ mem_image_of_mem idx (mem_univ t))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [δ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [(mem_filter.1 ht).2]
  have hδ : ∑ i ∈ S, |δ i| ≤ Fintype.card ι := by
    calc ∑ i ∈ S, |δ i| ≤ ∑ i ∈ S, ∑ t ∈ univ.filter (fun t ↦ idx t = i), |sgn (ε t)| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t : ι, |sgn (ε t)| :=
          Finset.sum_fiberwise_of_maps_to (fun t _ ↦ mem_image_of_mem idx (mem_univ t)) _
      _ = Fintype.card ι := by simp [hsgn]
  have hN : ∀ t, t₀ ≤ t → Fintype.card ι * ∑ i ∈ range t, N i < N t := fun t ht ↦
    N_growth (hm.trans (by omega))
  by_cases hiS : i ∈ S
  · exact coeff_eq_zero_of_sum_eq_zero hN S δ (by exact_mod_cast hδ) hsum i hiS hi
  · rw [Finset.sum_eq_zero]
    intro t ht
    exact absurd (mem_filter.1 ht).2 fun h ↦ hiS (h ▸ mem_image_of_mem idx (mem_univ t))

/-- **Splitting.** A vanishing signed sum over two families of frequencies (even and odd
indices) vanishes on each family, provided the even indices are large. -/
theorem split_eq_zero {n t₀ : ℕ} (hn : 2 * n ≤ 4 * (t₀ + 1)) (j k : Fin n → ℕ)
    (hj : ∀ r, t₀ ≤ 2 * j r) (ε₁ ε₂ : Fin n → Bool)
    (h0 : ∑ r, sgn (ε₁ r) * (N (2 * j r) : ℤ) + ∑ r, sgn (ε₂ r) * (N (2 * k r + 1) : ℤ) = 0) :
    ∑ r, sgn (ε₁ r) * (N (2 * j r) : ℤ) = 0 := by
  set idx : Fin n ⊕ Fin n → ℕ := Sum.elim (fun r ↦ 2 * j r) (fun r ↦ 2 * k r + 1)
  set ε : Fin n ⊕ Fin n → Bool := Sum.elim ε₁ ε₂
  have hcard : Fintype.card (Fin n ⊕ Fin n) ≤ 4 * (t₀ + 1) := by simpa [two_mul] using hn
  have htot : ∑ t, sgn (ε t) * (N (idx t) : ℤ) = 0 := by
    rw [Fintype.sum_sum_type]; exact h0
  have hfib := fiber_sum_eq_zero hcard idx ε htot
  have heven : ∀ i ∈ univ.image (fun r ↦ 2 * j r),
      ∑ r ∈ univ.filter (fun r ↦ 2 * j r = i), sgn (ε₁ r) = 0 := by
    intro i hi
    obtain ⟨r₀, -, rfl⟩ := mem_image.1 hi
    have := hfib _ (hj r₀)
    rw [Finset.sum_filter, Fintype.sum_sum_type] at this
    simp only [idx, ε, Sum.elim_inl, Sum.elim_inr] at this
    have h2 : ∀ r, ¬ (2 * k r + 1 = 2 * j r₀) := fun r ↦ by omega
    simp only [h2, if_false, Finset.sum_const_zero, add_zero] at this
    rw [Finset.sum_filter]; exact this
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image (fun r ↦ 2 * j r))
    (g := fun r ↦ 2 * j r) (fun r _ ↦ mem_image_of_mem _ (mem_univ r))]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.sum_congr rfl fun r hr ↦ by rw [(mem_filter.1 hr).2], ← Finset.sum_mul, heven i hi,
    zero_mul]

/-- **Transfer.** If every vanishing signed sum of `a`s and `b`s has a vanishing `a`-part, the
products of cosines with frequencies `a` and `b` behave as if independent. -/
theorem integral_prod_cos_mul {n : ℕ} (a b : Fin n → ℤ)
    (H : ∀ ε₁ ε₂ : Fin n → Bool, ∑ r, sgn (ε₁ r) * a r + ∑ r, sgn (ε₂ r) * b r = 0 →
      ∑ r, sgn (ε₁ r) * a r = 0) :
    ∫ x in (0 : ℝ)..1, ∏ r, (Real.cos (2 * π * a r * x) * Real.cos (2 * π * b r * x)) =
      (∫ x in (0 : ℝ)..1, ∏ r, Real.cos (2 * π * a r * x)) *
        ∫ x in (0 : ℝ)..1, ∏ r, Real.cos (2 * π * b r * x) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul]
  simp only [← intervalIntegral.integral_ofReal, Complex.ofReal_prod, Complex.ofReal_mul]
  rw [integral_prod_cos, integral_prod_cos]
  set c : ℂ := ((2 : ℂ) ^ n)⁻¹
  set A : (Fin n → Bool) → ℤ := fun ε ↦ ∑ r, sgn (ε r) * a r
  set B : (Fin n → Bool) → ℤ := fun ε ↦ ∑ r, sgn (ε r) * b r
  have hexp : ∀ x : ℝ, ∏ r, ((Real.cos (2 * π * a r * x) : ℂ) * Real.cos (2 * π * b r * x)) =
      ∑ ε₁ : Fin n → Bool, ∑ ε₂ : Fin n → Bool,
        c * c * Complex.exp (2 * π * I * ((A ε₁ + B ε₂ : ℤ) : ℂ) * x) := by
    intro x
    rw [Finset.prod_mul_distrib, prod_cos_eq, prod_cos_eq, Fintype.card_fin, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ε₁ _ ↦ Finset.sum_congr rfl fun ε₂ _ ↦ ?_
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    simp only [A, B]
    push_cast
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum fun _ _ ↦
    (continuous_finsetSum _ fun _ _ ↦ by fun_prop).intervalIntegrable _ _]
  have hin : ∀ ε₁ : Fin n → Bool, ∫ x in (0 : ℝ)..1, ∑ ε₂ : Fin n → Bool,
      c * c * Complex.exp (2 * π * I * ((A ε₁ + B ε₂ : ℤ) : ℂ) * x) =
        ∑ ε₂ : Fin n → Bool, c * c * (if A ε₁ + B ε₂ = 0 then 1 else 0) := by
    intro ε₁
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦ Continuous.intervalIntegrable
      (by fun_prop) _ _]
    simp_rw [intervalIntegral.integral_const_mul, integral_exp_ite]
  simp_rw [hin]
  rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, mul_mul_mul_comm,
    Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε₂ _ ↦ ?_
  have hH := H ε₁ ε₂
  by_cases hA : A ε₁ = 0 <;> by_cases hB : B ε₂ = 0 <;> simp_all [A, B]

theorem N_strictMono : StrictMono N := by
  refine strictMono_nat_of_lt_succ fun t ↦ ?_
  have := N_growth (M := 1) (t := t + 1) (by omega)
  rw [one_mul, sum_range_succ] at this
  omega

theorem integral_cos_mul_cos_nat (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * π * a * x) * Real.cos (2 * π * b * x) =
      if a = b then 1 / 2 else 0 := by
  have hprod : ∀ x : ℝ, Real.cos (2 * π * a * x) * Real.cos (2 * π * b * x) =
      (Real.cos (2 * π * ((a - b : ℤ) : ℝ) * x) + Real.cos (2 * π * ((a + b : ℤ) : ℝ) * x)) / 2 := by
    intro x
    have e1 : 2 * π * ((a - b : ℤ) : ℝ) * x = 2 * π * a * x - 2 * π * b * x := by push_cast; ring
    have e2 : 2 * π * ((a + b : ℤ) : ℝ) * x = 2 * π * a * x + 2 * π * b * x := by push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    Lacunary.integral_cos_two_pi_int, Lacunary.integral_cos_two_pi_int]
  have h2 : (a + b : ℤ) ≠ 0 := by omega
  rw [if_neg h2]
  by_cases hab : a = b
  · subst hab; simp
  · have h1 : (a - b : ℤ) ≠ 0 := by omega
    rw [if_neg h1, if_neg hab]; simp

/-- The first family: `u j x = cos (2π N(2j) x)`. -/
noncomputable def u (j : ℕ) (x : ℝ) : ℝ := Real.cos (2 * π * N (2 * j) * x)

/-- The second family: `v k x = cos (2π N(2k+1) x)`. -/
noncomputable def v (k : ℕ) (x : ℝ) : ℝ := Real.cos (2 * π * N (2 * k + 1) * x)

/-- The system: `f (pair j k) = 2 u_j v_k`. -/
noncomputable def f (n : ℕ) (x : ℝ) : ℝ := 2 * u n.unpair.1 x * v n.unpair.2 x

theorem continuous_u (j : ℕ) : Continuous (u j) := by unfold u; fun_prop

theorem continuous_v (k : ℕ) : Continuous (v k) := by unfold v; fun_prop

theorem continuous_f (n : ℕ) : Continuous (f n) := by
  unfold f; exact (continuous_const.mul (continuous_u _)).mul (continuous_v _)

theorem abs_u_le (j : ℕ) (x : ℝ) : |u j x| ≤ 1 := Real.abs_cos_le_one _

theorem abs_v_le (k : ℕ) (x : ℝ) : |v k x| ≤ 1 := Real.abs_cos_le_one _

theorem abs_f_le (n : ℕ) (x : ℝ) : |f n x| ≤ 2 := by
  unfold f
  rw [abs_mul, abs_mul, abs_two]
  have := abs_u_le n.unpair.1 x
  have := abs_v_le n.unpair.2 x
  have : 0 ≤ |u n.unpair.1 x| := abs_nonneg _
  nlinarith [abs_nonneg (v n.unpair.2 x)]

/-- **Transfer** for the system: products over large first indices split. -/
theorem integral_prod_uv {n t₀ : ℕ} (hn : 2 * n ≤ 4 * (t₀ + 1)) (j k : Fin n → ℕ)
    (hj : ∀ r, t₀ ≤ 2 * j r) :
    ∫ x in (0 : ℝ)..1, ∏ r, (u (j r) x * v (k r) x) =
      (∫ x in (0 : ℝ)..1, ∏ r, u (j r) x) * ∫ x in (0 : ℝ)..1, ∏ r, v (k r) x := by
  have := integral_prod_cos_mul (fun r ↦ (N (2 * j r) : ℤ)) (fun r ↦ (N (2 * k r + 1) : ℤ))
    (fun ε₁ ε₂ h ↦ split_eq_zero hn j k hj ε₁ ε₂ h)
  simpa [u, v] using this

theorem integral_u_mul_u (j j' : ℕ) :
    ∫ x in (0 : ℝ)..1, u j x * u j' x = if j = j' then 1 / 2 else 0 := by
  unfold u
  rw [integral_cos_mul_cos_nat _ _ (N_pos _) (N_pos _)]
  simp [N_strictMono.injective.eq_iff]

theorem integral_v_mul_v (k k' : ℕ) :
    ∫ x in (0 : ℝ)..1, v k x * v k' x = if k = k' then 1 / 2 else 0 := by
  unfold v
  rw [integral_cos_mul_cos_nat _ _ (N_pos _) (N_pos _)]
  simp [N_strictMono.injective.eq_iff]

/-- **Orthonormality.** -/
theorem integral_f_mul_f (n m : ℕ) :
    ∫ x in (0 : ℝ)..1, f n x * f m x = if n = m then 1 else 0 := by
  have hprod : ∀ x, f n x * f m x =
      4 * ∏ r : Fin 2, (u (![n.unpair.1, m.unpair.1] r) x * v (![n.unpair.2, m.unpair.2] r) x) := by
    intro x; simp only [f, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul, integral_prod_uv (t₀ := 0) (by norm_num) _ _
    (fun _ ↦ Nat.zero_le _)]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [integral_u_mul_u, integral_v_mul_v]
  have key : n = m ↔ n.unpair.1 = m.unpair.1 ∧ n.unpair.2 = m.unpair.2 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      rw [← Nat.pair_unpair n, ← Nat.pair_unpair m, h1, h2]
  by_cases h1 : n.unpair.1 = m.unpair.1 <;> by_cases h2 : n.unpair.2 = m.unpair.2 <;>
    norm_num [h1, h2, key]

end Funktor.P130
