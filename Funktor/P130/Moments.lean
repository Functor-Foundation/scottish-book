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
import Funktor.P130.OneFamily
import Mathlib.Algebra.Order.Chebyshev

/-!
# Moments of the two-factor system

`∫₀¹ (∑_{n ∈ A} c_n f_n)^{2s} ≤ K_s (∑ c_n²)^s`. Indices with a large first coordinate are
transferred to the decoupled function `Φ(x, y) = ∑ c_n 2 u_{j n}(x) v_{k n}(y)` on `[0, 1]²`, bounded
by the one-family estimate in `y`, then (Jensen) in `x`; the finitely many small first coordinates
are bounded by the one-family estimate in the second family.
-/

open Real MeasureTheory intervalIntegral Finset

namespace Funktor.P130

/-- The constant of the one-family estimate. -/
noncomputable def C1 (s : ℕ) : ℝ := 4 * (2 * s).factorial * 4 ^ s

theorem C1_nonneg (s : ℕ) : 0 ≤ C1 s := by unfold C1; positivity

/-- The decoupled function. -/
noncomputable def Φ (A : Finset ℕ) (c : ℕ → ℝ) (x y : ℝ) : ℝ :=
  ∑ n ∈ A, c n * (2 * u n.unpair.1 x * v n.unpair.2 y)

theorem sum_f_eq_Φ (A : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) : ∑ n ∈ A, c n * f n x = Φ A c x x := rfl

theorem pow_Φ (A : Finset ℕ) (c : ℕ → ℝ) (x y : ℝ) (m : ℕ) :
    Φ A c x y ^ m = ∑ τ ∈ Fintype.piFinset fun _ : Fin m ↦ A,
      ((∏ r, 2 * c (τ r)) * ∏ r, u (τ r).unpair.1 x) * ∏ r, v (τ r).unpair.2 y := by
  rw [Φ, ← Fin.prod_const, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ ↦ by ring

theorem integral_y_pow_Φ (A : Finset ℕ) (c : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    ∫ y in (0 : ℝ)..1, Φ A c x y ^ m = ∑ τ ∈ Fintype.piFinset fun _ : Fin m ↦ A,
      ((∏ r, 2 * c (τ r)) * ∏ r, u (τ r).unpair.1 x) *
        ∫ y in (0 : ℝ)..1, ∏ r, v (τ r).unpair.2 y := by
  have hcv : ∀ τ : Fin m → ℕ, Continuous fun x ↦ ∏ r, v (τ r).unpair.2 x := fun τ ↦
    continuous_finsetProd _ fun r _ ↦ continuous_v _
  simp_rw [pow_Φ]
  rw [intervalIntegral.integral_finsetSum fun τ _ ↦ by
    exact (continuous_const.mul (hcv τ)).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul]

theorem continuous_integral_y_pow_Φ (A : Finset ℕ) (c : ℕ → ℝ) (m : ℕ) :
    Continuous fun x ↦ ∫ y in (0 : ℝ)..1, Φ A c x y ^ m := by
  simp_rw [integral_y_pow_Φ]
  exact continuous_finsetSum _ fun τ _ ↦ ((continuous_const.mul
    (continuous_finsetProd _ fun r _ ↦ continuous_u _)).mul continuous_const)

/-- **Transfer** to the decoupled function, for large first coordinates. -/
theorem integral_pow_Φ_diag {A : Finset ℕ} {t₀ m : ℕ} (hm : 2 * m ≤ 4 * (t₀ + 1))
    (hA : ∀ n ∈ A, t₀ ≤ 2 * n.unpair.1) (c : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..1, Φ A c x x ^ m = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Φ A c x y ^ m := by
  have hcu : ∀ τ : Fin m → ℕ, Continuous fun x ↦ ∏ r, u (τ r).unpair.1 x := fun τ ↦
    continuous_finsetProd _ fun r _ ↦ continuous_u _
  have hcv : ∀ τ : Fin m → ℕ, Continuous fun x ↦ ∏ r, v (τ r).unpair.2 x := fun τ ↦
    continuous_finsetProd _ fun r _ ↦ continuous_v _
  simp_rw [integral_y_pow_Φ, pow_Φ]
  rw [intervalIntegral.integral_finsetSum fun τ _ ↦ by
      exact ((continuous_const.mul (hcu τ)).mul (hcv τ)).intervalIntegrable _ _,
    intervalIntegral.integral_finsetSum fun τ _ ↦ by
      exact ((continuous_const.mul (hcu τ)).mul continuous_const).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hj : ∀ r, t₀ ≤ 2 * (τ r).unpair.1 := fun r ↦ hA _ (Fintype.mem_piFinset.1 hτ r)
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    ← prod_mul_distrib]
  rw [integral_prod_uv hm (fun r ↦ (τ r).unpair.1) (fun r ↦ (τ r).unpair.2) hj]

theorem unpair_injective : Function.Injective Nat.unpair := fun a b h ↦ by
  rw [← Nat.pair_unpair a, ← Nat.pair_unpair b, h]

/-- The coefficients of `Φ` in the second family. -/
noncomputable def b (A : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ A.filter (fun n ↦ n.unpair.2 = k), 2 * c n * u n.unpair.1 x

theorem continuous_b (A : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : Continuous (b A c k) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_u _)

theorem Φ_eq (A : Finset ℕ) (c : ℕ → ℝ) (x y : ℝ) :
    Φ A c x y = ∑ k ∈ A.image (fun n ↦ n.unpair.2), b A c k x * v k y := by
  rw [Φ, ← Finset.sum_fiberwise_of_maps_to (g := fun n ↦ n.unpair.2)
    (t := A.image fun n ↦ n.unpair.2) (fun n hn ↦ mem_image_of_mem _ hn)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [← (mem_filter.1 hn).2]; ring

theorem integral_pow_b_le (A : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) {s : ℕ} (hs : 0 < s) :
    ∫ x in (0 : ℝ)..1, b A c k x ^ (2 * s) ≤
      C1 s * (∑ n ∈ A.filter (fun n ↦ n.unpair.2 = k), (2 * c n) ^ 2) ^ s := by
  have hinj : Set.InjOn (fun n ↦ 2 * n.unpair.1) (A.filter (fun n ↦ n.unpair.2 = k) : Set ℕ) := by
    intro a ha a' ha' h
    simp only [coe_filter, Set.mem_ofPred_eq] at ha ha'
    refine unpair_injective (Prod.ext (by simpa using h) (ha.2.trans ha'.2.symm))
  have := integral_pow_le hinj (fun n ↦ 2 * c n) hs
  simpa [b, u, C1] using this

theorem integral_y_pow_Φ_le (A : Finset ℕ) (c : ℕ → ℝ) {s : ℕ} (hs : 0 < s) (x : ℝ) :
    ∫ y in (0 : ℝ)..1, Φ A c x y ^ (2 * s) ≤
      C1 s * (∑ k ∈ A.image (fun n ↦ n.unpair.2), b A c k x ^ 2) ^ s := by
  have hinj : Set.InjOn (fun k ↦ 2 * k + 1) (A.image (fun n ↦ n.unpair.2) : Set ℕ) :=
    fun a _ a' _ h ↦ by simp only at h; omega
  have := integral_pow_le hinj (fun k ↦ b A c k x) hs
  simp_rw [Φ_eq]
  simpa [v, C1] using this

/-- **Jensen.** If `∫ b_k^{2s} ≤ C a_k^s` for all `k`, then `∫ (∑ b_k²)^s ≤ C (∑ a_k)^s`. -/
theorem integral_pow_sum_sq_le {K : Finset ℕ} (bk : ℕ → ℝ → ℝ) (hb : ∀ k, Continuous (bk k))
    (a : ℕ → ℝ) (ha : ∀ k ∈ K, 0 ≤ a k) (hzero : ∀ k ∈ K, a k = 0 → ∀ x, bk k x = 0)
    {s : ℕ} (hs : 0 < s) {C : ℝ}
    (hbk : ∀ k ∈ K, ∫ x in (0 : ℝ)..1, bk k x ^ (2 * s) ≤ C * a k ^ s) :
    ∫ x in (0 : ℝ)..1, (∑ k ∈ K, bk k x ^ 2) ^ s ≤ C * (∑ k ∈ K, a k) ^ s := by
  set α := ∑ k ∈ K, a k
  have hα0 : 0 ≤ α := sum_nonneg ha
  rcases hα0.eq_or_lt with h0 | hpos
  · have hak : ∀ k ∈ K, a k = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).1 h0.symm
    have : ∀ x, ∑ k ∈ K, bk k x ^ 2 = 0 := fun x ↦
      sum_eq_zero fun k hk ↦ by rw [hzero k hk (hak k hk) x]; ring
    simp_rw [this]
    rw [← h0]
    simp [hs.ne']
  set K' := K.filter (fun k ↦ a k ≠ 0)
  have hapos : ∀ k ∈ K', 0 < a k := fun k hk ↦
    lt_of_le_of_ne (ha k (mem_filter.1 hk).1) (Ne.symm (mem_filter.1 hk).2)
  have hK' : ∀ x, ∑ k ∈ K, bk k x ^ 2 = ∑ k ∈ K', a k / α * (α / a k * bk k x ^ 2) := by
    intro x
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    split_ifs with h
    · field_simp
    · rw [hzero k hk (not_not.1 h) x]; ring
  have hsumK' : ∑ k ∈ K', a k = α := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · rfl
    · exact (not_not.1 h).symm
  have hw : ∑ k ∈ K', a k / α = 1 := by
    rw [← Finset.sum_div, hsumK', div_self hpos.ne']
  have hpt : ∀ x, (∑ k ∈ K, bk k x ^ 2) ^ s ≤
      ∑ k ∈ K', a k / α * ((α / a k) ^ s * bk k x ^ (2 * s)) := by
    intro x
    rw [hK']
    refine (Real.pow_arith_mean_le_arith_mean_pow K' _ _
      (fun k hk ↦ div_nonneg (hapos k hk).le hα0) hw (fun k hk ↦ ?_) s).trans_eq ?_
    · have := hapos k hk
      positivity
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, ← pow_mul]
  have hcont : ∀ k, Continuous fun x ↦ (α / a k) ^ s * bk k x ^ (2 * s) := fun k ↦
    continuous_const.mul ((hb k).pow _)
  calc _ ≤ ∫ x in (0 : ℝ)..1, ∑ k ∈ K', a k / α * ((α / a k) ^ s * bk k x ^ (2 * s)) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (Continuous.intervalIntegrable
            ((continuous_finsetSum _ fun k _ ↦ (hb k).pow 2).pow s) _ _)
          (Continuous.intervalIntegrable
            (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (hcont k)) _ _)
          fun x _ ↦ hpt x
    _ = ∑ k ∈ K', a k / α * ((α / a k) ^ s * ∫ x in (0 : ℝ)..1, bk k x ^ (2 * s)) := by
        rw [intervalIntegral.integral_finsetSum fun k _ ↦ by
          exact (continuous_const.mul (hcont k)).intervalIntegrable _ _]
        simp_rw [intervalIntegral.integral_const_mul]
    _ ≤ ∑ k ∈ K', a k / α * ((α / a k) ^ s * (C * a k ^ s)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have := hapos k hk
        gcongr
        exact hbk k (mem_filter.1 hk).1
    _ = ∑ k ∈ K', a k / α * (C * α ^ s) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have := (hapos k hk).ne'
        rw [div_pow]
        field_simp
    _ = C * α ^ s := by rw [← Finset.sum_mul, hw, one_mul]

/-- **The decoupled estimate.** -/
theorem integral_integral_pow_Φ_le (A : Finset ℕ) (c : ℕ → ℝ) {s : ℕ} (hs : 0 < s) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Φ A c x y ^ (2 * s) ≤
      C1 s * (C1 s * (4 * ∑ n ∈ A, c n ^ 2) ^ s) := by
  let K := A.image (fun n ↦ n.unpair.2)
  let a : ℕ → ℝ := fun k ↦ ∑ n ∈ A.filter (fun n ↦ n.unpair.2 = k), (2 * c n) ^ 2
  have ha : ∀ k ∈ K, 0 ≤ a k := fun k _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hzero : ∀ k ∈ K, a k = 0 → ∀ x, b A c k x = 0 := by
    intro k _ hk x
    have hc := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hk
    refine sum_eq_zero fun n hn ↦ ?_
    have : 2 * c n = 0 := pow_eq_zero_iff two_ne_zero |>.1 (hc n hn)
    rw [this, zero_mul]
  have hsum : ∑ k ∈ K, a k = 4 * ∑ n ∈ A, c n ^ 2 := by
    have := Finset.sum_fiberwise_of_maps_to (s := A) (t := A.image fun n ↦ n.unpair.2)
      (g := fun n ↦ n.unpair.2) (fun n hn ↦ mem_image_of_mem _ hn) (fun n ↦ (2 * c n) ^ 2)
    simp only [K, a]
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hcb := continuous_b A c
  calc _ ≤ ∫ x in (0 : ℝ)..1, C1 s * (∑ k ∈ K, b A c k x ^ 2) ^ s := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_
          fun x _ ↦ integral_y_pow_Φ_le A c hs x
        · exact (continuous_integral_y_pow_Φ A c _).intervalIntegrable _ _
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
    _ = C1 s * ∫ x in (0 : ℝ)..1, (∑ k ∈ K, b A c k x ^ 2) ^ s :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ C1 s * (C1 s * (∑ k ∈ K, a k) ^ s) := by
        refine mul_le_mul_of_nonneg_left ?_ (C1_nonneg s)
        exact integral_pow_sum_sq_le (K := K) (b A c) hcb a ha hzero hs (C := C1 s)
          fun k _ ↦ integral_pow_b_le A c k hs
    _ = _ := by rw [hsum]

/-- **Large first coordinates.** -/
theorem integral_pow_large {A : Finset ℕ} {s : ℕ} (hs : 0 < s)
    (hA : ∀ n ∈ A, s ≤ 2 * n.unpair.1) (c : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..1, (∑ n ∈ A, c n * f n x) ^ (2 * s) ≤
      C1 s * (C1 s * (4 * ∑ n ∈ A, c n ^ 2) ^ s) := by
  simp_rw [sum_f_eq_Φ]
  rw [integral_pow_Φ_diag (t₀ := s) (by omega) hA c]
  exact integral_integral_pow_Φ_le A c hs

/-- The coefficients of the system in the first family. -/
noncomputable def g (A : Finset ℕ) (c : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ A.filter (fun n ↦ n.unpair.1 = j), c n * v n.unpair.2 x

theorem continuous_g (A : Finset ℕ) (c : ℕ → ℝ) (j : ℕ) : Continuous (g A c j) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_v _)

theorem sum_f_eq_g (A : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) :
    ∑ n ∈ A, c n * f n x = ∑ j ∈ A.image (fun n ↦ n.unpair.1), 2 * u j x * g A c j x := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun n ↦ n.unpair.1)
    (t := A.image fun n ↦ n.unpair.1) (fun n hn ↦ mem_image_of_mem _ hn)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [← (mem_filter.1 hn).2, f]; ring

theorem integral_pow_g_le (A : Finset ℕ) (c : ℕ → ℝ) (j : ℕ) {s : ℕ} (hs : 0 < s) :
    ∫ x in (0 : ℝ)..1, g A c j x ^ (2 * s) ≤
      C1 s * (∑ n ∈ A.filter (fun n ↦ n.unpair.1 = j), c n ^ 2) ^ s := by
  have hinj : Set.InjOn (fun n ↦ 2 * n.unpair.2 + 1)
      (A.filter (fun n ↦ n.unpair.1 = j) : Set ℕ) := by
    intro a ha a' ha' h
    simp only [coe_filter, Set.mem_ofPred_eq] at ha ha'
    exact unpair_injective (Prod.ext (ha.2.trans ha'.2.symm) (by simp only at h; omega))
  have := integral_pow_le hinj c hs
  simpa [g, v, C1] using this

/-- **Small first coordinates** (`j < m`). -/
theorem integral_pow_small {A : Finset ℕ} {s m : ℕ} (hs : 0 < s) (hA : ∀ n ∈ A, n.unpair.1 < m)
    (c : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..1, (∑ n ∈ A, c n * f n x) ^ (2 * s) ≤
      (m : ℝ) ^ (2 * s) * 4 ^ s * C1 s * (∑ n ∈ A, c n ^ 2) ^ s := by
  set J := A.image (fun n ↦ n.unpair.1)
  have hJ : (J.card : ℝ) ≤ m := by
    have : J ⊆ range m := fun j hj ↦ by
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hj
      exact mem_range.2 (hA n hn)
    exact_mod_cast (card_le_card this).trans (card_range m).le
  have h2s : 2 * s = (2 * s - 1) + 1 := by omega
  have hpt : ∀ x, (∑ n ∈ A, c n * f n x) ^ (2 * s) ≤
      (J.card : ℝ) ^ (2 * s - 1) * (4 ^ s * ∑ j ∈ J, g A c j x ^ (2 * s)) := by
    intro x
    rw [sum_f_eq_g, ← (even_two_mul s).pow_abs]
    have h1 : |∑ j ∈ J, 2 * u j x * g A c j x| ≤ ∑ j ∈ J, 2 * |g A c j x| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_two]
      have := abs_u_le j x
      nlinarith [abs_nonneg (g A c j x), abs_nonneg (u j x)]
    calc |∑ j ∈ J, 2 * u j x * g A c j x| ^ (2 * s) ≤ (∑ j ∈ J, 2 * |g A c j x|) ^ (2 * s) :=
          pow_le_pow_left₀ (abs_nonneg _) h1 _
      _ ≤ (J.card : ℝ) ^ (2 * s - 1) * ∑ j ∈ J, (2 * |g A c j x|) ^ (2 * s) := by
          rw [h2s]
          exact pow_sum_le_card_mul_sum_pow (fun j _ ↦ by positivity) _
      _ = _ := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, (even_two_mul s).pow_abs, pow_mul]
          norm_num
  have hsumJ : ∑ j ∈ J, (∑ n ∈ A.filter (fun n ↦ n.unpair.1 = j), c n ^ 2) ^ s ≤
      J.card * (∑ n ∈ A, c n ^ 2) ^ s := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _) _
  have hσ : 0 ≤ (∑ n ∈ A, c n ^ 2) ^ s := pow_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) _
  calc _ ≤ ∫ x in (0 : ℝ)..1,
        (J.card : ℝ) ^ (2 * s - 1) * (4 ^ s * ∑ j ∈ J, g A c j x ^ (2 * s)) := by
        have := continuous_g A c
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun x _ ↦ hpt x
        · exact Continuous.intervalIntegrable
            ((continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_f n)).pow _) _ _
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
    _ = (J.card : ℝ) ^ (2 * s - 1) * (4 ^ s *
          ∑ j ∈ J, ∫ x in (0 : ℝ)..1, g A c j x ^ (2 * s)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum fun j _ ↦ by
            exact ((continuous_g A c j).pow _).intervalIntegrable _ _]
    _ ≤ (J.card : ℝ) ^ (2 * s - 1) * (4 ^ s *
          ∑ j ∈ J, C1 s * (∑ n ∈ A.filter (fun n ↦ n.unpair.1 = j), c n ^ 2) ^ s) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ integral_pow_g_le A c j hs) (pow_nonneg (by norm_num) _))
          (pow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ (J.card : ℝ) ^ (2 * s - 1) * (4 ^ s * (C1 s * (J.card * (∑ n ∈ A, c n ^ 2) ^ s))) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsumJ (C1_nonneg s)) (pow_nonneg (by norm_num) _))
          (pow_nonneg (Nat.cast_nonneg _) _)
    _ = (J.card : ℝ) ^ (2 * s) * 4 ^ s * C1 s * (∑ n ∈ A, c n ^ 2) ^ s := by
        rw [show (J.card : ℝ) ^ (2 * s) = (J.card : ℝ) ^ (2 * s - 1) * J.card by
          rw [← pow_succ, ← h2s]]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ _) (by positivity)) (C1_nonneg s)) hσ

/-- The constant of the moment estimate. -/
noncomputable def K (s : ℕ) : ℝ := 2 ^ (2 * s - 1) * ((s : ℝ) ^ (2 * s) * 4 ^ s * C1 s + C1 s * C1 s * 4 ^ s)

/-- **Moments of the system.** -/
theorem integral_pow_sum_f_le {s : ℕ} (hs : 0 < s) (A : Finset ℕ) (c : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..1, (∑ n ∈ A, c n * f n x) ^ (2 * s) ≤ K s * (∑ n ∈ A, c n ^ 2) ^ s := by
  set AS := A.filter (fun n ↦ 2 * n.unpair.1 < s)
  set AL := A.filter (fun n ↦ ¬ 2 * n.unpair.1 < s)
  set σ := ∑ n ∈ A, c n ^ 2
  have hσS : ∑ n ∈ AS, c n ^ 2 ≤ σ :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hσL : ∑ n ∈ AL, c n ^ 2 ≤ σ :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hS := integral_pow_small (m := s) hs (A := AS)
    (fun n hn ↦ by have := (mem_filter.1 hn).2; omega) c
  have hL := integral_pow_large hs (A := AL) (fun n hn ↦ by have := (mem_filter.1 hn).2; omega) c
  have hsplit : ∀ x, ∑ n ∈ A, c n * f n x = ∑ n ∈ AS, c n * f n x + ∑ n ∈ AL, c n * f n x :=
    fun x ↦ (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hcF : ∀ B : Finset ℕ, Continuous fun x ↦ ∑ n ∈ B, c n * f n x := fun B ↦
    continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_f n)
  have hpt : ∀ x, (∑ n ∈ A, c n * f n x) ^ (2 * s) ≤ 2 ^ (2 * s - 1) *
      ((∑ n ∈ AS, c n * f n x) ^ (2 * s) + (∑ n ∈ AL, c n * f n x) ^ (2 * s)) := by
    intro x
    rw [hsplit, ← (even_two_mul s).pow_abs, ← (even_two_mul s).pow_abs (∑ n ∈ AS, _),
      ← (even_two_mul s).pow_abs (∑ n ∈ AL, _)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) _).trans
      (add_pow_le (abs_nonneg _) (abs_nonneg _) _)
  have hσ0 : 0 ≤ σ := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hC1 := C1_nonneg s
  calc _ ≤ ∫ x in (0 : ℝ)..1, 2 ^ (2 * s - 1) *
        ((∑ n ∈ AS, c n * f n x) ^ (2 * s) + (∑ n ∈ AL, c n * f n x) ^ (2 * s)) := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun x _ ↦ hpt x
        · exact ((hcF A).pow _).intervalIntegrable _ _
        · exact (continuous_const.mul (((hcF AS).pow _).add ((hcF AL).pow _))).intervalIntegrable _ _
    _ = 2 ^ (2 * s - 1) * ((∫ x in (0 : ℝ)..1, (∑ n ∈ AS, c n * f n x) ^ (2 * s)) +
          ∫ x in (0 : ℝ)..1, (∑ n ∈ AL, c n * f n x) ^ (2 * s)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          (by exact ((hcF AS).pow _).intervalIntegrable _ _)
          (by exact ((hcF AL).pow _).intervalIntegrable _ _)]
    _ ≤ 2 ^ (2 * s - 1) * ((s : ℝ) ^ (2 * s) * 4 ^ s * C1 s * σ ^ s +
          C1 s * (C1 s * (4 * σ) ^ s)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (hS.trans ?_) (hL.trans ?_)) (by positivity)
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ sq_nonneg _)
            hσS s) (by positivity)
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) s) hC1) hC1
    _ = K s * σ ^ s := by rw [K, mul_pow]; ring

end Funktor.P130
