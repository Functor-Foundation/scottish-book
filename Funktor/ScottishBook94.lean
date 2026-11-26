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
import FormalConjectures.ScottishBook.«94»

/-!
# Scottish Book Problem 94: a law of large numbers on the cube

Proof of `ScottishBook94.scottish_book_94` (Bochner's answer as reported in the statement file),
by Chebyshev's inequality, written in our words. On the cube `[0, 1]ⁿ` the function `2ⁿ · weight`
is the product of the one-dimensional densities `2y` (first `k` coordinates) and `2 (1 - y)`
(the others), with means `2/3` and `1/3` and variance `1/18`. Integrals of products of functions of
separate coordinates factor (`integral_fintype_prod_eq_prod`), so the second moment of
`S - M` (with `S = x₁ + ⋯ + xₙ`, `M = (n + k) / 3`) against this density is `n / 18`: mixed terms
vanish because each centred coordinate has mean `0`. Hence the mass of `{|S - M| ≥ δ n}` is at most
`1 / (18 δ² n)`. Since `M / n → (1 + t) / 3`, the set `{S ≤ p n}` lies in `{|S - M| ≥ δ n}` for
large `n` when `p < (1 + t) / 3`, and its complement does when `p > (1 + t) / 3`. The hypothesis
`t < 1` is not used. The same bound gives the rate `1 / (18 δ² n)` (`variants.rate`); the printed
threshold fails already for `kₙ = 0` (`variants.printed_threshold`); at the threshold, for `n = 2m`
and `k = m`, the symmetry `x ↦ 1 - x ∘ π` exchanging the two halves of the coordinates gives the
value `1/2` (`variants.at_threshold`), since the hyperplane `{S = m}` is null.
-/

open ScottishBook94

namespace Funktor.ScottishBook94

open MeasureTheory Filter Topology Set

-- ### One-dimensional integrals

lemma integral_cubic (a b c d : ℝ) :
    ∫ y in Icc (0 : ℝ) 1, (a + b * y + c * y ^ 2 + d * y ^ 3) = a + b / 2 + c / 3 + d / 4 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun x : ℝ ↦ a * x + b / 2 * x ^ 2 + c / 3 * x ^ 3 + d / 4 * x ^ 4)
      (a + b * y + c * y ^ 2 + d * y ^ 3) y := by
    intro y _
    have h := ((((hasDerivAt_id' y).const_mul a).add ((hasDerivAt_pow 2 y).const_mul (b / 2))).add
      ((hasDerivAt_pow 3 y).const_mul (c / 3))).add ((hasDerivAt_pow 4 y).const_mul (d / 4))
    exact h.congr_deriv (by push_cast; ring)
  have hc : Continuous fun y : ℝ ↦ a + b * y + c * y ^ 2 + d * y ^ 3 := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  ring

/-- The one-dimensional densities. -/
noncomputable def dens (k i : ℕ) (y : ℝ) : ℝ := if i < k then 2 * y else 2 * (1 - y)

/-- Their means. -/
noncomputable def mean (k i : ℕ) : ℝ := if i < k then 2 / 3 else 1 / 3

lemma continuous_dens (k i : ℕ) : Continuous (dens k i) := by
  unfold dens
  split_ifs <;> fun_prop

lemma integral_dens (k i : ℕ) : ∫ y in Icc (0 : ℝ) 1, dens k i y = 1 := by
  unfold dens
  split_ifs
  · have := integral_cubic 0 2 0 0
    simp only [zero_add, add_zero, zero_mul, zero_div] at this
    rw [this]
    norm_num
  · have := integral_cubic 2 (-2) 0 0
    simp only [add_zero, zero_mul, zero_div] at this
    rw [show (fun y : ℝ ↦ 2 * (1 - y)) = fun y ↦ 2 + -2 * y by funext y; ring, this]
    norm_num

lemma integral_dens_mul_center (k i : ℕ) :
    ∫ y in Icc (0 : ℝ) 1, dens k i y * (y - mean k i) = 0 := by
  unfold dens mean
  split_ifs
  · rw [show (fun y : ℝ ↦ 2 * y * (y - 2 / 3)) = fun y ↦ 0 + (-4 / 3) * y + 2 * y ^ 2 + 0 * y ^ 3 by
      funext y; ring, integral_cubic]
    norm_num
  · rw [show (fun y : ℝ ↦ 2 * (1 - y) * (y - 1 / 3)) = fun y ↦ -2 / 3 + (8 / 3) * y + (-2) * y ^ 2 +
      0 * y ^ 3 by funext y; ring, integral_cubic]
    norm_num

lemma integral_dens_mul_center_sq (k i : ℕ) :
    ∫ y in Icc (0 : ℝ) 1, dens k i y * (y - mean k i) ^ 2 = 1 / 18 := by
  unfold dens mean
  split_ifs
  · rw [show (fun y : ℝ ↦ 2 * y * (y - 2 / 3) ^ 2) = fun y ↦ 0 + (8 / 9) * y + (-8 / 3) * y ^ 2 +
      2 * y ^ 3 by funext y; ring, integral_cubic]
    norm_num
  · rw [show (fun y : ℝ ↦ 2 * (1 - y) * (y - 1 / 3) ^ 2) = fun y ↦ 2 / 9 + (-14 / 9) * y +
      (10 / 3) * y ^ 2 + (-2) * y ^ 3 by funext y; ring, integral_cubic]
    norm_num

-- ### The cube

/-- The cube `[0, 1]ⁿ`. -/
def C (n : ℕ) : Set (Fin n → ℝ) := univ.pi fun _ ↦ Icc (0 : ℝ) 1

lemma isCompact_C (n : ℕ) : IsCompact (C n) := isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma integral_C_prod {n : ℕ} (g : Fin n → ℝ → ℝ) :
    ∫ x in C n, ∏ i, g i (x i) = ∏ i, ∫ y in Icc (0 : ℝ) 1, g i y := by
  rw [C, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod g

/-- The product density `2ⁿ · weight`. -/
noncomputable def D (n k : ℕ) (x : Fin n → ℝ) : ℝ := ∏ i : Fin n, dens k i (x i)

lemma D_eq (n k : ℕ) (x : Fin n → ℝ) : D n k x = 2 ^ n * weight n k x := by
  rw [D, weight, ← Fin.prod_const n (2 : ℝ), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  unfold dens
  split_ifs <;> ring

lemma continuous_D (n k : ℕ) : Continuous (D n k) := by
  unfold D
  exact continuous_finsetProd _ fun i _ ↦ (continuous_dens k i).comp (continuous_apply i)

lemma D_nonneg {n k : ℕ} {x : Fin n → ℝ} (hx : x ∈ C n) : 0 ≤ D n k x := by
  unfold D
  exact Finset.prod_nonneg fun i _ ↦ by
    have := hx i (mem_univ i)
    unfold dens
    split_ifs <;> linarith [this.1, this.2]

lemma integral_D (n k : ℕ) : ∫ x in C n, D n k x = 1 := by
  simp only [D]
  rw [integral_C_prod (fun i : Fin n ↦ dens k i)]
  simp [integral_dens]

/-- The centred sum. -/
noncomputable def T (n k : ℕ) (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, (x i - mean k i)

lemma second_moment (n k : ℕ) : ∫ x in C n, T n k x ^ 2 * D n k x = n / 18 := by
  have hint : ∀ i j : Fin n, IntegrableOn
      (fun x : Fin n → ℝ ↦ (x i - mean k i) * (x j - mean k j) * D n k x) (C n) := fun i j ↦
    ((by fun_prop : Continuous fun x : Fin n → ℝ ↦ (x i - mean k i) * (x j - mean k j)).mul
      (continuous_D n k)).continuousOn.integrableOn_compact (isCompact_C n)
  have hexp : ∀ x, T n k x ^ 2 * D n k x =
      ∑ i, ∑ j, (x i - mean k i) * (x j - mean k j) * D n k x := by
    intro x
    rw [T, sq, Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j]
  have hterm : ∀ i j : Fin n, ∫ x in C n, (x i - mean k i) * (x j - mean k j) * D n k x =
      if i = j then 1 / 18 else 0 := by
    intro i j
    have hprod : ∀ x : Fin n → ℝ, (x i - mean k i) * (x j - mean k j) * D n k x =
        ∏ l : Fin n, (dens k l (x l) * (if l = i then x l - mean k l else 1) *
          (if l = j then x l - mean k l else 1)) := by
      intro x
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
        Finset.prod_ite_eq', D]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hprod]
    rw [integral_C_prod (fun (l : Fin n) y ↦ dens k l y * (if l = i then y - mean k l else 1) *
      (if l = j then y - mean k l else 1))]
    split_ifs with hij
    · subst hij
      rw [Finset.prod_eq_single i (fun l _ hl ↦ by simp [hl, integral_dens]) (by simp)]
      simp only [↓reduceIte]
      rw [← integral_dens_mul_center_sq k i]
      congr 1
      funext y
      ring
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [↓reduceIte, if_neg hij, mul_one]
      exact integral_dens_mul_center k i
  simp_rw [hterm]
  simp
  ring

-- ### Chebyshev

lemma measurableSet_le_sum (n : ℕ) (c : ℝ) : MeasurableSet {x : Fin n → ℝ | ∑ i, x i ≤ c} :=
  measurableSet_le (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const

/-- Chebyshev's inequality on the cube. -/
lemma chebyshev {n k : ℕ} {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) {r : ℝ} (hr : 0 < r)
    (hAr : ∀ x ∈ C n ∩ A, r ≤ |T n k x|) :
    ∫ x in C n ∩ A, D n k x ≤ n / 18 / r ^ 2 := by
  have hcont : Continuous fun x ↦ T n k x ^ 2 / r ^ 2 * D n k x :=
    ((by unfold T; fun_prop : Continuous (T n k)).pow 2 |>.div_const _).mul (continuous_D n k)
  have hiC : IntegrableOn (fun x ↦ T n k x ^ 2 / r ^ 2 * D n k x) (C n) :=
    hcont.continuousOn.integrableOn_compact (isCompact_C n)
  calc ∫ x in C n ∩ A, D n k x
      ≤ ∫ x in C n ∩ A, T n k x ^ 2 / r ^ 2 * D n k x := by
        refine setIntegral_mono_on ((continuous_D n k).continuousOn.integrableOn_compact
          (isCompact_C n) |>.mono_set inter_subset_left) (hiC.mono_set inter_subset_left)
          ((isCompact_C n).measurableSet.inter hA) fun x hx ↦ ?_
        have h1 : 1 ≤ T n k x ^ 2 / r ^ 2 := by
          rw [le_div_iff₀ (by positivity), one_mul, ← sq_abs (T n k x)]
          exact pow_le_pow_left₀ hr.le (hAr x hx) 2
        nlinarith [D_nonneg (k := k) hx.1]
    _ ≤ ∫ x in C n, T n k x ^ 2 / r ^ 2 * D n k x :=
        setIntegral_mono_set hiC ((ae_restrict_iff' (isCompact_C n).measurableSet).mpr
          (ae_of_all _ fun x hx ↦ mul_nonneg (by positivity) (D_nonneg hx)))
          (ae_of_all _ inter_subset_left)
    _ = n / 18 / r ^ 2 := by
        simp_rw [div_mul_eq_mul_div, integral_div, second_moment]

-- ### The theorem

lemma sum_mean {n k : ℕ} (hk : k ≤ n) : ∑ i : Fin n, mean k i = (n + k) / 3 := by
  simp only [mean, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k).card = k := by
    rw [Fin.card_filter_val_lt, min_eq_right hk]
  have h2 : (Finset.univ.filter fun i : Fin n ↦ ¬ (i : ℕ) < k).card = n - k := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), h1,
      Finset.card_univ, Fintype.card_fin]
  rw [h1, h2, Nat.cast_sub hk]
  ring

lemma T_eq {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) : T n k x = ∑ i, x i - (n + k) / 3 := by
  rw [T, Finset.sum_sub_distrib, sum_mean hk]

lemma normalizedIntegral_eq (n k : ℕ) (p : ℝ) :
    normalizedIntegral n k p = ∫ x in C n ∩ {x | ∑ i, x i ≤ p * n}, D n k x := by
  rw [normalizedIntegral, ← integral_const_mul]
  have hset : {x : Fin n → ℝ | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ ∑ i, x i ≤ p * n} =
      C n ∩ {x | ∑ i, x i ≤ p * n} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, C, Set.mem_univ_pi]
  rw [hset]
  simp_rw [D_eq]

theorem scottish_book_94 : type_of% ScottishBook94.scottish_book_94 := by
  intro k t hk _ ht p
  have hM : Tendsto (fun n : ℕ ↦ ((n : ℝ) + k n) / 3 / n) atTop (𝓝 ((1 + t) / 3)) := by
    have : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + k n) / 3 / n = (1 + (k n : ℝ) / n) / 3 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      field_simp
    exact Tendsto.congr' (EventuallyEq.symm this) ((tendsto_const_nhds.add ht).div_const 3)
  have hnn : ∀ n, 0 ≤ normalizedIntegral n (k n) p := fun n ↦ by
    rw [normalizedIntegral_eq]
    exact setIntegral_nonneg ((isCompact_C n).measurableSet.inter (measurableSet_le_sum n _))
      fun x hx ↦ D_nonneg hx.1
  have hbound : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ (n : ℝ) / 18 / (δ * n) ^ 2) atTop (𝓝 0) := by
    intro δ hδ
    have : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 18 / (δ * n) ^ 2 = 1 / (18 * δ ^ 2) * (1 / n) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      field_simp
    rw [show (0 : ℝ) = 1 / (18 * δ ^ 2) * 0 by ring]
    exact Tendsto.congr' (EventuallyEq.symm this)
      (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)
  constructor
  · intro hp
    set δ := ((1 + t) / 3 - p) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hev : ∀ᶠ n : ℕ in atTop, p + δ ≤ ((n : ℝ) + k n) / 3 / n :=
      hM.eventually (eventually_ge_nhds (by rw [hδ]; linarith))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hbound δ hδ0)
      (Eventually.of_forall hnn) ?_
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [normalizedIntegral_eq]
    refine chebyshev (measurableSet_le_sum n _) (by positivity) fun x hx ↦ ?_
    rw [T_eq (hk n)]
    have hx2 : ∑ i, x i ≤ p * n := hx.2
    have : (p + δ) * n ≤ (n + k n) / 3 := by rwa [le_div_iff₀ hnpos] at hn
    rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
    nlinarith
  · intro hp
    set δ := (p - (1 + t) / 3) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hev : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + k n) / 3 / n ≤ p - δ :=
      hM.eventually (eventually_le_nhds (by rw [hδ]; linarith))
    have hcompl : ∀ n : ℕ, normalizedIntegral n (k n) p =
        1 - ∫ x in C n \ {x | ∑ i, x i ≤ p * n}, D n (k n) x := by
      intro n
      rw [normalizedIntegral_eq, ← integral_D n (k n),
        ← integral_inter_add_sdiff (measurableSet_le_sum n _)
          ((continuous_D n (k n)).continuousOn.integrableOn_compact (isCompact_C n))]
      ring
    have hlim : Tendsto (fun n : ℕ ↦ ∫ x in C n \ {x | ∑ i, x i ≤ p * n}, D n (k n) x) atTop
        (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hbound δ hδ0)
        (Eventually.of_forall fun n ↦ setIntegral_nonneg
          ((isCompact_C n).measurableSet.diff (measurableSet_le_sum n _))
          fun x hx ↦ D_nonneg hx.1) ?_
      filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      rw [sdiff_eq]
      refine chebyshev (measurableSet_le_sum n _).compl (by positivity) fun x hx ↦ ?_
      rw [T_eq (hk n)]
      have hx2 : p * n < ∑ i, x i := not_le.mp hx.2
      have : (n + k n) / 3 ≤ (p - δ) * n := by rwa [div_le_iff₀ hnpos] at hn
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    simp_rw [hcompl]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim

/- ### Variants -/

/-- The permutation exchanging the two halves of `Fin (m + m)`. -/
def swapHalves (m : ℕ) : Equiv.Perm (Fin (m + m)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)

lemma swapHalves_lt_iff (m : ℕ) (i : Fin (m + m)) : ((swapHalves m i : ℕ) < m ↔ ¬ (i : ℕ) < m) := by
  induction i using Fin.addCases with
  | left a => simp [swapHalves, a.isLt]
  | right a =>
    simp only [swapHalves, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left, Fin.val_castAdd,
      Fin.val_natAdd]
    omega

lemma volume_sum_eq {N : ℕ} (hN : 0 < N) (c : ℝ) :
    volume {x : Fin N → ℝ | ∑ i, x i = c} = 0 := by
  let L : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i, x i
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by simp [Finset.mul_sum] }
  have hL : ∀ x, L x = ∑ i, x i := fun _ ↦ rfl
  let v : Fin N → ℝ := fun _ ↦ c / N
  have hv : ∑ i, v i = c := by
    simp [v]; field_simp
  have hset : {x : Fin N → ℝ | ∑ i, x i = c} = (· + (-v)) ⁻¹' (LinearMap.ker L : Set _) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, hL, Pi.add_apply,
      Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib, hv]
    constructor <;> intro h <;> linarith
  rw [hset, measure_preimage_add_right]
  refine Measure.addHaar_submodule volume _ fun h ↦ ?_
  have : Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ) ∈ LinearMap.ker L := h ▸ Submodule.mem_top
  simp [LinearMap.mem_ker, hL] at this

lemma normalizedIntegral_eq_one_sub (n k : ℕ) (p : ℝ) : normalizedIntegral n k p =
    1 - ∫ x in C n ∩ {x | ∑ i, x i ≤ p * n}ᶜ, D n k x := by
  rw [normalizedIntegral_eq, ← integral_D n k, ← sdiff_eq,
    ← integral_inter_add_sdiff (measurableSet_le_sum n _)
      ((continuous_D n k).continuousOn.integrableOn_compact (isCompact_C n))]
  ring

/-- The value at the threshold for `n = m + m`, `k = m`, `p = 1/2`: by the symmetry
`x ↦ 1 - x ∘ swapHalves m`, which preserves the density and exchanges `{S ≤ m}` and `{S ≥ m}`, and
since the hyperplane `{S = m}` is null. -/
theorem normalizedIntegral_add_self_half (m : ℕ) (hm : 0 < m) :
    normalizedIntegral (m + m) m (1 / 2) = 1 / 2 := by
  have hpn : (1 / 2 : ℝ) * ((m + m : ℕ) : ℝ) = m := by push_cast; ring
  let e := MeasurableEquiv.arrowCongr' (swapHalves m) (MeasurableEquiv.subLeft (1 : ℝ))
  have hmp : MeasurePreserving e := volume_preserving_arrowCongr' _ _
    (Measure.measurePreserving_sub_left volume (1 : ℝ))
  have he : ∀ x : Fin (m + m) → ℝ, ∀ j, e x j = 1 - x ((swapHalves m).symm j) := fun _ _ ↦ rfl
  have hD : ∀ x, D (m + m) m (e x) = D (m + m) m x := by
    intro x
    simp only [D, he]
    rw [← Equiv.prod_comp (swapHalves m : Fin (m + m) ≃ Fin (m + m))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Equiv.symm_apply_apply, dens, swapHalves_lt_iff]
    split_ifs <;> ring
  have hsum : ∀ x : Fin (m + m) → ℝ,
      ∑ j, (1 - x ((swapHalves m).symm j)) = (m + m : ℝ) - ∑ i, x i := by
    intro x
    rw [Finset.sum_sub_distrib, Equiv.sum_comp (swapHalves m).symm x]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  have hC : ∀ x : Fin (m + m) → ℝ,
      (∀ j, 1 - x ((swapHalves m).symm j) ∈ Icc (0 : ℝ) 1) ↔ ∀ i, x i ∈ Icc (0 : ℝ) 1 := by
    intro x
    constructor
    · intro h i
      have := h (swapHalves m i)
      rw [Equiv.symm_apply_apply, mem_Icc] at this
      exact ⟨by linarith, by linarith⟩
    · intro h j
      have := h ((swapHalves m).symm j)
      rw [mem_Icc] at this ⊢
      exact ⟨by linarith, by linarith⟩
  have hpre : e ⁻¹' (C (m + m) ∩ {x | ∑ i, x i ≤ m}) =
      C (m + m) ∩ {x | (m : ℝ) ≤ ∑ i, x i} := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, C, mem_univ_pi, he, hsum, hC]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hsym : ∫ x in C (m + m) ∩ {x | (m : ℝ) ≤ ∑ i, x i}, D (m + m) m x =
      ∫ x in C (m + m) ∩ {x | ∑ i, x i ≤ m}, D (m + m) m x := by
    have h := hmp.setIntegral_preimage_emb e.measurableEmbedding (D (m + m) m)
      (C (m + m) ∩ {x | ∑ i, x i ≤ m})
    rw [hpre] at h
    simp_rw [hD] at h
    exact h
  have hae : (C (m + m) ∩ {x | (m : ℝ) ≤ ∑ i, x i} : Set (Fin (m + m) → ℝ)) =ᵐ[volume]
      (C (m + m) ∩ {x | ∑ i, x i ≤ 1 / 2 * ((m + m : ℕ) : ℝ)}ᶜ : Set (Fin (m + m) → ℝ)) := by
    rw [hpn, ae_eq_set]
    have hnull := volume_sum_eq (N := m + m) (by omega) m
    constructor
    · refine measure_mono_null (fun x hx ↦ ?_) hnull
      simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, not_and, not_not] at hx
      exact le_antisymm (hx.2 hx.1.1) hx.1.2
    · refine measure_mono_null (fun x hx ↦ ?_) hnull
      simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, not_and, not_le] at hx
      exact absurd hx.1.2.le (not_le.mpr (hx.2 hx.1.1))
  have h1 := normalizedIntegral_eq (m + m) m (1 / 2)
  have h2 := normalizedIntegral_eq_one_sub (m + m) m (1 / 2)
  rw [← setIntegral_congr_set hae, hsym, ← hpn] at h2
  rw [h1] at h2 ⊢
  linarith

theorem scottish_book_94_variants_rate :
    type_of% @ScottishBook94.scottish_book_94.variants.rate := by
  intro n k hk hn δ hδ p
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : (n : ℝ) / 18 / (δ * n) ^ 2 = 1 / (18 * δ ^ 2 * n) := by
    field_simp
  constructor
  · intro hp
    rw [normalizedIntegral_eq, ← hb]
    refine chebyshev (measurableSet_le_sum n _) (by positivity) fun x hx ↦ ?_
    rw [T_eq hk]
    have hx2 : ∑ i, x i ≤ p * n := hx.2
    have : p * n ≤ (n + k) / 3 - δ * n := by
      have := mul_le_mul_of_nonneg_right hp hnpos.le
      rwa [sub_mul, div_mul_eq_mul_div, mul_div_mul_comm, div_self hnpos.ne', mul_one] at this
    rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
    nlinarith
  · intro hp
    rw [normalizedIntegral_eq_one_sub, ← hb]
    refine sub_le_sub_left (chebyshev (measurableSet_le_sum n _).compl (by positivity)
      fun x hx ↦ ?_) 1
    rw [T_eq hk]
    have hx2 : p * n < ∑ i, x i := not_le.mp hx.2
    have : (n + k) / 3 + δ * n ≤ p * n := by
      have := mul_le_mul_of_nonneg_right hp hnpos.le
      rwa [add_mul, div_mul_eq_mul_div, mul_div_mul_comm, div_self hnpos.ne', mul_one] at this
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith

theorem scottish_book_94_variants_printed_threshold :
    type_of% ScottishBook94.scottish_book_94.variants.printed_threshold := by
  intro h
  have h1 := h (fun _ ↦ 0) 0 (fun _ ↦ Nat.zero_le _) (by norm_num) (by simp) (1 / 6) (by norm_num)
  have h0 := (scottish_book_94 (fun _ ↦ 0) 0 (fun _ ↦ Nat.zero_le _)
    (by norm_num) (by simp) (1 / 6)).1 (by norm_num)
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

theorem scottish_book_94_variants_at_threshold :
    type_of% ScottishBook94.scottish_book_94.variants.at_threshold := by
  intro m hm
  rw [two_mul]
  exact normalizedIntegral_add_self_half m hm

end Funktor.ScottishBook94
