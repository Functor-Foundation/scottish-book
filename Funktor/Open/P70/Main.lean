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
import FormalConjectures.ScottishBook.«70»

/-!
# Scottish Book Problem 70: the lemma in its literal reading is elementary

Ulam's entry asks for a proof of an approximation lemma for real polynomials
`f(x₁, …, xₙ; t₁, …, t_r)` on the unit cube (see `FormalConjectures/ScottishBook/70.lean` for the
statement and the reading). In the reading recorded there (the hypothesis of condition (2) is a
uniform bound over all `x` in the cube) the lemma holds for an elementary reason, and for *all*
constants `K, ρ > 0`, in particular for `K = ρ = 1`. This is a remark on the wording of the
entry, not a result on Hilbert's fifth problem: nothing about group laws follows from a lemma
this weak, so the literal reading cannot be what Ulam intended.

The construction. Write `x = x₁`, `t = t₁`. Put `f₂ = f₁ + g + q`, where

* `g = (7 ε / 10) · P (x - η t)`, with `P` a polynomial within `1 / 100` of the clamp function
  `u ↦ max (-1) (min 1 (u / σ))` on `[-1, 1]` (Weierstrass), `η` so small that
  `|f₁((s, 0, …, 0); T)| ≤ ε / 50` for `s ≤ η`, and `σ = η K ε / (4 ρ)`: a small moving front near
  `x = 0`, which puts parameter points with `|t₁' - t₁''| ≥ K ε / (2 ρ)` at uniform distance
  greater than `ε`;
* `q = ∑ᵢ xᵢ (1 - xᵢ) ^ N · aᵢ` with `N` large: uniformly small, and it sets the derivatives at
  `x = 0` to `∂f₂/∂x₁(0; T) = 2 ρ t₁`, `∂f₂/∂xᵢ(0; T) = 0` for `i ≠ 1`.

Then (1) and (3) are immediate, and in (2) the hypothesis fails whenever the conclusion does.

* `ulam_all`: the lemma for all `K, ρ, ε > 0`.
* `main`: the statement `scottish_book_70`.
* `unit_constants`: the statement `scottish_book_70.variants.unit_constants`.
-/

open MvPolynomial Set

namespace Funktor.Open.P70

open ScottishBook70

variable {n r : ℕ}

/-- `N s (1 - s) ^ N ≤ 1` on `[0, 1]`. -/
theorem mul_one_sub_pow_le (N : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (N : ℝ) * (s * (1 - s) ^ N) ≤ 1 := by
  have h2 : 1 + (N : ℝ) * s ≤ (1 + s) ^ N := one_add_mul_le_pow (by linarith) N
  have h4 : 0 ≤ (1 - s) ^ N := pow_nonneg (by linarith) N
  have h3 : (1 + s) ^ N * (1 - s) ^ N ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  calc (N : ℝ) * (s * (1 - s) ^ N) ≤ (1 + N * s) * (1 - s) ^ N := by nlinarith
    _ ≤ (1 + s) ^ N * (1 - s) ^ N := mul_le_mul_of_nonneg_right h2 h4
    _ ≤ 1 := h3

theorem ev_add (p q : MvPolynomial (Fin n ⊕ Fin r) ℝ) (x : Fin n → ℝ) (t : Fin r → ℝ) :
    ev (p + q) x t = ev p x t + ev q x t := map_add _ _ _

theorem ev_sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin n ⊕ Fin r) ℝ)
    (x : Fin n → ℝ) (t : Fin r → ℝ) : ev (∑ i ∈ s, p i) x t = ∑ i ∈ s, ev (p i) x t :=
  map_sum _ _ _

/-- Evaluation of a one-variable polynomial composed with a polynomial in `x, t`. -/
theorem ev_aeval (P : Polynomial ℝ) (g : MvPolynomial (Fin n ⊕ Fin r) ℝ) (x : Fin n → ℝ)
    (t : Fin r → ℝ) : ev (Polynomial.aeval g P) x t = P.eval (ev g x t) := by
  unfold ev
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, MvPolynomial.algebraMap_eq, eval_C]

/-- The derivative at `x = 0` of the correction term `xⱼ (1 - xⱼ) ^ N · b`. -/
theorem ev_pderiv_term (N : ℕ) (i j : Fin n) (b : MvPolynomial (Fin n ⊕ Fin r) ℝ)
    (T : Fin r → ℝ) :
    ev (pderiv (Sum.inl i) (X (Sum.inl j) * (1 - X (Sum.inl j)) ^ N * b)) 0 T
      = if j = i then ev b 0 T else 0 := by
  unfold ev
  rw [Derivation.leibniz, Derivation.leibniz]
  by_cases h : j = i
  · subst h
    simp [pderiv_X]
  · simp [pderiv_X, h]

/-- The unit cube in all the variables `x`, `t`. -/
def cube (n r : ℕ) : Set (Fin n ⊕ Fin r → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 1

theorem isCompact_cube : IsCompact (cube n r) := isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem elim_mem_cube {x : Fin n → ℝ} (hx : x ∈ unitCube n) {t : Fin r → ℝ}
    (ht : t ∈ unitCube r) : Sum.elim x t ∈ cube n r := by
  intro k _
  cases k with
  | inl i => exact hx i (Set.mem_univ i)
  | inr j => exact ht j (Set.mem_univ j)

theorem zero_mem_unitCube (m : ℕ) : (0 : Fin m → ℝ) ∈ unitCube m :=
  fun _ _ ↦ ⟨le_rfl, zero_le_one⟩

theorem single_mem_unitCube (i₀ : Fin n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Pi.single i₀ s ∈ unitCube n := by
  intro i _
  by_cases hi : i = i₀
  · rw [hi, Pi.single_eq_same]; exact ⟨hs0, hs1⟩
  · rw [Pi.single_eq_of_ne hi]; exact ⟨le_rfl, zero_le_one⟩

/-- Step 1: a polynomial vanishing at `x = 0` is uniformly small on a short segment of the
`x_{i₀}`-axis. -/
theorem exists_small_segment (i₀ : Fin n) (f₁ : MvPolynomial (Fin n ⊕ Fin r) ℝ)
    (hf₁ : ∀ t ∈ unitCube r, ev f₁ 0 t = 0) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ s ∈ Set.Icc 0 η, ∀ T ∈ unitCube r,
      |ev f₁ (Pi.single i₀ s) T| ≤ δ' := by
  have huc := (isCompact_cube (n := n) (r := r)).uniformContinuousOn_of_continuous
    (MvPolynomial.continuous_eval f₁).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc δ' hδ'
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, ?_⟩
  intro s hs T hT
  have hs1 : s ≤ 1 := hs.2.trans (min_le_right _ _)
  have hsδ : s < δ := lt_of_le_of_lt (hs.2.trans (min_le_left _ _)) (by linarith)
  have hd : dist (Sum.elim (Pi.single i₀ s) T) (Sum.elim (0 : Fin n → ℝ) T) < δ := by
    rw [dist_pi_lt_iff hδ]
    intro k
    cases k with
    | inl i =>
      by_cases hi : i = i₀
      · rw [hi]
        simpa [Real.dist_eq, abs_of_nonneg hs.1] using hsδ
      · simpa [Pi.single_eq_of_ne hi] using hδ
    | inr j => simpa using hδ
  have key := h _ (elim_mem_cube (single_mem_unitCube i₀ hs.1 hs1) hT) _
    (elim_mem_cube (zero_mem_unitCube n) hT) hd
  rw [Real.dist_eq] at key
  have h00 : eval (Sum.elim (0 : Fin n → ℝ) T) f₁ = 0 := hf₁ T hT
  rw [h00, sub_zero] at key
  exact key.le

/-- Step 2: a polynomial approximation of a steep front on `[-1, 1]`. -/
theorem exists_front {σ : ℝ} (hσ0 : 0 < σ) :
    ∃ P : Polynomial ℝ, (∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u| ≤ 1 + 1 / 100) ∧
      (∀ u ∈ Set.Icc (-1 : ℝ) 1, σ ≤ u → |P.eval u - 1| < 1 / 100) ∧
      (∀ u ∈ Set.Icc (-1 : ℝ) 1, u ≤ -σ → |P.eval u - (-1)| < 1 / 100) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun u ↦ max (-1) (min 1 (u / σ)) := ⟨_, rfl⟩
  have hφc : Continuous φ := by
    rw [hφ]
    exact continuous_const.max (continuous_const.min (continuous_id.div_const σ))
  have hφ1 : ∀ u, σ ≤ u → φ u = 1 := by
    intro u hu
    have h1 : 1 ≤ u / σ := by rwa [le_div_iff₀ hσ0, one_mul]
    rw [hφ]
    simp only
    rw [min_eq_left h1, max_eq_right (by norm_num)]
  have hφm1 : ∀ u, u ≤ -σ → φ u = -1 := by
    intro u hu
    have h1 : u / σ ≤ -1 := by rw [div_le_iff₀ hσ0]; linarith
    rw [hφ]
    simp only
    rw [min_eq_right (h1.trans (by norm_num)), max_eq_left h1]
  have hφabs : ∀ u, |φ u| ≤ 1 := by
    intro u
    rw [hφ, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 φ hφc.continuousOn (1 / 100)
    (by norm_num)
  refine ⟨P, fun u hu ↦ ?_, fun u hu hσu ↦ ?_, fun u hu hσu ↦ ?_⟩
  · have hPu := abs_lt.1 (hP u hu)
    have hφu := abs_le.1 (hφabs u)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h := hP u hu
    rwa [hφ1 u hσu] at h
  · have h := hP u hu
    rwa [hφm1 u hσu] at h

/-- Step 3: a uniformly small polynomial with prescribed `x`-derivatives at `x = 0`. -/
theorem exists_correction (a : Fin n → MvPolynomial (Fin n ⊕ Fin r) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : MvPolynomial (Fin n ⊕ Fin r) ℝ,
      (∀ x ∈ unitCube n, ∀ t ∈ unitCube r, |ev q x t| ≤ δ) ∧
      ∀ i T, dxAtZero q i T = ev (a i) 0 T := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ v ∈ cube n r, ∑ i, |eval v (a i)| ≤ M := by
    have hcont : Continuous fun v : Fin n ⊕ Fin r → ℝ ↦ ∑ i, |eval v (a i)| :=
      continuous_finsetSum _ fun i _ ↦ (MvPolynomial.continuous_eval (a i)).abs
    obtain ⟨M, hM⟩ := (isCompact_cube (n := n) (r := r)).exists_bound_of_continuousOn
      hcont.continuousOn
    exact ⟨M, fun v hv ↦ (le_abs_self _).trans (hM v hv)⟩
  have hM0 : 0 ≤ M :=
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg _).trans
      (hM _ (elim_mem_cube (zero_mem_unitCube n) (zero_mem_unitCube r)))
  obtain ⟨N, hN⟩ := exists_nat_gt (M / δ)
  have hNM : M < N * δ := (div_lt_iff₀ hδ).1 hN
  have hNpos : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  refine ⟨∑ i, X (Sum.inl i) * (1 - X (Sum.inl i)) ^ N * a i, ?_, ?_⟩
  · intro x hx t ht
    have h1 : |ev (∑ i, X (Sum.inl i) * (1 - X (Sum.inl i)) ^ N * a i) x t|
        ≤ ∑ i, 1 / (N : ℝ) * |eval (Sum.elim x t) (a i)| := by
      rw [ev_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hxi := hx i (Set.mem_univ i)
      have hb := mul_one_sub_pow_le N hxi.1 hxi.2
      have hnn : 0 ≤ x i * (1 - x i) ^ N := mul_nonneg hxi.1 (pow_nonneg (by linarith [hxi.2]) N)
      have he : ev (X (Sum.inl i) * (1 - X (Sum.inl i)) ^ N * a i) x t
          = x i * (1 - x i) ^ N * eval (Sum.elim x t) (a i) := by simp [ev]
      rw [he, abs_mul, abs_of_nonneg hnn]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [le_div_iff₀ hNpos]
      linarith
    rw [← Finset.mul_sum] at h1
    have h2 := hM _ (elim_mem_cube hx ht)
    have h3 : 1 / (N : ℝ) * ∑ i, |eval (Sum.elim x t) (a i)| ≤ 1 / (N : ℝ) * M :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 1 / (N : ℝ) * M ≤ δ := by
      rw [one_div_mul_eq_div, div_le_iff₀ hNpos]
      linarith
    linarith
  · intro i T
    unfold dxAtZero
    rw [map_sum, ev_sum]
    simp_rw [ev_pderiv_term]
    rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]

/-- Ulam's lemma in the literal reading, for all positive constants `K`, `ρ` and every `ε > 0`. -/
theorem ulam_all (i₀ : Fin n) (j₀ : Fin r) (f₁ : MvPolynomial (Fin n ⊕ Fin r) ℝ)
    (hf₁ : ∀ t ∈ unitCube r, ev f₁ 0 t = 0) {K ρ ε : ℝ} (hK : 0 < K) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ f₂ : MvPolynomial (Fin n ⊕ Fin r) ℝ, UlamConditions f₁ f₂ K ρ ε := by
  classical
  obtain ⟨η, hη0, hη1, hη⟩ := exists_small_segment i₀ f₁ hf₁ (δ' := ε / 50) (by positivity)
  -- the moving front
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * ρ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = K * ε / c := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hcw : c * w = K * ε := by rw [hw]; field_simp
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = η * w / 2 := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  obtain ⟨P, hPb, hP1, hPm1⟩ := exists_front hσ0
  obtain ⟨g, hg⟩ : ∃ g : MvPolynomial (Fin n ⊕ Fin r) ℝ, g = C (7 * ε / 10) *
      Polynomial.aeval (X (Sum.inl i₀) - C η * X (Sum.inr j₀)) P := ⟨_, rfl⟩
  have hgev : ∀ x t, ev g x t = 7 * ε / 10 * P.eval (x i₀ - η * t j₀) := by
    intro x t
    have h1 := ev_aeval P (X (Sum.inl i₀) - C η * X (Sum.inr j₀)) x t
    have h2 : ev (X (Sum.inl i₀) - C η * X (Sum.inr j₀) : MvPolynomial (Fin n ⊕ Fin r) ℝ) x t
        = x i₀ - η * t j₀ := by simp [ev]
    rw [h2] at h1
    rw [hg, ← h1]
    simp [ev]
  -- the correction of the derivatives at `x = 0`
  obtain ⟨q, hqb, hqD⟩ := exists_correction (fun i : Fin n ↦
    (if i = i₀ then C c * X (Sum.inr j₀) else 0) - pderiv (Sum.inl i) (f₁ + g))
    (δ := ε / 50) (by positivity)
  have hf₂ev : ∀ x t, ev (f₁ + g + q) x t = ev f₁ x t + ev g x t + ev q x t := by
    intro x t
    rw [ev_add, ev_add]
  have hD : ∀ i T, dxAtZero (f₁ + g + q) i T = if i = i₀ then c * T j₀ else 0 := by
    intro i T
    have h1 : dxAtZero (f₁ + g + q) i T
        = ev (pderiv (Sum.inl i) (f₁ + g)) 0 T + dxAtZero q i T := by
      unfold dxAtZero
      rw [map_add, ev_add]
    rw [h1, hqD]
    by_cases hi : i = i₀
    · simp [hi, ev]
    · simp [hi, ev]
  refine ⟨f₁ + g + q, ?_, ?_, ?_⟩
  · -- condition (1)
    intro x hx t ht
    have hu : x i₀ - η * t j₀ ∈ Set.Icc (-1 : ℝ) 1 := by
      have hxi := hx i₀ (Set.mem_univ _)
      have htj := ht j₀ (Set.mem_univ _)
      constructor <;> nlinarith [hxi.1, hxi.2, htj.1, htj.2]
    have hgb : |ev g x t| ≤ 7 * ε / 10 * (1 + 1 / 100) := by
      rw [hgev, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hPb _ hu) (by positivity)
    have hqx := hqb x hx t ht
    have hsub : ev f₁ x t - ev (f₁ + g + q) x t = -(ev g x t + ev q x t) := by
      rw [hf₂ev]; ring
    rw [hsub, abs_neg]
    have hgq := abs_le.1 hgb
    have hqq := abs_le.1 hqx
    rw [abs_lt]
    constructor <;> linarith
  · -- condition (2)
    intro T' hT' T'' hT'' hyp i
    rw [hD, hD]
    by_cases hi : i = i₀
    · rw [if_pos hi, if_pos hi]
      by_contra hcon
      rw [not_lt, ← mul_sub, abs_mul, abs_of_pos hc0, ← hcw] at hcon
      have hwd : w ≤ |T' j₀ - T'' j₀| := le_of_mul_le_mul_left hcon hc0
      have ha' := hT' j₀ (Set.mem_univ _)
      have hb' := hT'' j₀ (Set.mem_univ _)
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s = η * (T' j₀ + T'' j₀) / 2 := ⟨_, rfl⟩
      have hs0 : 0 ≤ s := by
        rw [hs]; have := mul_nonneg hη0.le (add_nonneg ha'.1 hb'.1); linarith
      have hsη : s ≤ η := by
        rw [hs]; nlinarith [ha'.2, hb'.2]
      have hx := single_mem_unitCube i₀ hs0 (hsη.trans hη1)
      have hy := hyp _ hx
      rw [hf₂ev, hf₂ev, hgev, hgev, Pi.single_eq_same] at hy
      have hf' := abs_le.1 (hη s ⟨hs0, hsη⟩ T' hT')
      have hf'' := abs_le.1 (hη s ⟨hs0, hsη⟩ T'' hT'')
      have hq' := abs_le.1 (hqb _ hx T' hT')
      have hq'' := abs_le.1 (hqb _ hx T'' hT'')
      obtain ⟨u, hu⟩ : ∃ u : ℝ, u = η * (T' j₀ - T'' j₀) / 2 := ⟨_, rfl⟩
      have e1 : s - η * T' j₀ = -u := by rw [hs, hu]; ring
      have e2 : s - η * T'' j₀ = u := by rw [hs, hu]; ring
      rw [e1, e2] at hy
      have hu1 : u ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [hu]; constructor <;> nlinarith [ha'.1, ha'.2, hb'.1, hb'.2]
      have hu2 : -u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hu1.2], by linarith [hu1.1]⟩
      have h7 : 0 < 7 * ε / 10 := by positivity
      rw [abs_lt] at hy
      rcases le_abs.1 hwd with hpos | hneg
      · -- `t₁' - t₁'' ≥ w`: `u ≥ σ`
        have huσ : σ ≤ u := by rw [hσ, hu]; nlinarith
        have hA := abs_lt.1 (hP1 u hu1 huσ)
        have hB := abs_lt.1 (hPm1 (-u) hu2 (by linarith))
        have m1 := mul_lt_mul_of_pos_left hA.1 h7
        have m2 := mul_lt_mul_of_pos_left hB.2 h7
        linarith [hy.1, hy.2]
      · -- `t₁'' - t₁' ≥ w`: `u ≤ -σ`
        have huσ : u ≤ -σ := by rw [hσ, hu]; nlinarith
        have hA := abs_lt.1 (hPm1 u hu1 huσ)
        have hB := abs_lt.1 (hP1 (-u) hu2 (by linarith))
        have m1 := mul_lt_mul_of_pos_left hA.2 h7
        have m2 := mul_lt_mul_of_pos_left hB.1 h7
        linarith [hy.1, hy.2]
    · rw [if_neg hi, if_neg hi, sub_zero, abs_zero]
      positivity
  · -- condition (3)
    refine ⟨i₀, fun _ ↦ 1, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ 0,
      fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [hD, hD, if_pos rfl, if_pos rfl, mul_one, mul_zero, sub_zero, abs_of_pos hc0, hc]
    linarith

/-- The statement `scottish_book_70`: one may take `K = ρ = 1` (any positive constants work). -/
theorem main : type_of% @scottish_book_70 := by
  intro n r hn hr f₁ hf₁
  exact ⟨1, one_pos, 1, one_pos, fun ε hε ↦
    ulam_all ⟨0, hn⟩ ⟨0, hr⟩ f₁ hf₁ one_pos one_pos hε⟩

/-- The statement `scottish_book_70.variants.unit_constants`. -/
theorem unit_constants : type_of% @scottish_book_70.variants.unit_constants := by
  intro n r hn hr f₁ hf₁ ε hε
  exact ulam_all ⟨0, hn⟩ ⟨0, hr⟩ f₁ hf₁ one_pos one_pos hε

end Funktor.Open.P70
