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
import FormalConjectures.ScottishBook.«83»

/-!
# Scottish Book Problem 83: a pointwise Hölder function that is not Hölder

Proof of `ScottishBook83.scottish_book_83` with `f x = x sin (exp (1/x))` (and `f 0 = 0`), `M = 1`,
`α = 1/2`. Away from `0` the function is differentiable, so `|f (x + h) - f x| ≤ c |h| ≤ |h| ^ α`
for small `h`; at `0`, `|f h| ≤ |h| ≤ |h| ^ α`. On `[0, 1]` it is not Hölder for any exponent: the
points `t = 1 / log (π/2 + 2πk)` and `s = 1 / log (π + 2πk)` have `f t = t`, `f s = 0` and
`|t - s| ≤ 1 / (4k)`, while `t ≥ 1 / (2 log (4k))` decays only logarithmically.

(The function differs from Marcinkiewicz's triangles in the addendum but has the same features.)

The easy positive part noted in the problem (`variants.dense_intervals`) is the Baire category
argument: the closed sets where the bound holds for all `0 < |h| ≤ 1/(n+1)` cover the line.
-/

open ScottishBook83

namespace Funktor.ScottishBook83

open Real Filter Topology Set Asymptotics

/-- The counterexample `x sin (exp (1/x))`. -/
noncomputable def f (x : ℝ) : ℝ := x * sin (exp x⁻¹)

lemma abs_f_le (x : ℝ) : |f x| ≤ |x| := by
  rw [f, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

lemma differentiableAt_f {x : ℝ} (hx : x ≠ 0) : DifferentiableAt ℝ f x := by
  unfold f; fun_prop (disch := assumption)

lemma continuous_f : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : f 0 = 0 := by simp [f]
    rw [ContinuousAt, h0]
    exact squeeze_zero_norm (fun h ↦ by simpa using abs_f_le h) tendsto_norm_zero
  · exact (differentiableAt_f hx).continuousAt

/-- A function differentiable at `x` satisfies the pointwise condition with `M = 1`, any `α < 1`. -/
lemma eventually_le_of_differentiableAt {g : ℝ → ℝ} {x α : ℝ} (hα : α < 1)
    (hg : DifferentiableAt ℝ g x) : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |g (x + h) - g x| ≤ 1 * |h| ^ α := by
  have hO : (fun h ↦ g (x + h) - g x) =O[𝓝 0] fun h ↦ h := by
    have := hg.hasDerivAt.isBigO_sub.comp_tendsto
      (show Tendsto (fun h : ℝ ↦ x + h) (𝓝 0) (𝓝 x) from
        (continuous_const_add x).tendsto' 0 x (by simp))
    simpa [Function.comp_def] using this
  obtain ⟨c, hc, hcO⟩ := hO.exists_pos
  have hr : Tendsto (fun h : ℝ ↦ |h| ^ (1 - α)) (𝓝 0) (𝓝 0) := by
    have := (continuous_abs.tendsto (0 : ℝ)).rpow_const (p := 1 - α) (Or.inr (by linarith))
    simpa [Real.zero_rpow (show (1 - α) ≠ 0 by linarith)] using this
  have hsmall : ∀ᶠ h in 𝓝 (0 : ℝ), |h| ^ (1 - α) < c⁻¹ :=
    (tendsto_order.1 hr).2 _ (inv_pos.2 hc)
  have hbound := hcO.bound
  filter_upwards [nhdsWithin_le_nhds hsmall, nhdsWithin_le_nhds hbound, self_mem_nhdsWithin]
    with h h1 h2 h3
  have hpos : 0 < |h| := abs_pos.2 h3
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h2
  have hsplit : |h| = |h| ^ (1 - α) * |h| ^ α := by
    rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
  calc |g (x + h) - g x| ≤ c * |h| := h2
    _ = c * |h| ^ (1 - α) * |h| ^ α := by rw [mul_assoc, ← hsplit]
    _ ≤ c * c⁻¹ * |h| ^ α := by gcongr
    _ = 1 * |h| ^ α := by rw [mul_inv_cancel₀ hc.ne']

lemma pointwise (x : ℝ) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ), |f (x + h) - f x| ≤ 1 * |h| ^ (1 / 2 : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h1 : ∀ᶠ h in 𝓝 (0 : ℝ), |h| < 1 := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by norm_num))
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with h h1 h2
    have h0 : f 0 = 0 := by simp [f]
    rw [zero_add, h0, sub_zero, one_mul]
    calc |f h| ≤ |h| := abs_f_le h
      _ = |h| ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ |h| ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (abs_pos.2 h2) h1.le (by norm_num)
  · exact eventually_le_of_differentiableAt (by norm_num) (differentiableAt_f hx)

/-- The two test points at level `k`. -/
lemma test_points (k : ℕ) (hk : 1 ≤ k) :
    ∃ t s : ℝ, t ∈ Icc (0 : ℝ) 1 ∧ s ∈ Icc (0 : ℝ) 1 ∧ |f t - f s| = t ∧
      |t - s| ≤ 1 / (4 * k) ∧ 1 / (2 * log (4 * k)) ≤ t := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set v₁ : ℝ := π / 2 + k * (2 * π) with hv₁d
  set v₂ : ℝ := π + k * (2 * π) with hv₂d
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_lt_d2
  have he := Real.exp_one_lt_d9
  have hv₁ : 0 < v₁ := by positivity
  have hv₂ : 0 < v₂ := by positivity
  have hkπ : π ≤ k * π := le_mul_of_one_le_left Real.pi_pos.le hk'
  have hkπ' : k * π ≤ k * 3.15 := mul_le_mul_of_nonneg_left hpi'.le (by positivity)
  have e₁ : v₁ = π / 2 + 2 * (k * π) := by rw [hv₁d]; ring
  have e₂ : v₂ = π + 2 * (k * π) := by rw [hv₂d]; ring
  have hl₁ : 1 ≤ log v₁ := (Real.le_log_iff_exp_le hv₁).2 (by linarith)
  have hl₂ : 1 ≤ log v₂ := (Real.le_log_iff_exp_le hv₂).2 (by linarith)
  have hl₁₂ : log v₁ ≤ log v₂ := Real.log_le_log hv₁ (by linarith)
  refine ⟨(log v₁)⁻¹, (log v₂)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ hl₁⟩,
    ⟨by positivity, inv_le_one_of_one_le₀ hl₂⟩, ?_, ?_, ?_⟩
  · have ft : f (log v₁)⁻¹ = (log v₁)⁻¹ := by
      rw [f, inv_inv, Real.exp_log hv₁, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one]
    have fs : f (log v₂)⁻¹ = 0 := by
      rw [f, inv_inv, Real.exp_log hv₂, Real.sin_add_nat_mul_two_pi, Real.sin_pi, mul_zero]
    rw [ft, fs, sub_zero, abs_of_pos (by positivity)]
  · have hd : (log v₁)⁻¹ - (log v₂)⁻¹ = (log v₂ - log v₁) / (log v₁ * log v₂) := by
      field_simp
    have hnn : 0 ≤ (log v₁)⁻¹ - (log v₂)⁻¹ := by
      rw [hd]; exact div_nonneg (by linarith) (by positivity)
    rw [abs_of_nonneg hnn, hd]
    have hlog : log v₂ - log v₁ ≤ 1 / (4 * k) := by
      rw [← Real.log_div hv₂.ne' hv₁.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one hv₁.ne', div_le_div_iff₀ hv₁ (by positivity), e₁, e₂]
      nlinarith [Real.pi_pos]
    calc (log v₂ - log v₁) / (log v₁ * log v₂) ≤ log v₂ - log v₁ :=
          div_le_self (by linarith) (by nlinarith)
      _ ≤ 1 / (4 * k) := hlog
  · have h8 : v₁ ≤ 2 * (4 * k) := by linarith
    have h4 : (2 : ℝ) ≤ 4 * k := by linarith
    have hlog : log v₁ ≤ 2 * log (4 * k) := by
      calc log v₁ ≤ log (2 * (4 * k)) := Real.log_le_log hv₁ h8
        _ = log 2 + log (4 * k) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 * log (4 * k) := by
          have := Real.log_le_log (by norm_num) h4
          linarith
    rw [one_div]
    exact inv_anti₀ (by positivity) hlog

/-- Scottish Book Problem 83 (Marcinkiewicz): the negative answer. -/
theorem scottish_book_83 :
    ¬ ∀ (f : ℝ → ℝ) (M α : ℝ), 0 < α → α < 1 → Continuous f →
      (∀ x, ∀ᶠ h in 𝓝[≠] 0, |f (x + h) - f x| ≤ M * |h| ^ α) →
      ∃ β : ℝ, 0 < β ∧ ∃ C, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |f x - f y| ≤ C * |x - y| ^ β := by
  intro H
  obtain ⟨β, hβ, C, hC⟩ := H f 1 (1 / 2) (by norm_num) (by norm_num) continuous_f pointwise
  set C' := max C 1
  -- `log x = o(x ^ β)` along `x = 4k`
  have hlo0 : log =o[atTop] fun x : ℝ ↦ x ^ β := isLittleO_log_rpow_atTop hβ
  have hlo := hlo0.bound (show (0 : ℝ) < (4 * C')⁻¹ by positivity)
  have hseq : Tendsto (fun k : ℕ ↦ (4 * k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hev := (hseq.eventually hlo).and (eventually_ge_atTop 1)
  obtain ⟨k, hk, hk1⟩ := hev.exists
  obtain ⟨t, s, ht, hs, hfts, hts, htk⟩ := test_points k hk1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set x : ℝ := 4 * k
  have hx : 2 ≤ x := by simp only [x]; linarith
  have hxβ : 0 < x ^ β := Real.rpow_pos_of_pos (by linarith) β
  have hlogx : 0 < log x := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlogx, abs_of_pos hxβ] at hk
  -- Hölder bound at the test points
  have h1 := hC t ht s hs
  rw [hfts] at h1
  have hts' : |t - s| ^ β ≤ (1 / x) ^ β :=
    Real.rpow_le_rpow (abs_nonneg _) hts hβ.le
  rw [Real.div_rpow zero_le_one (by linarith), Real.one_rpow] at hts'
  have h2 : t ≤ C' * (1 / x ^ β) :=
    h1.trans (mul_le_mul (le_max_left _ _) hts' (by positivity) (by positivity))
  -- combine: 1 / (2 log x) ≤ t ≤ C' / x^β, and log x ≤ x^β / (4 C')
  have h3 : 1 / (2 * log x) ≤ C' / x ^ β := by
    calc 1 / (2 * log x) ≤ t := htk
      _ ≤ C' * (1 / x ^ β) := h2
      _ = C' / x ^ β := by ring
  have hC'pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [div_le_div_iff₀ (by positivity) hxβ] at h3
  have h4 : 4 * C' * log x ≤ x ^ β := by
    have := mul_le_mul_of_nonneg_left hk (show 0 ≤ 4 * C' by positivity)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
  nlinarith

/- ### The easy positive part (Baire category) -/

/-- Points where the pointwise bound holds for all `0 < |h| ≤ 1/(n+1)`. -/
def boundSet (f : ℝ → ℝ) (M α : ℝ) (n : ℕ) : Set ℝ :=
  {x | ∀ h : ℝ, h ≠ 0 → |h| ≤ 1 / (n + 1) → |f (x + h) - f x| ≤ M * |h| ^ α}

lemma isClosed_boundSet {f : ℝ → ℝ} (hf : Continuous f) (M α : ℝ) (n : ℕ) :
    IsClosed (boundSet f M α n) := by
  have : boundSet f M α n = ⋂ h : ℝ, ⋂ (_ : h ≠ 0), ⋂ (_ : |h| ≤ 1 / (n + 1)),
      {x | |f (x + h) - f x| ≤ M * |h| ^ α} := by
    ext x; simp [boundSet]
  rw [this]
  refine isClosed_iInter fun h ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le (by fun_prop) continuous_const

lemma iUnion_boundSet {f : ℝ → ℝ} {M α : ℝ}
    (hM : ∀ x, ∀ᶠ h in 𝓝[≠] 0, |f (x + h) - f x| ≤ M * |h| ^ α) :
    ⋃ n, boundSet f M α n = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hM x))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine mem_iUnion.mpr ⟨n, fun h h0 hh ↦ hball ?_ h0⟩
  rw [Real.dist_eq, sub_zero]
  exact hh.trans_lt hn

/-- Scottish Book Problem 83, the easy positive part: Hölder with exponent `α` and constant `M` on
some nondegenerate subinterval of every interval (Baire category). -/
theorem scottish_book_83.variants.dense_intervals :
    type_of% ScottishBook83.scottish_book_83.variants.dense_intervals := by
  intro f M α hf hM a b hab
  obtain ⟨x, hx, hxab⟩ := (dense_iUnion_interior_of_closed (isClosed_boundSet hf M α)
    (iUnion_boundSet hM)).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hab)
  obtain ⟨n, hxn⟩ := mem_iUnion.mp hx
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_Ioo) x ⟨hxn, hxab⟩
  set r := min ε (1 / (n + 1)) / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by have := min_le_left ε (1 / (n + 1)); linarith
  have hrn : 2 * r ≤ 1 / (n + 1) := by have := min_le_right ε (1 / (n + 1)); linarith
  have hmem : ∀ y ∈ Icc (x - r) (x + r), y ∈ interior (boundSet f M α n) ∩ Ioo a b := by
    refine fun y hy ↦ hεs ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  refine ⟨x - r, x + r, (hmem _ ⟨le_rfl, by linarith⟩).2.1.le, by linarith,
    (hmem _ ⟨by linarith, le_rfl⟩).2.2.le, fun y hy z hz ↦ ?_⟩
  rcases eq_or_ne y z with rfl | hyz
  · have h := interior_subset (hmem x ⟨by linarith, by linarith⟩).1 r hr0.ne'
      (by rw [abs_of_pos hr0]; linarith)
    have : 0 < |r| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr hr0.ne') α
    simp only [sub_self, abs_zero]
    exact mul_nonneg (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) this)
      (Real.rpow_nonneg le_rfl α)
  · simpa using interior_subset (hmem z hz).1 (y - z) (sub_ne_zero.mpr hyz) (by
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hz.1, hz.2])

end Funktor.ScottishBook83
