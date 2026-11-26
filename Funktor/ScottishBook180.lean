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
import FormalConjectures.ScottishBook.«180»

/-!
# Scottish Book Problem 180: no random function with independent values

Proofs of `ScottishBook180.scottish_book_180` and its variants `positive_variance`, `no_moments`.
The general statement `no_uncountable_indep`: on a countably generated probability space there is
no uncountable family of pairwise independent square-integrable random variables of positive
variance. After centring, uncountably many of them have variance `≥ c > 0` (pigeonhole over
`c = 1/(k+1)`); they are pairwise orthogonal in `L²` with `‖v t - v s‖² ≥ 2c`, so the balls of
radius `√(2c)/2` around them are an uncountable family of disjoint open sets in the separable space
`L²`. Without moments, apply this to `arctan ∘ v t` (bounded, and almost everywhere constant only
if `v t` is).
-/

open ScottishBook180 MeasureTheory ProbabilityTheory

namespace Funktor.ScottishBook180

/-- Centred pairwise independent random variables with second moments bounded below by `c > 0`
cannot be indexed by an uncountable type on a countably generated space. -/
theorem no_uncountable_indep_of_le {ι Ω : Type*} [Uncountable ι] [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (μ : Measure Ω) [SFinite μ] (v : ι → Ω → ℝ)
    (hv : ∀ t, MemLp (v t) 2 μ) (hmean : ∀ t, ∫ a, v t a ∂μ = 0) {c : ℝ} (hc : 0 < c)
    (hsq : ∀ t, c ≤ ∫ a, v t a ^ 2 ∂μ) (hind : Pairwise fun t₁ t₂ ↦ IndepFun (v t₁) (v t₂) μ) :
    False := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let f : ι → Lp ℝ 2 μ := fun t ↦ (hv t).toLp (v t)
  have hinner : ∀ t s, inner ℝ (f t) (f s) = ∫ a, v t a * v s a ∂μ := by
    intro t s
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hv t).coeFn_toLp, (hv s).coeFn_toLp] with a ha hb
    simp only [f, ha, hb, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm : ∀ t, c ≤ ‖f t‖ ^ 2 := fun t ↦ by
    rw [← real_inner_self_eq_norm_sq, hinner]; simpa [sq] using hsq t
  have hdist : ∀ t s, t ≠ s → Real.sqrt (2 * c) ≤ dist (f t) (f s) := by
    intro t s hts
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (f t - f s)), norm_sub_sq_real, hinner,
      (hind hts).integral_fun_mul_eq_mul_integral (hv t).1 (hv s).1, hmean]
    exact Real.sqrt_le_sqrt (by linarith [hnorm t, hnorm s])
  have hr0 : 0 < Real.sqrt (2 * c) / 2 := by positivity
  exact not_countable (α := ι) <| Pairwise.countable_of_isOpen_disjoint
    (s := fun t ↦ Metric.ball (f t) (Real.sqrt (2 * c) / 2))
    (fun t s hts ↦ Metric.ball_disjoint_ball (by linarith [hdist t s hts]))
    (fun _ ↦ Metric.isOpen_ball) (fun t ↦ ⟨f t, Metric.mem_ball_self hr0⟩)

/-- No uncountable family of pairwise independent square-integrable random variables of positive
variance on a countably generated probability space. -/
theorem no_uncountable_indep {ι Ω : Type*} [Uncountable ι] [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ¬ ∃ v : ι → Ω → ℝ, (∀ t, MemLp (v t) 2 μ) ∧ (∀ t, 0 < Var[v t; μ]) ∧
      Pairwise fun t₁ t₂ ↦ IndepFun (v t₁) (v t₂) μ := by
  rintro ⟨v, hv, hvar, hind⟩
  -- some level `1/(k+1)` is exceeded by uncountably many variances
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ¬ {t | 1 / (k + 1 : ℝ) < Var[v t; μ]}.Countable := by
    by_contra! h
    refine not_countable (α := ι) (Set.countable_univ_iff.1 ?_)
    convert Set.countable_iUnion h
    ext t
    simpa using exists_nat_one_div_lt (hvar t)
  have : Uncountable {t | 1 / (k + 1 : ℝ) < Var[v t; μ]} := by
    rwa [← Set.countable_coe_iff, not_countable_iff] at hk
  let w : {t | 1 / (k + 1 : ℝ) < Var[v t; μ]} → Ω → ℝ := fun t a ↦ v t a - ∫ b, v t b ∂μ
  refine no_uncountable_indep_of_le μ w (fun t ↦ (hv t).sub (memLp_const _)) (fun t ↦ ?_)
    (c := 1 / (k + 1)) (by positivity) (fun t ↦ ?_) (fun t s hts ↦ ?_)
  · simp [w, integral_sub ((hv t).integrable one_le_two) (integrable_const _)]
  · rw [← variance_eq_integral (hv t).1.aemeasurable]; exact t.2.le
  · exact (hind (Subtype.coe_injective.ne hts)).comp (measurable_id.sub_const _)
      (measurable_id.sub_const _)

/-- No uncountable family of pairwise independent random variables, none almost surely constant,
on a countably generated probability space. -/
theorem no_uncountable_indep_of_not_ae_const {ι Ω : Type*} [Uncountable ι] [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ¬ ∃ v : ι → Ω → ℝ, (∀ t, AEMeasurable (v t) μ) ∧ (∀ t, ¬ ∃ c : ℝ, v t =ᵐ[μ] fun _ ↦ c) ∧
      Pairwise fun t₁ t₂ ↦ IndepFun (v t₁) (v t₂) μ := by
  rintro ⟨v, hv, hnc, hind⟩
  have hL : ∀ t, MemLp (Real.arctan ∘ v t) 2 μ := fun t ↦
    MemLp.of_bound (Real.measurable_arctan.comp_aemeasurable (hv t)).aestronglyMeasurable
      (Real.pi / 2) (ae_of_all _ fun a ↦ by
        simpa [Real.norm_eq_abs, abs_le] using
          ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
  refine no_uncountable_indep μ ⟨fun t ↦ Real.arctan ∘ v t, hL, fun t ↦ ?_,
    fun t s hts ↦ (hind hts).comp Real.measurable_arctan Real.measurable_arctan⟩
  refine (variance_nonneg _ _).lt_of_ne fun h ↦ hnc t ⟨Real.tan (μ[Real.arctan ∘ v t]), ?_⟩
  filter_upwards [ae_eq_integral_of_variance_eq_zero (hL t) h.symm] with a ha
  rw [← ha, Function.comp_apply, Real.tan_arctan]

lemma isProbabilityMeasure_unif : IsProbabilityMeasure unif := by
  unfold unif; exact ⟨by simp⟩

/-- Scottish Book Problem 180 (Kampé de Fériet): the negative answer. -/
theorem scottish_book_180 :
    ¬ ∃ v : ℝ → ℝ → ℝ, (∀ t, MemLp (v t) 2 unif) ∧ (∀ t, ∫ a, v t a ∂unif = 0) ∧
      (∃ c > 0, ∀ t, ∫ a, v t a ^ 2 ∂unif = c) ∧
      ∀ t₁ t₂, t₁ ≠ t₂ → IndepFun (v t₁) (v t₂) unif := by
  rintro ⟨v, hv, hmean, ⟨c, hc, hsq⟩, hind⟩
  have := isProbabilityMeasure_unif
  refine no_uncountable_indep (ι := ℝ) unif ⟨v, hv, fun t ↦ ?_, fun _ _ h ↦ hind _ _ h⟩
  rw [variance_eq_integral (hv t).1.aemeasurable, hmean]
  simpa [hsq t] using hc

/-- Scottish Book Problem 180, without mean `0` and constant second moment. -/
theorem scottish_book_180.variants.positive_variance :
    ¬ ∃ v : ℝ → ℝ → ℝ, (∀ t, MemLp (v t) 2 unif) ∧ (∀ t, 0 < Var[v t; unif]) ∧
      ∀ t₁ t₂, t₁ ≠ t₂ → IndepFun (v t₁) (v t₂) unif := by
  rintro ⟨v, hv, hvar, hind⟩
  have := isProbabilityMeasure_unif
  exact no_uncountable_indep (ι := ℝ) unif ⟨v, hv, hvar, fun _ _ h ↦ hind _ _ h⟩

/-- Scottish Book Problem 180, without moments. -/
theorem scottish_book_180.variants.no_moments :
    ¬ ∃ v : ℝ → ℝ → ℝ, (∀ t, AEMeasurable (v t) unif) ∧
      (∀ t, ¬ ∃ c : ℝ, v t =ᵐ[unif] fun _ ↦ c) ∧
      ∀ t₁ t₂, t₁ ≠ t₂ → IndepFun (v t₁) (v t₂) unif := by
  rintro ⟨v, hv, hnc, hind⟩
  have := isProbabilityMeasure_unif
  exact no_uncountable_indep_of_not_ae_const (ι := ℝ) unif ⟨v, hv, hnc, fun _ _ h ↦ hind _ _ h⟩

end Funktor.ScottishBook180
