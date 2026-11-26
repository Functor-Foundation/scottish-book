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
import FormalConjectures.ScottishBook.«146»
import FormalConjecturesForMathlib.Probability.CantorSpace

/-!
# Scottish Book Problem 146: the dyadic density theorem on Cantor space

Proof of `ScottishBook146.scottish_book_146.variants.density` (Mycielski's form of the density
theorem, Mauldin 2015, p. 246).

Let `ℱ n` be the σ-algebra of sets depending only on the first `n` coordinates. The function
`fₙ(x) = 2 ^ n μ(A ∩ V(x|n))` is the conditional expectation `𝔼[𝟙_A | ℱ n]` (it is constant on the
cylinders of length `n`, which have measure `2 ^ (-n)`), so by Lévy's upward theorem
(`MeasureTheory.Integrable.tendsto_ae_condExp`) `fₙ → 𝟙_A` almost everywhere; this part is the
library theorem `CantorSpace.tendsto_relDensity`. The proportion
`#S(n, ε, A) / 2 ^ n` is the measure of `{fₙ > 1 − ε}`, and since `0 < 1 − ε < 1` the indicators of
these sets converge a.e. to `𝟙_A`; dominated convergence gives the limit `μ(A)`.
-/

open MeasureTheory Filter Topology Set ScottishBook146 CantorSpace
open scoped ENNReal

namespace Funktor.ScottishBook146

/- ### Bridge to the library `CantorSpace` -/

theorem cantorMeasure_eq : cantorMeasure = coinMeasure := rfl

theorem dyadicCylinder_eq_wordCylinder {n : ℕ} (s : Fin n → Bool) :
    dyadicCylinder s = wordCylinder s := rfl

theorem dyadicCylinder_eq {n : ℕ} (s : Fin n → Bool) : dyadicCylinder s = pref n ⁻¹' {s} :=
  wordCylinder_eq_preimage s

theorem measurableSet_dyadicCylinder {n : ℕ} (s : Fin n → Bool) :
    MeasurableSet (dyadicCylinder s) :=
  measurableSet_wordCylinder s

theorem measure_dyadicCylinder {n : ℕ} (s : Fin n → Bool) :
    cantorMeasure (dyadicCylinder s) = 2⁻¹ ^ n :=
  coinMeasure_wordCylinder s

variable (A : Set (ℕ → Bool))

theorem card_goodWords (n : ℕ) (ε : ℝ) :
    ((goodWords n ε A).card : ℝ) / 2 ^ n =
      cantorMeasure.real {x | 1 - ε < relDensity A n (pref n x)} := by
  classical
  have h : {x | 1 - ε < relDensity A n (pref n x)} = ⋃ w ∈ goodWords n ε A, dyadicCylinder w := by
    ext x
    simp [goodWords, relDensity, dyadicCylinder_eq, cantorMeasure_eq, wordCylinder_eq_preimage]
  simp only [h, measureReal_def, dyadicCylinder_eq_wordCylinder, cantorMeasure_eq]
  rw [measure_biUnion_finset (pairwise_disjoint_wordCylinder _)
    (fun w _ ↦ measurableSet_wordCylinder w),
    Finset.sum_congr rfl (fun w _ ↦ coinMeasure_wordCylinder w)]
  simp [ENNReal.toReal_pow, div_eq_mul_inv]

theorem density (hA : MeasurableSet A) (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Tendsto (fun n : ℕ ↦ ((goodWords n ε A).card : ℝ) / 2 ^ n) atTop
      (𝓝 (cantorMeasure A).toReal) := by
  have hmeas : ∀ n, MeasurableSet {x | 1 - ε < relDensity A n (pref n x)} := fun n ↦
    measurableSet_lt measurable_const (measurable_relDensity A n)
  let F : ℕ → (ℕ → Bool) → ℝ := fun n ↦ {x | 1 - ε < relDensity A n (pref n x)}.indicator 1
  have hF : ∀ n, ∫ x, F n x ∂cantorMeasure =
      cantorMeasure.real {x | 1 - ε < relDensity A n (pref n x)} :=
    fun n ↦ integral_indicator_one (hmeas n)
  have hlim : ∫ x, A.indicator 1 x ∂cantorMeasure = (cantorMeasure A).toReal :=
    integral_indicator_one hA
  simp_rw [card_goodWords, ← hF]
  rw [← hlim]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (measurable_one.indicator (hmeas n)).aestronglyMeasurable) (integrable_const 1)
    (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
  · by_cases hx : x ∈ {x | 1 - ε < relDensity A n (pref n x)}
    · simp [F, Set.indicator_of_mem hx]
    · simp [F, Set.indicator_of_notMem hx]
  · filter_upwards [tendsto_relDensity A hA] with x hx
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA, Pi.one_apply] at hx ⊢
      have hev : ∀ᶠ n in atTop, 1 - ε < relDensity A n (pref n x) :=
        hx.eventually (lt_mem_nhds (by linarith))
      exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by
        simp only [F]
        rw [Set.indicator_of_mem (show x ∈ {x | 1 - ε < relDensity A n (pref n x)} from hn),
          Pi.one_apply])
    · rw [Set.indicator_of_notMem hxA] at hx ⊢
      have hev : ∀ᶠ n in atTop, relDensity A n (pref n x) < 1 - ε :=
        hx.eventually (gt_mem_nhds (by linarith))
      exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by
        simp only [F]
        rw [Set.indicator_of_notMem (show x ∉ {x | 1 - ε < relDensity A n (pref n x)} from
          fun h ↦ lt_asymm hn h)])

end Funktor.ScottishBook146

/-- **Scottish Book 146, variant `density`.** -/
theorem Funktor.scottish_book_146_density (A : Set (ℕ → Bool)) (hA : MeasurableSet A) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    type_of% (ScottishBook146.scottish_book_146.variants.density A hA ε hε₀ hε₁) :=
  Funktor.ScottishBook146.density A hA ε hε₀ hε₁
