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
import FormalConjectures.ScottishBook.«17»
import FormalConjecturesForMathlib.Probability.StrongLaw.Bounded

/-!
# Scottish Book Problem 17: a converse of Poisson's theorem

Proofs of `ScottishBook17.scottish_book_17` and of its variant `iff`, by the route Chung's
commentary to Problem 94 indicates (2nd ed. p. 179): the draws `Xᵢ` are independent, bounded by `1`
and have means `pᵢ`, so by the strong law of large numbers for bounded independent variables
(`ProbabilityTheory.ae_tendsto_avg_sub_avg_integral`, in the library) the averages of the `Xᵢ`
minus the averages of the `pᵢ` tend to `0` almost surely; on that event both averages have the
same limits.
-/

namespace Funktor.ScottishBook17

open MeasureTheory ProbabilityTheory Filter Topology

universe u

/-- Under the hypotheses of the problem, almost surely the averages of the draws minus the averages
of the compositions tend to `0` (strong law of large numbers for bounded independent variables). -/
theorem ae_tendsto_avg_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℕ → ℝ) (hp0 : ∀ i, 0 ≤ p i) (X : ℕ → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hval : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hp : ∀ i, P {ω | X i ω = 1} = ENNReal.ofReal (p i)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n -
      (∑ i ∈ Finset.range n, p i) / n) atTop (𝓝 0) := by
  have hmean : ∀ i, P[X i] = p i := fun i ↦ by
    have hset : MeasurableSet {ω | X i ω = 1} := hmeas i (measurableSet_singleton 1)
    have hX : X i = Set.indicator {ω | X i ω = 1} 1 := by
      funext ω
      rcases hval i ω with h | h <;> simp [Set.indicator, h]
    rw [hX, integral_indicator_one hset, Measure.real, hp, ENNReal.toReal_ofReal (hp0 i)]
  simpa only [hmean] using ae_tendsto_avg_sub_avg_integral (C := 1) hmeas
    (fun i j hij ↦ hind.indepFun hij) fun i ω ↦ by rcases hval i ω with h | h <;> simp [h]

/-- Ulam's implication: almost surely, a limit of the averages of the draws is also the limit of
the averages of the compositions. -/
theorem scottish_book_17 : type_of% @ScottishBook17.scottish_book_17.{u} := by
  intro Ω _ P _ p hp0 X hmeas hind hval hp
  filter_upwards [ae_tendsto_avg_sub P p hp0 X hmeas hind hval hp] with ω hω q hq
  simpa using hq.sub hω

/-- Both implications: almost surely the two averages have the same limits. -/
theorem scottish_book_17.variants.iff :
    type_of% @ScottishBook17.scottish_book_17.variants.iff.{u} := by
  intro Ω _ P _ p hp0 X hmeas hind hval hp
  filter_upwards [ae_tendsto_avg_sub P p hp0 X hmeas hind hval hp] with ω hω q
  exact ⟨fun hq ↦ by simpa using hq.sub hω, fun hq ↦ by simpa using hq.add hω⟩

end Funktor.ScottishBook17
