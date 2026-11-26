/-
Copyright 2026 The Formal Conjectures Authors.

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
module

public import FormalConjecturesUtil

/-!
# Scottish Book Problem 17 (S. Ulam)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 17.
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 17 (2nd ed.
  p. 85), which refers to the commentary to Problem 94: Problem 94 on p. 177, Ulam's addendum
  (LA-6832, "Ad 94": "This conjecture was proved by S. Bochner in April, 1936") on p. 178,
  K. L. Chung's commentary (from the 1981 edition) on pp. 178–179.
- [Bo36] S. Bochner, *A converse of Poisson's theorem in the theory of probability*,
  Ann. of Math. 37 (1936), 816–822.
-/

@[expose] public section

namespace ScottishBook17

open MeasureTheory ProbabilityTheory Filter Topology

/--
To prove a converse of Poisson's theorem: given a sequence of urns with white (`1`) and black (`0`)
balls, with unknown compositions `pₙ`, and the results `xₙ` of drawing once from each urn in turn,
prove that with probability `1`, `(x₁ + ⋯ + xₙ)/n → p` implies `(p₁ + ⋯ + pₙ)/n → p`.

Positive. We state the reading with fixed compositions: independent draws `Xᵢ ∈ {0, 1}` with
`P(Xᵢ = 1) = pᵢ`; then almost surely every limit of the averages of the `Xᵢ` is also the limit of
the averages of the `pᵢ`. In this reading the statement is the strong law of large numbers for
bounded independent variables, as Chung's commentary to Problem 94 notes (2nd ed. p. 179). The
hypothesis `0 ≤ pᵢ` is needed because `ENNReal.ofReal` sends negative numbers to `0` (without it
the statement is false: `pᵢ = -1`, `Xᵢ = 0`).

Bochner's paper [Bo36], whose title repeats Ulam's phrase, treats the Bayesian reading described
in Chung's commentary (pp. 178–179), with compositions uniform a priori. There the almost-sure
implication holds trivially (both averages tend to `1/2` almost surely); conditionally on
`X₁ + ⋯ + Xₙ = kₙ` with `kₙ / n → t`, the averages of the compositions concentrate at `(1 + t) / 3`,
which differs from `t` unless `t = 1/2`. That conditional statement is entry 94, stated and
proved.
-/
@[category research solved, AMS 60]
theorem scottish_book_17 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : ℕ → ℝ) (hp0 : ∀ i, 0 ≤ p i) (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P)
    (hval : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (hp : ∀ i, P {ω | X i ω = 1} = ENNReal.ofReal (p i)) :
    ∀ᵐ ω ∂P, ∀ q : ℝ,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop (𝓝 q) →
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, p i) / n) atTop (𝓝 q) := by
  sorry

/-- The converse also holds, so almost surely the two averages have the same limits: by the strong
law of large numbers the difference of the averages tends to `0` almost surely. -/
@[category research solved, AMS 60]
theorem scottish_book_17.variants.iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℕ → ℝ) (hp0 : ∀ i, 0 ≤ p i) (X : ℕ → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hval : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (hp : ∀ i, P {ω | X i ω = 1} = ENNReal.ofReal (p i)) :
    ∀ᵐ ω ∂P, ∀ q : ℝ,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop (𝓝 q) ↔
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, p i) / n) atTop (𝓝 q) := by
  sorry

end ScottishBook17
