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
# Scottish Book Problem 146 (S. Ulam)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 146.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 245–246, commentary by
  J. Mycielski.
- [EM79] A. Ehrenfeucht, J. Mycielski, *An infinite solitaire game with a random strategy*,
  Colloq. Math. 42 (1979), 115–118 (related material, cited in the commentary).

Ulam recalls that sets of positive measure contain points of density `1`, and asks whether one
can determine the speed with which the density ratio tends to `1` at almost all points of the
set. The question does not say what "determine" should mean. Mycielski's commentary
gives it a precise form on the Cantor space `C = {0, 1} ^ ℕ` with the fair coin product measure
`μ`, where the dyadic cylinders `V(s)` of length `n` play the role of intervals: for `ε > 0` let
`S(n, ε, A)` be the set of words `s` of length `n` with `2 ^ n μ(A ∩ V(s)) > 1 − ε` (the cylinders
in which `A` has relative measure above `1 − ε`). The commentary states two facts:

* (density theorem) for every `ε`, `#S(n, ε, A) / 2 ^ n → μ(A)`;
* (no rate) for every non-increasing sequence `1 > ε₀ ≥ ε₁ ≥ ⋯` tending to `0` there is a
  measurable `A` with `μ(A) = 1 − ε₀` and `S(n, εₙ, A) = ∅` for every `n`.

We read the second fact as: no rate of convergence holds for all sets, so the answer to the
question in this reading is negative.

Both statements below are readings of the entry following the commentary, not its literal content.

Modelling choices. Cantor space is `ℕ → Bool` with `Measure.infinitePi` of the uniform measure on
`Bool`. The commentary states the density theorem "for every `ε > 0`"; for `ε ≥ 1` it fails (a dense
open set `A` of small measure meets every cylinder in positive measure, so `#S(n, ε, A) = 2 ^ n`),
so we assume `0 < ε < 1`. The commentary speaks of `μ`-measurable sets; we use Borel sets
(`MeasurableSet`), which weakens `density` and strengthens `no_rate`.
-/

@[expose] public section

namespace ScottishBook146

open MeasureTheory Filter Topology

/-- The fair coin product measure on Cantor space `ℕ → Bool`. -/
noncomputable def cantorMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure cantorMeasure := by
  unfold cantorMeasure; infer_instance

/-- The dyadic cylinder `V(s)` of the points of Cantor space that begin with the word `s`. -/
def dyadicCylinder {n : ℕ} (s : Fin n → Bool) : Set (ℕ → Bool) :=
  {y | ∀ i : Fin n, y i = s i}

open Classical in
/-- `S(n, ε, A)`: the words `s` of length `n` with `2 ^ n μ(A ∩ V(s)) > 1 − ε`. -/
noncomputable def goodWords (n : ℕ) (ε : ℝ) (A : Set (ℕ → Bool)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun s ↦ 1 - ε < 2 ^ n * (cantorMeasure (A ∩ dyadicCylinder s)).toReal

/--
The density theorem in Mycielski's form (Mauldin 2015, p. 246): for every measurable `A` and
`0 < ε < 1`, the proportion of the words `s` of length `n` with `2 ^ n μ(A ∩ V(s)) > 1 − ε` tends to
`μ(A)`.

A reading of the entry following Mycielski's commentary. A proof (Lévy's upward theorem for the
filtration of the first `n` coordinates, then dominated convergence) is in
`Funktor/ScottishBook146Density.lean`.
-/
@[category research solved, AMS 28]
theorem scottish_book_146.variants.density (A : Set (ℕ → Bool)) (hA : MeasurableSet A)
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Tendsto (fun n : ℕ ↦ ((goodWords n ε A).card : ℝ) / 2 ^ n) atTop
      (𝓝 (cantorMeasure A).toReal) := by
  sorry

/--
No rate of convergence (Mycielski, Mauldin 2015, p. 246): for every non-increasing sequence
`1 > ε₀ ≥ ε₁ ≥ ⋯` tending to `0` there is a measurable `A` with `μ(A) = 1 − ε₀` such that no
cylinder `V(s)` of length `n` contains `A` with relative measure above `1 − εₙ`, for any `n`.

A reading of the entry following Mycielski's commentary; in this reading the answer to Ulam's
question is negative. A proof (an event of measure `pₖ` in each block of coordinates
`{Nat.pair k i}`, independence of the blocks) is in `Funktor/ScottishBook146NoRate.lean`.
-/
@[category research solved, AMS 28]
theorem scottish_book_146.variants.no_rate (ε : ℕ → ℝ) (h₀ : ε 0 < 1) (hmono : Antitone ε)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    ∃ A : Set (ℕ → Bool), MeasurableSet A ∧ cantorMeasure A = ENNReal.ofReal (1 - ε 0) ∧
      ∀ n, goodWords n (ε n) A = ∅ := by
  sorry

/-- Sanity check: for the whole space every word of length `0` is good, for any `ε > 0`. -/
@[category test, AMS 28]
theorem goodWords_univ_zero (ε : ℝ) (hε : 0 < ε) : goodWords 0 ε Set.univ = Finset.univ := by
  ext s
  simp only [goodWords, Finset.mem_filter, Finset.mem_univ, true_and, pow_zero, one_mul,
    Set.univ_inter, iff_true]
  have : dyadicCylinder s = Set.univ := by ext y; simp [dyadicCylinder]
  rw [this, measure_univ, ENNReal.toReal_one]
  linarith

/-- Sanity check: for the empty set no word is good when `ε ≤ 1`. -/
@[category test, AMS 28]
theorem goodWords_empty (n : ℕ) (ε : ℝ) (hε : ε ≤ 1) : goodWords n ε ∅ = ∅ := by
  ext s
  simp only [goodWords, Set.empty_inter, measure_empty, ENNReal.toReal_zero, mul_zero,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
  linarith

end ScottishBook146
