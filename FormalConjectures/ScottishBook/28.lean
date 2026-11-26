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
# Scottish Book Problem 28 (Mazur)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 28, p. 98, and the
  commentary by G. G. Lorentz, pp. 98–99; P. Erdős, *My Scottish Book 'Problems'*, ibid., 27–33.
- [BE54] F. Bagemihl, P. Erdős, *Rearrangements of C₁-summable series*, Acta Math. 92 (1954),
  35–53, DOI 10.1007/BF02392700.
- [LZ58] G. G. Lorentz, K. Zeller, *Series rearrangements and analytic sets*, Acta Math. 100
  (1958), 149–169, DOI 10.1007/BF02559537.
- [Ma29] S. Mazur, Arch. Towarz. Nauk. Lwów 4 (1929), 411–424 (fact (2) of the problem, for the
  Cesàro and Abel methods; attribution from the zbMATH review of [BE54], Zbl 0056.28202; not seen).
-/

@[expose] public section

open Filter Topology Finset

namespace ScottishBook28

/-- The numbers `σ` such that some rearrangement of `∑ aₙ` is summable by the first (Cesàro)
mean to `σ`. -/
def cesaroRearrangementSums (a : ℕ → ℝ) : Set ℝ :=
  {σ | ∃ π : Equiv.Perm ℕ,
    Tendsto (fun N : ℕ ↦ (∑ M ∈ range N, ∑ n ∈ range (M + 1), a (π n)) / N) atTop (𝓝 σ)}

/--
Let `R` be the set of numbers to which some rearrangement of a real series is summable by the
first mean. If `R` contains more than one number but not all numbers, must it be an arithmetic
progression `{α x + d : x ∈ ℤ}`? (Prize: a bottle of wine.) The same question for other methods
of summation (not formalized): for regular matrix methods in general the answer is negative, since
the sets `R` of regular matrix methods are exactly the analytic subsets of `ℝ` [LZ58]; for the
Cesàro methods of order `k ≥ 2` and for Abel summation the question is open (Lorentz's commentary,
p. 99; Erdős, p. 27).

Answered affirmatively for the first mean by Bagemihl and Erdős [BE54], who later found that it
is Problem 28 of the Scottish Book (Erdős, ibid., p. 27).
-/
@[category research solved, question, AMS 40]
theorem scottish_book_28 (a : ℕ → ℝ) (h1 : (cesaroRearrangementSums a).Nontrivial)
    (h2 : cesaroRearrangementSums a ≠ Set.univ) :
    ∃ α d : ℝ, cesaroRearrangementSums a = Set.range fun x : ℤ ↦ α * x + d := by
  sorry

/-- Without the hypothesis that `R` has at least two points: `R` is empty, all of `ℝ`, or an
arithmetic progression `{α x + d : x ∈ ℤ}` with possibly `α = 0`, i.e. a single point (Bagemihl and
Erdős [BE54], who assume `R ≠ ∅`; `R = ∅` is possible, see `variants.empty_example`). -/
@[category research solved, AMS 40]
theorem scottish_book_28.variants.classification (a : ℕ → ℝ) :
    cesaroRearrangementSums a = ∅ ∨ cesaroRearrangementSums a = Set.univ ∨
      ∃ α d : ℝ, cesaroRearrangementSums a = Set.range fun x : ℤ ↦ α * x + d := by
  sorry

/-- The empty case occurs: no rearrangement of `1 + 1 + ⋯` is summable by the first mean. -/
@[category test, AMS 40]
theorem scottish_book_28.variants.empty_example :
    cesaroRearrangementSums (fun _ ↦ 1) = ∅ := by
  sorry

/-- Fact (1) stated in the problem as known: every arithmetic progression `{α x + d : x ∈ ℤ}` is the
set `R` of some series (`α = 0` gives a single point, which the problem probably does not intend;
this case is also true). -/
@[category research solved, AMS 40]
theorem scottish_book_28.variants.progression_realized (α d : ℝ) :
    ∃ a : ℕ → ℝ, cesaroRearrangementSums a = Set.range fun x : ℤ ↦ α * x + d := by
  sorry

/-- Fact (2) stated in the problem as known (attributed to Mazur [Ma29] by the zbMATH review of
[BE54]): for a bounded sequence of terms, a nonempty `R` is a single point or all of `ℝ`, and the
first case occurs only for an absolutely convergent series. Nonemptiness is needed
(`variants.empty_example`). Lorentz's commentary (p. 99) remarks that it is not known whether the
characterization of [LZ58] can be combined with this property of series of bounded terms. -/
@[category research solved, AMS 40]
theorem scottish_book_28.variants.bounded (a : ℕ → ℝ) (ha : ∃ C, ∀ n, |a n| ≤ C)
    (hne : (cesaroRearrangementSums a).Nonempty) :
    (∃ σ, cesaroRearrangementSums a = {σ} ∧ Summable fun n ↦ |a n|) ∨
      cesaroRearrangementSums a = Set.univ := by
  sorry

end ScottishBook28
