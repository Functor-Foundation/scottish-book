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
import FormalConjectures.ScottishBook.«28»
import Funktor.P28.Dense
import Funktor.P28.Progression
import Funktor.P28.Bounded

/-!
# Scottish Book Problem 28: proof (the theorem of Bagemihl and Erdős)

The set `R` of `C₁`-sums of rearrangements of a real series, if it has at least two points and is
not all of `ℝ`, is an arithmetic progression `{α x + d : x ∈ ℤ}` (F. Bagemihl, P. Erdős,
*Rearrangements of C₁-summable series*, Acta Math. 92 (1954) 35–53).

The proof follows the paper, with the case division reorganized (`Funktor.P28.Synthesis`): after
removing an absolutely convergent part (which translates `R`), either the small terms are not
summable (`smallTermsClaim`, §2: `R = ℝ`, through the greedy construction of the paper's Lemma 3),
or the nonzero terms are bounded away from `0`; then either some `C₁`-convergent rearrangement has
dense nonzero terms (`denseTermsClaim`, §3: `R = ℝ`, by the paper's construction of moving one
term back in every slowly growing block), or every `C₁`-convergent rearrangement has long gaps of
zeros and `R` is a closed subgroup of `ℝ` shifted by the sum (§4,
`rearrSums_eq_univ_or_zmultiples`). Only nonemptiness of `R` is used.
-/

namespace Funktor.ScottishBook28

open Funktor.P28

/-- The definitions of the proof and of the statement agree. -/
theorem rearrSums_eq_cesaroRearrangementSums :
    rearrSums = _root_.ScottishBook28.cesaroRearrangementSums := rfl

/-- `R` is empty, `ℝ`, or `{α x + d}` with possibly `α = 0`: the synthesis does not use the
hypothesis that `R` has two points. -/
theorem scottish_book_28.variants.classification :
    type_of% _root_.ScottishBook28.scottish_book_28.variants.classification := fun _ ↦
  or_iff_not_imp_left.2 fun h ↦ or_iff_not_imp_left.2 fun hu ↦
    rearrSums_eq_range_of_claims smallTermsClaim denseTermsClaim
      (Set.nonempty_iff_ne_empty.2 h) hu

example : type_of% scottish_book_28.variants.classification =
    type_of% _root_.ScottishBook28.scottish_book_28.variants.classification := rfl

theorem scottish_book_28 : type_of% _root_.ScottishBook28.scottish_book_28 := fun a h1 h2 ↦
  ((scottish_book_28.variants.classification a).resolve_left h1.nonempty.ne_empty).resolve_left h2

example : type_of% scottish_book_28 = type_of% _root_.ScottishBook28.scottish_book_28 := rfl

/-- The partial sums of `1 + 1 + ⋯` are not `o(N)`. -/
theorem scottish_book_28.variants.empty_example :
    type_of% _root_.ScottishBook28.scottish_book_28.variants.empty_example := by
  refine Set.eq_empty_of_forall_notMem fun σ ⟨π, hπ⟩ ↦ ?_
  have h := tendsto_partialSum_div (a := (fun _ ↦ (1 : ℝ)) ∘ π) hπ
  have h1 : ∀ᶠ N : ℕ in Filter.atTop,
      (1 : ℝ) ≤ (∑ n ∈ Finset.range (N + 1), ((fun _ ↦ (1 : ℝ)) ∘ π) n) / N := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [le_div_iff₀ hN']
    simp
  linarith [ge_of_tendsto h h1]

example : type_of% scottish_book_28.variants.empty_example =
    type_of% _root_.ScottishBook28.scottish_book_28.variants.empty_example := rfl

/-- Fact (1) of the problem: every arithmetic progression `{α x + d : x ∈ ℤ}` is the set `R` of
some series (`Funktor.P28.exists_rearrSums_eq_range`; an example constructed for this
formalization, not compared with Mazur's 1929 note or [BE54], blocks
`α (P + 1), -α P, -α (P + 1), α P, 0, 0, 0, 0` with rapidly growing `P`, plus the term `d`). -/
theorem scottish_book_28.variants.progression_realized :
    type_of% _root_.ScottishBook28.scottish_book_28.variants.progression_realized :=
  exists_rearrSums_eq_range

example : type_of% scottish_book_28.variants.progression_realized =
    type_of% _root_.ScottishBook28.scottish_book_28.variants.progression_realized := rfl

/-- Fact (2) of the problem (stated there as known; attributed to Mazur by the zbMATH review of
[BE54]): for bounded terms, a nonempty `R` is a single point, and then the series converges
absolutely, or all of `ℝ` (`Funktor.P28.rearrSums_bounded`). Our proof: by the case division of
the synthesis, if infinitely many terms survive the removal of the small terms, some
`C₁`-convergent rearrangement has no long gaps of zeros (for infinitely many zeros, the
arrangement of `Funktor.P28.Dwell`, constructed for this formalization), and then `R = ℝ` by §3
of [BE54]. -/
theorem scottish_book_28.variants.bounded :
    type_of% _root_.ScottishBook28.scottish_book_28.variants.bounded := fun _ ha hne ↦
  rearrSums_bounded ha hne

example : type_of% scottish_book_28.variants.bounded =
    type_of% _root_.ScottishBook28.scottish_book_28.variants.bounded := rfl

end Funktor.ScottishBook28
