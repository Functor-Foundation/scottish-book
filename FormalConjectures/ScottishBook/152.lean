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
# Scottish Book Problem 152 (Steinhaus)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 152 (commentary
  by J. Mycielski).
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  [arXiv:2603.27867](https://arxiv.org/abs/2603.27867).
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace ScottishBook152

/-- The number of integer points in the closed disc of radius `1` centred at `c`. -/
noncomputable def latticeCount (c : ℝ × ℝ) : ℕ :=
  Set.ncard {p : ℤ × ℤ | ((p.1 : ℝ) - c.1) ^ 2 + ((p.2 : ℝ) - c.2) ^ 2 ≤ 1}

/-- The proportion of `n < N` with `latticeCount (c + n • w) = k`. -/
noncomputable def freq (c w : ℝ × ℝ) (k N : ℕ) : ℝ :=
  ((Finset.range N).filter fun n : ℕ ↦ latticeCount (c + (n : ℝ) • w) = k).card / N

/--
A disc of radius `1` covers between two and five integer points. Translate it by `n w`, where
both coordinates of `w` and their ratio are irrational; according to Steinhaus the counts `2, 3, 4`
recur infinitely often (this needs more than his hypotheses: for `w = (√2, 1 - √2)` and `c = 0` the
count `2` never occurs). What is the frequency of these events as `n → ∞`? Does it exist?
(Prizes: 100 grammes of caviar for the computation, a small beer for the existence, a demitasse for
a counterexample.)

Solved (Mycielski's commentary in Mauldin's edition, via two-dimensional equidistribution, as
reported in [DSZ26]; his values tacitly assume that `1, w₁, w₂` are independent over `ℚ`, and
without independence the frequencies may depend on `c`). We state the existence of the frequencies;
`variants.equidistributed` gives their value when `1, w₁, w₂` are linearly independent over `ℚ`.
-/
@[category research solved, question, AMS 11 52]
theorem scottish_book_152 (c w : ℝ × ℝ) (h1 : Irrational w.1) (h2 : Irrational w.2)
    (h12 : Irrational (w.1 / w.2)) (k : ℕ) :
    ∃ L : ℝ, Tendsto (fun N ↦ freq c w k N) atTop (𝓝 L) := by
  sorry

/-- If `1, w₁, w₂` are linearly independent over `ℚ`, the frequency of the count `k` is the area
of the set of centres in the unit square with that count (Weyl's equidistribution theorem). -/
@[category research solved, AMS 11 52]
theorem scottish_book_152.variants.equidistributed (c w : ℝ × ℝ)
    (hw : LinearIndependent ℚ ![(1 : ℝ), w.1, w.2]) (k : ℕ) :
    Tendsto (fun N ↦ freq c w k N) atTop
      (𝓝 (volume.real {x : ℝ × ℝ | x ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 ∧
        latticeCount x = k})) := by
  sorry

end ScottishBook152
