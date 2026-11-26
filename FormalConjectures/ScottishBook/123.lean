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
# Scottish Book Problem 123 (Steinhaus)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 123.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 123 and its
  addendum ("Solution in 'Z Topologii', Mathesis Polska 1936").
- [St15] A. H. Stone, commentary to Problem 123, in Mauldin (ed.), op. cit., pp. 218–219.
- [Bo33] K. Borsuk, *Drei Sätze über die n-dimensionale euklidische Sphäre*, Fund. Math. 20
  (1933), 177–190.
- [ST42] A. H. Stone, J. W. Tukey, *Generalized "sandwich" theorems*, Duke Math. J. 9 (1942),
  356–359.
-/

@[expose] public section

open MeasureTheory

namespace ScottishBook123

/--
Given three sets of finite Lebesgue measure in Euclidean 3-space, is there a plane cutting each of
them into two parts of equal measure? The same for `n` sets in `n`-dimensional space.

Yes: the ham sandwich theorem. The addendum dates the solution to "Z Topologii", Mathesis Polska
1936 (the commentator [St15] had not seen it). It follows from the Borsuk–Ulam theorem [Bo33]; the
`n`-dimensional version is in [ST42]. We state the `n`-dimensional version (`n = 3` is the first
question). Measurability is not assumed (`volume` is the outer measure; pass to measurable hulls,
since half-spaces are measurable); the cutting hyperplane
`⟪v, x⟫ = c` has measure zero, so it does not matter to which side it is assigned. For `n = 0`
there is no hyperplane, hence `1 ≤ n`.
-/
@[category research solved, question, AMS 28 55]
theorem scottish_book_123 (n : ℕ) (hn : 1 ≤ n) (A : Fin n → Set (EuclideanSpace ℝ (Fin n)))
    (hfin : ∀ i, volume (A i) ≠ ⊤) :
    ∃ (v : EuclideanSpace ℝ (Fin n)) (c : ℝ), v ≠ 0 ∧
      ∀ i, volume (A i ∩ {x | inner ℝ v x < c}) = volume (A i ∩ {x | c < inner ℝ v x}) := by
  sorry

/-- The first question of the problem: three sets of finite measure in `ℝ³` (the case `n = 3`). -/
@[category research solved, AMS 28 55]
theorem scottish_book_123.variants.three (A : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (hfin : ∀ i, volume (A i) ≠ ⊤) :
    ∃ (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ), v ≠ 0 ∧
      ∀ i, volume (A i ∩ {x | inner ℝ v x < c}) = volume (A i ∩ {x | c < inner ℝ v x}) := by
  sorry

end ScottishBook123
