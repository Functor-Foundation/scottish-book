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
# Scottish Book Problem 60 (Ruziewicz)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 60.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 60.
- J. Arias de Reyna, blog of IMUS (Sevilla), 1 March 2021 ("as far as I know there is no
  publication attempting this problem").
-/

@[expose] public section

open MeasureTheory Metric

namespace ScottishBook60

/-- The unit sphere in Euclidean 3-space. -/
abbrev S2 : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1

/-- The interior of `R` relative to the sphere. -/
def relInterior (R : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ R ∧ ∃ δ > 0, S2 ∩ ball x δ ⊆ R}

/--
Can one, for every `ε > 0`, represent the surface of a sphere as a finite union of closed,
connected, congruent regions of diameter less than `ε` with no interior points in common, when
the boundaries of the regions are (a) polygons, (b) curves of finite length, (c) sets of measure
zero?

We state version (c), the most permissive: boundaries (relative to the sphere) of zero area, that
is, of zero two-dimensional Hausdorff measure. Congruence is by orthogonal maps of space. Open as
far as we know (no commentary in the 1981 edition; a 2021 blog post of Arias de Reyna).
-/
@[category research open, question, AMS 51 52]
theorem scottish_book_60 :
    ∀ ε > 0, ∃ (n : ℕ) (R : Fin n → Set (EuclideanSpace ℝ (Fin 3))),
      (⋃ i, R i) = S2 ∧ (∀ i, R i ⊆ S2 ∧ IsClosed (R i) ∧ IsConnected (R i)) ∧
      (∀ i, diam (R i) < ε) ∧
      (∀ i j, ∃ g : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), g '' R i = R j) ∧
      (∀ i j, i ≠ j → Disjoint (relInterior (R i)) (relInterior (R j))) ∧
      (∀ i, μH[2] (R i \ relInterior (R i)) = 0) := by
  sorry

end ScottishBook60
