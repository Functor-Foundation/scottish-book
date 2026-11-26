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
# Scottish Book Problem 169 (E. Szpilrajn)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 169, p. 48.
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 169,
  p. 264, and the commentary by J. Mycielski (reading "additive" as finitely additive, the answer is yes; for
  countably additive measures it would be no).
- [My79] J. Mycielski, *Finitely additive invariant measures (I)*, Colloq. Math. 42 (1979), 309–318.
- [Ba23] S. Banach, *Sur le problème de la mesure*, Fund. Math. 4 (1923), 7–33.
- [vN29] J. von Neumann, *Zur allgemeinen Theorie des Masses*, Fund. Math. 13 (1929), 73–116.
-/

@[expose] public section

namespace ScottishBook169

open MeasureTheory

/--
Does there exist an additive function `μ(e)` (`0 ≤ μ(e) ≤ +∞`), equal for congruent sets, defined
for all plane sets, which extends the linear measure of Carathéodory?

Positive for finitely additive `μ` [My79]. The linear measure of Carathéodory is the
one-dimensional Hausdorff measure `μH[1]` on the plane, and "extends" means agreement on the sets
measurable for it in the sense of Carathéodory. Congruences are the isometries of the plane onto
itself.

A Lean proof (our own, along Banach's method [Ba23] in von Neumann's form [vN29]: the isometry
group of the plane is solvable, hence amenable; Hahn–Banach and averaging give the invariant
extension, with value `∞` on the sets not contained in any measurable set of finite measure) is
`Funktor.ScottishBook169.scottish_book_169`. The countably additive version fails: restricted to a
line it would extend Lebesgue measure to all subsets, invariantly under translations (Vitali).
-/
@[category research solved, question, AMS 28]
theorem scottish_book_169 :
    ∃ μ : Set (EuclideanSpace ℝ (Fin 2)) → ENNReal,
      μ ∅ = 0 ∧
      (∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
      (∀ (e : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) A, μ (e '' A) = μ A) ∧
      ∀ A,
        MeasurableSet[(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).toOuterMeasure.caratheodory] A →
          μ A = μH[1] A := by
  sorry

/--
The same for the `d`-dimensional Hausdorff measure, for every real `d`, on every
two-dimensional real inner product space. For `d = 2` this is Banach's theorem [Ba23] on the
plane: `μH[2]` is a constant multiple of Lebesgue measure.
-/
@[category research solved, AMS 28]
theorem scottish_book_169.variants.hausdorff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [Fact (Module.finrank ℝ V = 2)]
    (d : ℝ) :
    ∃ μ : Set V → ENNReal,
      μ ∅ = 0 ∧
      (∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
      (∀ (e : V ≃ᵢ V) A, μ (e '' A) = μ A) ∧
      ∀ A, MeasurableSet[(μH[d] : Measure V).toOuterMeasure.caratheodory] A → μ A = μH[d] A := by
  sorry

end ScottishBook169
