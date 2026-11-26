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
# Scottish Book Problem 155 (Mazur, Sternbach, 1936)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 155, pp. 253–254
  (no commentary).
- [Mo24] M. Mori, *On the Scottish Book Problem 155 by Mazur and Sternbach*,
  C. R. Math. Acad. Sci. Paris 362 (2024), 813–816,
  [arXiv:2308.03339](https://arxiv.org/abs/2308.03339).
- [Ba23] G. Basso, *On a problem of Mazur and Sternbach*,
  [arXiv:2308.08400](https://arxiv.org/abs/2308.08400).
- [Is26] Y. Ishiki, *A counterexample to Scottish Book Problem 155*,
  [arXiv:2609.29665](https://arxiv.org/abs/2609.29665).
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  [arXiv:2603.27867](https://arxiv.org/abs/2603.27867).
-/

@[expose] public section

open Metric

namespace ScottishBook155

/-- A map is locally isometric if every point has a ball on which the map preserves distances. -/
def IsLocallyIsometric {X Y : Type*} [MetricSpace X] [MetricSpace Y] (U : X → Y) : Prop :=
  ∀ x₀ : X, ∃ r > 0, ∀ x ∈ ball x₀ r, ∀ x' ∈ ball x₀ r, dist (U x) (U x') = dist x x'

/--
Let $X$ and $Y$ be real Banach spaces and $U : X \to Y$ a bijection which is an
isometry on some ball around every point. Must $U$ be an isometry?

Mazur and Sternbach note that the answer is yes when $U^{-1}$ is continuous.
Ishiki [Is26] constructs a counterexample: a bijection which preserves distances on every
closed ball of radius $1/4$ but is not an isometry.
-/
@[category research solved, question, AMS 46]
theorem scottish_book_155 :
    ¬ ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (U : X → Y),
      Function.Bijective U → IsLocallyIsometric U → Isometry U := by
  sorry

/--
If $X$ and $Y$ are real Banach spaces and $X$ is separable, every surjective locally isometric map
$U : X \to Y$ is an isometry [Mo24].
-/
@[category research solved, AMS 46]
theorem scottish_book_155.variants.separable
    (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (U : X → Y) (hU : Function.Surjective U) (hloc : IsLocallyIsometric U) : Isometry U := by
  sorry

/-- The remark in the original entry: the answer is yes when the inverse is continuous. -/
@[category research solved, AMS 46]
theorem scottish_book_155.variants.continuous_inverse
    (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (U : X ≃ Y) (hcont : Continuous U.symm) (hloc : IsLocallyIsometric U) : Isometry U := by
  sorry

end ScottishBook155
