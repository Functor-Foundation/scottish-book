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
# Scottish Book Problem 21 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 21, p. 94 (remark
  by J. Mycielski: solved negatively by Ganea).
- [Ga59] T. Ganea, *On ε-maps onto manifolds*, Fund. Math. 47 (1959), 35–44.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 21.
- [Fo59] M. K. Fort, Jr., Bull. Acad. Polon. Sci. 7 (1959) (paper on `ε`-mappings of a disc onto a
  torus; not consulted).
- [Se77] J. Segal, Topology Proc. 2 (1977) (citing Ganea, 1959).
-/

@[expose] public section

namespace ScottishBook21

/-- The torus `ℝ² / ℤ²`. -/
abbrev Torus := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- The closed unit disc. -/
abbrev Disc := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/--
Can one map the disc `x² + y² ≤ 1` onto the surface of a torus by transformations with arbitrarily
small counterimages, i.e. for every `ε > 0` by a continuous map onto the torus whose fibres have
diameter less than `ε`?

No: solved negatively by Ganea [Ga59] (Mauldin 2015, remark to this problem). The scan reads
`x² + y² < 1`; we take the closed disc.
-/
@[category research solved, question, AMS 54 55]
theorem scottish_book_21 :
    ¬ ∀ ε > (0 : ℝ), ∃ f : Disc → Torus, Continuous f ∧ Function.Surjective f ∧
      ∀ p q, f p = f q → dist p q < ε := by
  sorry

end ScottishBook21
