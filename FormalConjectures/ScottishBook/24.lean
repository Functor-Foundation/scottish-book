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
# Scottish Book Problem 24 (Mazur)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 24.
- [LM84] I. Labuda, R. D. Mauldin, *Problem 24 of the "Scottish Book" concerning additive
  functionals*, Colloq. Math. 48 (1984), 89–91, DOI 10.4064/cm-48-1-89-91 (cited in the remark
  under the problem, 2nd ed., p. 95).
-/

@[expose] public section

open MeasureTheory unitInterval

namespace ScottishBook24

/--
In a real Banach space `E` an additive functional `F` has the property that `t ↦ F(x(t))` is
measurable for every continuous `x : [0,1] → E`. Is `F` continuous? (Prize: two small beers.)

Answered affirmatively by Labuda and Mauldin [LM84]. Lebesgue measurability is stated as
almost-everywhere measurability.
-/
@[category research solved, question, AMS 28 46]
theorem scottish_book_24 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E →+ ℝ) (hF : ∀ x : C(I, E), AEMeasurable (fun t ↦ F (x t))) : Continuous F := by
  sorry

end ScottishBook24
