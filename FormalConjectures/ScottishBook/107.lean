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
# Scottish Book Problem 107 (Sternbach): the plane fixed point problem

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 107.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 107,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  [arXiv:2603.27867](https://arxiv.org/abs/2603.27867).
-/

@[expose] public section

open Set

namespace ScottishBook107

/--
Let $E$ be a bounded plane continuum which does not separate the plane. Does every continuous
map of $E$ into itself have a fixed point?

The problem is open [DSZ26].
-/
@[category research open, question, AMS 54 55]
theorem scottish_book_107 :
    ∀ E : Set (ℝ × ℝ), IsCompact E → IsConnected E → IsConnected Eᶜ →
      ∀ f : ℝ × ℝ → ℝ × ℝ, ContinuousOn f E → MapsTo f E E → ∃ x ∈ E, f x = x := by
  sorry

/-- The second question of the entry: the same for homeomorphisms of $E$ onto itself. -/
@[category research open, question, AMS 54 55]
theorem scottish_book_107.variants.homeomorph :
    ∀ E : Set (ℝ × ℝ), IsCompact E → IsConnected E → IsConnected Eᶜ →
      ∀ f : E ≃ₜ E, ∃ x, f x = x := by
  sorry

end ScottishBook107
