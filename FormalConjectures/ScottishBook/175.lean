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
# Scottish Book Problem 175 (Borsuk)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 175.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 175,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  [arXiv:2603.27867](https://arxiv.org/abs/2603.27867).
-/

@[expose] public section

open Set unitInterval

namespace ScottishBook175

/-- A curve shaped like the letter T: a horizontal bar and a vertical stem. -/
def letterT : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ {1} ∪ {0} ×ˢ Icc 0 1

/--
Is the product of the Hilbert cube $Q = [0,1]^{\mathbb{N}}$ with a curve shaped like the letter T
homeomorphic to $Q$?

Answered positively by R. D. Anderson, see [DSZ26].
-/
@[category research solved, question, AMS 54 57]
theorem scottish_book_175 : Nonempty ((ℕ → I) × letterT ≃ₜ (ℕ → I)) := by
  sorry

/-- Part (b): is the product of countably many copies of the letter T homeomorphic to $Q$?
Answered positively by Anderson, see [DSZ26]. -/
@[category research solved, question, AMS 54 57]
theorem scottish_book_175.variants.b : Nonempty ((ℕ → letterT) ≃ₜ (ℕ → I)) := by
  sorry

end ScottishBook175
