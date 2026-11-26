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
# Scottish Book Problem 187 (P. Alexandroff)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 187 (April 19, 1940).
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), commentary by
  R. Engelking (part 3: an open, monotone map of `Iᵐ` onto `Iⁿ` with `m < n` was defined by Keldysh,
  after announcements by R. D. Anderson; part 2: compact spaces with different covering and inductive
  dimensions were given by Lunc and Lokuchevsky).
-/

@[expose] public section

namespace ScottishBook187

/--
(3) Prove (or refute) the impossibility of an interior continuous transformation of a cube of `p`
dimensions onto a cube of `q` dimensions for `p < q`.

Refuted: Keldysh constructed an open (and monotone) map of `Iᵐ` onto `Iⁿ` with `m < n` (Engelking's
commentary). "Interior" is read as open. Parts (1) (Alexander duality for "mutilated" topological
polyhedra, Vietoris homology) and (2) (inductive versus covering dimension of compact Hausdorff
spaces; negative, Lunc and Lokuchevsky) are not stated: Mathlib has neither Vietoris homology nor
these dimension functions.
-/
@[category research solved, question, AMS 54]
theorem scottish_book_187.parts.iii :
    ∃ p q : ℕ, p < q ∧ ∃ f : (Fin p → Set.Icc (0 : ℝ) 1) → (Fin q → Set.Icc (0 : ℝ) 1),
      Continuous f ∧ IsOpenMap f ∧ Function.Surjective f := by
  sorry

end ScottishBook187
