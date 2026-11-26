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
# Scottish Book Problem 62 (Mazur, Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 62, p. 145.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 62 and its
  addendum.
-/

@[expose] public section

namespace ScottishBook62

/--
In a group `G` there are subgroups `G₁ ⊆ G₂ ⊆ ⋯` with `G = ⋃ Gₙ`, all isomorphic to `G₁`. Is `G`
isomorphic to `G₁`?

Answered negatively. The addendum reports R. Baer's remark that the answer is trivial, with `Gₙ`
the numbers with denominator `n`, whose union is `ℚ`. Read literally, these groups are not nested;
a natural repair takes the rationals with denominator dividing `n!` (in the book's indexing from
`1`): they increase, are all infinite cyclic, and their union `ℚ` is not cyclic.
-/
@[category research solved, question, AMS 20]
theorem scottish_book_62 :
    ¬ ∀ (G : Type) [Group G] (H : ℕ → Subgroup G), Monotone H → (⨆ n, H n) = ⊤ →
      (∀ n, Nonempty (H n ≃* H 0)) → Nonempty (G ≃* H 0) := by
  sorry

/--
For finitely generated `G` the answer is positive (an easy remark, not in the book): the finitely
many generators already lie in a single `Hₙ`, so `Hₙ = G`.
-/
@[category textbook, AMS 20]
theorem scottish_book_62.variants.fg :
    ∀ (G : Type*) [Group G] [Group.FG G] (H : ℕ → Subgroup G), Monotone H → (⨆ n, H n) = ⊤ →
      (∀ n, Nonempty (H n ≃* H 0)) → Nonempty (G ≃* H 0) := by
  sorry

/--
If `H₀` is co-Hopfian (every injective endomorphism is surjective) the answer is positive (an easy
remark, not in the book): `H₀ ≤ Hₙ ≃ H₀` gives an injective endomorphism of `H₀`, so `Hₙ = H₀` for
every `n` and `G = H₀`. This covers finite groups, `ℚ` and the Prüfer groups.
-/
@[category textbook, AMS 20]
theorem scottish_book_62.variants.coHopfian :
    ∀ (G : Type*) [Group G] (H : ℕ → Subgroup G),
      (∀ f : H 0 →* H 0, Function.Injective f → Function.Surjective f) →
      Monotone H → (⨆ n, H n) = ⊤ → (∀ n, Nonempty (H n ≃* H 0)) → Nonempty (G ≃* H 0) := by
  sorry

end ScottishBook62
