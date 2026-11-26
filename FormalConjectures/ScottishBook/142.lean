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
# Scottish Book entry 142 (Ulam; theorem of G. Birkhoff)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015, p. 241), entry 142 and
  its commentary, signed by G. Birkhoff (in both editions).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), entry 142.
- [Bi46] G. Birkhoff, *Sobre los grupos de automorfismos*, Rev. Unión Mat. Argentina 11 (1946),
  155–157 (zbMATH). The commentary prints the pages as 247–256.
-/

@[expose] public section

universe u

namespace ScottishBook142

/-- The automorphism group of a binary relation `X ⊆ Z²`: permutations `f` of `Z` such that
`(x, y) ↦ (f x, f y)` maps `X` onto itself. -/
def autRel {Z : Type u} (X : Set (Z × Z)) : Subgroup (Equiv.Perm Z) where
  carrier := {f | ∀ p : Z × Z, (f p.1, f p.2) ∈ X ↔ p ∈ X}
  one_mem' := by simp
  mul_mem' := by
    intro f g hf hg p
    simpa using (hf (g p.1, g p.2)).trans (hg p)
  inv_mem' := by
    intro f hf p
    simpa using (hf (f⁻¹ p.1, f⁻¹ p.2)).symm

/--
Theorem (Garrett Birkhoff): for every abstract group `G` there are a set `Z` and a relation
`X ⊆ Z²` such that `G` is isomorphic to the group of all permutations `f` of `Z` under which
`(x, y) ↦ (f(x), f(y))` carries `X` onto itself.

The book says "into itself". Read literally (permutations `f` with `(f × f)(X) ⊆ X`) this is only a
monoid in general (on `ℤ`, take `X = {(n, n) | n ≥ 0}` and `f = (· + 1)`: the inverse of `f` fails),
while the entry speaks of a group, so we read it as `(f × f)(X) = X`: the automorphism group
`autRel X`.
We let `Z` live in the universe of `G`.

The commentary (Birkhoff) states more: `G` is isomorphic to `Aut(P)` for a poset `P`, hence to the
automorphism group of the distributive lattice `2^P` [Bi46].
-/
@[category research solved, AMS 6 20]
theorem scottish_book_142 (G : Type u) [Group G] :
    ∃ (Z : Type u) (X : Set (Z × Z)), Nonempty (G ≃* autRel X) := by
  sorry

/--
Variant of `scottish_book_142` in the literal reading of "into itself": there are `Z` and `X ⊆ Z²`
such that the permutations `f` of `Z` under which `(x, y) ↦ (f(x), f(y))` carries `X` into itself
(`(f × f)(X) ⊆ X`) are exactly the automorphisms of `X`, and they form a group isomorphic to `G`.
For a general relation the permutations carrying `X` into itself form only a monoid (see the
docstring of `scottish_book_142`), so this form says that the relation can be chosen so that the
literal reading and the reading `(f × f)(X) = X` agree. We still take `f` to be a permutation of
`Z`: read literally, "one-to-one transformation of `Z` into itself" would also allow non-surjective
injections, which again give only a monoid (in the construction of the proof with `G = ℤ` and the
well-order `0, 1, -1, 2, -2, …` of the labels, doubling is such an injection).

A Lean proof (for the relation built in the proof of `scottish_book_142`, a permutation carrying it
into itself keeps vertices, labels and middle points apart, induces an order embedding of the
well-ordered labels onto themselves, hence the identity, and is a left multiplication) is
`Funktor.ScottishBook142.scottish_book_142_into`.
-/
@[category research solved, AMS 6 20]
theorem scottish_book_142.variants.into (G : Type u) [Group G] :
    ∃ (Z : Type u) (X : Set (Z × Z)),
      {f : Equiv.Perm Z | ∀ p ∈ X, (f p.1, f p.2) ∈ X} = autRel X ∧ Nonempty (G ≃* autRel X) := by
  sorry

/--
Variant of `scottish_book_142` in the form of Birkhoff's commentary (Mauldin 2015, p. 241): every
group `G` is isomorphic to the automorphism group `Aut(P)` of a poset `P`, and hence also to the
automorphism group of the distributive lattice `2^P`.

In Birkhoff's notation `2^P` is the lattice of order-preserving maps from `P` to the two-element
chain, ordered pointwise, i.e. the lattice of up-sets of `P` ordered by inclusion, which is the
lattice of down-sets of the dual poset `Pᵒᵈ`. We state it with `LowerSet P`, the lattice of
down-sets of `P` ordered by inclusion (a complete distributive lattice in Mathlib). Since `Pᵒᵈ` has
the same automorphisms as `P`, replacing `P` by `Pᵒᵈ` shows that the existential statement does
not depend on this choice. `Aut(P)` is the group `P ≃o P` of order automorphisms,
and similarly for the lattice (order automorphisms of a lattice are its lattice automorphisms).

A Lean proof (the relation of the proof of `scottish_book_142` becomes a poset of height two, and
order automorphisms of `LowerSet P` permute the principal down-sets, which are its completely
join-irreducible elements) is `Funktor.ScottishBook142Poset.scottish_book_142_poset`.
-/
@[category research solved, AMS 6 20]
theorem scottish_book_142.variants.poset (G : Type u) [Group G] :
    ∃ (P : Type u) (_ : PartialOrder P),
      Nonempty (G ≃* (P ≃o P)) ∧ Nonempty (G ≃* (LowerSet P ≃o LowerSet P)) := by
  sorry

end ScottishBook142
