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
# Scottish Book Problem 71 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 71 (p. 151, no
  commentary).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 71.
- [Co86] J. Coquet, *Permutations des entiers et répartition des suites*, Publ. Math. Orsay 86-01
  (1986), 25–39.
- [BO91] M. Blümlinger, N. Obata, *Permutations preserving Cesàro mean, densities of natural
  numbers and uniform distribution of sequences*, Ann. Inst. Fourier 41 (1991), 665–678.
- [NP07] M. B. Nathanson, R. Parikh, *Density of sets of natural numbers and the Lévy group*,
  J. Number Theory 124 (2007), 151–158.
-/

@[expose] public section

namespace ScottishBook71

open Filter Topology

/-- The permutation `f` of the natural numbers maps every set that has a natural density onto a
set that has a natural density. -/
def PreservesDensity (f : Equiv.Perm ℕ) : Prop :=
  ∀ A : Set ℕ, (∃ d, A.HasDensity d) → ∃ d, (f '' A).HasDensity d

/--
Coquet's condition [Co86, Théorème 2], written for `f = h⁻¹`. Put `H(N) = {n | f n < N}` (the set
`h([0, N))` of [Co86]) and let `H̄(N)` be the smallest interval containing `H(N)`. The condition
says: there is `β > 0` such that for every `α > 0` there are infinitely many `N` for which there
exist a set `P ⊆ H̄(N) \ H(N)` with at least `β N` elements and an injection `φ : P → H(N)` with
`|p - φ p| ≤ α p` for all `p ∈ P`.
-/
def CoquetCondition (f : Equiv.Perm ℕ) : Prop :=
  ∃ β : ℝ, 0 < β ∧ ∀ α : ℝ, 0 < α → ∃ᶠ N : ℕ in atTop, ∃ (P : Finset ℕ) (φ : ℕ → ℕ),
    β * N ≤ P.card ∧ Set.InjOn φ P ∧ ∀ p ∈ P,
      N ≤ f p ∧ (∃ a, a ≤ p ∧ f a < N) ∧ (∃ b, p ≤ b ∧ f b < N) ∧ f (φ p) < N ∧
        |(p : ℝ) - φ p| ≤ α * p

/-- The set of permutations asked for in Problem 71. -/
def scottish_book_71.answer : Set (Equiv.Perm ℕ) := sorry

/--
Find all the permutations `f` of the sequence of natural numbers which have the property that if
`(n_k)` is an arbitrary sequence of integers with a density, then the sequence `f (n_k)` also has a
density.

We read "sequence with a density" as a set of natural numbers with a natural density. This is a
request for a description, so the statement uses an answer placeholder; whether a given description
is a satisfactory answer is a judgement for a human. No commentary in the 1981 and 2015 editions.
In the literature the set in question is a semigroup that is not a group [Co86, IV.1], it contains
the Lévy group as a proper subgroup and it coincides with the semigroup of permutations preserving
Cesàro means of bounded Cesàro summable sequences [BO91, Theorem 1]. An explicit sufficient
condition for a permutation not to belong to it is [Co86, Théorème 2]; see the variants below.
-/
@[category research open, question value, AMS 11]
theorem scottish_book_71 :
    {f : Equiv.Perm ℕ | PreservesDensity f} = scottish_book_71.answer := by
  sorry

/--
A permutation that maps sets with a density onto sets with a density preserves the value of the
density [NP07].
-/
@[category research solved, AMS 11]
theorem scottish_book_71.variants.same_density (f : Equiv.Perm ℕ) (hf : PreservesDensity f)
    (A : Set ℕ) (d : ℝ) (hA : A.HasDensity d) : (f '' A).HasDensity d := by
  sorry

/--
The permutations of the Lévy group (those `f` for which the number of `n < N` with `f n ≥ N` is
`o(N)`) have the property of Problem 71.
-/
@[category research solved, AMS 11]
theorem scottish_book_71.variants.levy_group (f : Equiv.Perm ℕ)
    (hf : Tendsto (fun N : ℕ ↦ ({n : ℕ | n < N ∧ N ≤ f n}.ncard : ℝ) / N) atTop (𝓝 0)) :
    PreservesDensity f := by
  sorry

/--
The permutations with the property of Problem 71 do not form a group: there is such a permutation
whose inverse does not have the property [Co86, IV.1]. In Coquet's example the inverse sends the
even numbers of each block `[2^K, 2^(K+1))` onto the first half of the block and the odd numbers
onto the second half.
-/
@[category research solved, AMS 11]
theorem scottish_book_71.variants.not_group :
    ∃ f : Equiv.Perm ℕ, PreservesDensity f ∧ ¬ PreservesDensity f⁻¹ := by
  sorry

/--
Coquet's condition is sufficient for a permutation not to have the property of Problem 71
[Co86, Théorème 2]. Coquet's proof produces a set of density `1/2` whose image does not have
density `1/2`; together with `scottish_book_71.variants.same_density` this gives the statement.
-/
@[category research solved, AMS 11]
theorem scottish_book_71.variants.coquet (f : Equiv.Perm ℕ) (hf : CoquetCondition f) :
    ¬ PreservesDensity f := by
  sorry

/--
Is Coquet's condition also necessary? Coquet remarks that it is "peut-être nécessaire et
suffisante" [Co86, p. 27] and proves only a weaker necessary condition. A positive answer would
describe the permutations of Problem 71 as those that do not satisfy `CoquetCondition`. We know of
no proof or refutation in print.
-/
@[category research open, question, AMS 11]
theorem scottish_book_71.variants.coquet_converse :
    ∀ f : Equiv.Perm ℕ, ¬ PreservesDensity f → CoquetCondition f := by
  sorry

end ScottishBook71
