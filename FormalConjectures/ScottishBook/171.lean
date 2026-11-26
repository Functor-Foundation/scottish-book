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
# Scottish Book Problem 171 (J. Schreier, S. Ulam)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 171.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, Problem 171, p. 265, with the
  Second Edition Commentary by D. Goldstein (no commentary in the 1981 edition).
-/

@[expose] public section

namespace ScottishBook171

/--
Let `T(A)` be the set of all maps of a set `A` into itself. An operation `U(f, g) = h ∈ T(A)` is
defined for pairs of elements of `T(A)`, `U(f, g) ≢ 1`, such that (1) `U` is associative,
`U(f, U(g, h)) = U(U(f, g), h)`, and (2) `U` is invariant under permutations `p` of `A`,
`U(p⁻¹fp, p⁻¹gp) = p⁻¹U(f, g)p`. Theorem: `U(f, g) = f(g)` (composition).

As printed (the entry is stated as a theorem, without a question), the hypotheses do not imply the
conclusion. Goldstein's commentary (2015 edition, p. 265) notes that `U(f, g) = g ∘ f` also
satisfies them (a "trivial solution" that should probably be excluded) and gives solutions of other
forms: `s(f) ∘ s(g)` for finite `A`, with `s` sending permutations to the identity, and
`t(f) ∘ t(g)` for any `A`, with `t` sending onto maps to the identity. The projection
`U(f, g) = f` is an even simpler counterexample: associative, permutation-invariant, not identically
`1`, and different from composition as soon as `A` has two points. We read the line
"`U(f, g) = h` for all `h ∈ T(A)`" as saying that `U` is an operation `T(A) × T(A) → T(A)` (see
`variants.surjective` for the reading "`U` is onto"), and `U(f, g) ≢ 1` as "`U` is not identically
the identity map" (read for all `f, g`, it would exclude composition itself, since `U(1, 1) = 1`).
-/
@[category research solved, AMS 20]
theorem scottish_book_171 :
    ¬ ∀ (A : Type) (U : (A → A) → (A → A) → (A → A)),
      (∃ f g, U f g ≠ id) →
      (∀ f g h, U f (U g h) = U (U f g) h) →
      (∀ (p : Equiv.Perm A) (f g : A → A),
        U (p.symm ∘ f ∘ p) (p.symm ∘ g ∘ p) = p.symm ∘ U f g ∘ p) →
      ∀ f g, U f g = f ∘ g := by
  sorry

/-- The reading of the 2015 commentary (D. Goldstein; R. D. Mauldin (ed.), *The Scottish Book*,
2nd ed., Birkhäuser 2015, p. 265), where the line "`U(f, g) = h` for all `h ∈ T(A)`" asks that every
map be a value of `U`: the printed theorem fails under this extra hypothesis as well. Goldstein's
onto example is `V(f, g) = f ∘ g` on permutations and `s(f) ∘ s(g)` otherwise; the projection
`U(f, g) = f`, also onto, gives a shorter proof. -/
@[category research solved, AMS 20]
theorem scottish_book_171.variants.surjective :
    ¬ ∀ (A : Type) (U : (A → A) → (A → A) → (A → A)),
      (∃ f g, U f g ≠ id) →
      (∀ h, ∃ f g, U f g = h) →
      (∀ f g h, U f (U g h) = U (U f g) h) →
      (∀ (p : Equiv.Perm A) (f g : A → A),
        U (p.symm ∘ f ∘ p) (p.symm ∘ g ∘ p) = p.symm ∘ U f g ∘ p) →
      ∀ f g, U f g = f ∘ g := by
  sorry

/-- The printed theorem holds on a set `A` if and only if `A` has at most one point (then no `U`
satisfies `U ≢ 1`, and the theorem is vacuous); so it fails on every set with two points, finite or
infinite. -/
@[category research solved, AMS 20]
theorem scottish_book_171.variants.iff_subsingleton (A : Type*) :
    (∀ U : (A → A) → (A → A) → (A → A),
      (∃ f g, U f g ≠ id) →
      (∀ f g h, U f (U g h) = U (U f g) h) →
      (∀ (p : Equiv.Perm A) (f g : A → A),
        U (p.symm ∘ f ∘ p) (p.symm ∘ g ∘ p) = p.symm ∘ U f g ∘ p) →
      ∀ f g, U f g = f ∘ g) ↔ Subsingleton A := by
  sorry

/-- The theorem fails even in the weaker form "`U` is composition in one of the two orders", the
reading suggested by Goldstein's remark that `g ∘ f` is a trivial solution (2015 edition,
p. 265). -/
@[category research solved, AMS 20]
theorem scottish_book_171.variants.comp_or_flip :
    ¬ ∀ (A : Type) (U : (A → A) → (A → A) → (A → A)),
      (∃ f g, U f g ≠ id) →
      (∀ f g h, U f (U g h) = U (U f g) h) →
      (∀ (p : Equiv.Perm A) (f g : A → A),
        U (p.symm ∘ f ∘ p) (p.symm ∘ g ∘ p) = p.symm ∘ U f g ∘ p) →
      (∀ f g, U f g = f ∘ g) ∨ ∀ f g, U f g = g ∘ f := by
  sorry

end ScottishBook171
