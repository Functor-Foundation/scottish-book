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
# Scottish Book Problem 134 (Eilenberg)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, p. 237, Problem 134 and its
  commentary (W. Lewis).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 134.
- [Jo48] F. B. Jones, Amer. J. Math. 70 (1948), 403–413.
-/

@[expose] public section

namespace ScottishBook134

/-- A continuum: a compact connected metric space (nonempty, since `ConnectedSpace`). -/
def IsContinuum (K : Type) [MetricSpace K] : Prop := CompactSpace K ∧ ConnectedSpace K

/-- A continuum is decomposable if it is the union of two proper subcontinua. -/
def IsDecomposable (K : Type) [MetricSpace K] : Prop :=
  ∃ A B : Set K, IsCompact A ∧ IsConnected A ∧ IsCompact B ∧ IsConnected B ∧
    A ≠ Set.univ ∧ B ≠ Set.univ ∧ A ∪ B = Set.univ

/--
Is the Cartesian product `K₁ × K₂` of two indecomposable continua necessarily indecomposable?

No (commentary of W. Lewis in the 2015 edition, p. 237): in a product of nondegenerate continua,
`(closure U × K₂) ∪ (K₁ × {x})` with `U` open and `closure U ≠ K₁` is a proper subcontinuum with
nonempty interior, while proper subcontinua of indecomposable continua are nowhere dense; the
commentary credits the essential argument to Jones [Jo48] (products of nondegenerate continua are
aposyndetic). A one-point space is indecomposable and so is its square, so the negation needs a
nondegenerate indecomposable continuum (e.g. the Knaster continuum).
-/
@[category research solved, question, AMS 54]
theorem scottish_book_134 :
    ¬ ∀ (K₁ K₂ : Type) [MetricSpace K₁] [MetricSpace K₂], IsContinuum K₁ → IsContinuum K₂ →
      ¬ IsDecomposable K₁ → ¬ IsDecomposable K₂ → ¬ IsDecomposable (K₁ × K₂) := by
  sorry

end ScottishBook134
