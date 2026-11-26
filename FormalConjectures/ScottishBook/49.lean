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
# Scottish Book Problem 49 (Mazur, Banach)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 49 and its
  commentary by J. Diestel (2nd ed., pp. 126–127).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 49.
- [Ba32] S. Banach, *Théorie des opérations linéaires*, Monografie Matematyczne 1, Warszawa (1932).
- [Sz68] W. Szlenk, *The non-existence of a separable reflexive Banach space universal for all
  separable reflexive Banach spaces*, Studia Math. 30 (1968), 53–61.
- [Wo70] P. Wojtaszczyk, *On separable Banach spaces containing all separable reflexive Banach
  spaces*, Studia Math. 37 (1970), 197–202.
- [Pe69] A. Pełczyński, *Universal bases*, Studia Math. 32 (1969), 247–268.
-/

@[expose] public section

namespace ScottishBook49

/-- `E` is isomorphic to a linear subspace of `U`: a bounded linear map bounded below. -/
def EmbedsIsomorphically (E U : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] : Prop :=
  ∃ T : E →L[ℝ] U, ∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖T x‖

/-- `E` is reflexive: the canonical map into the bidual is onto. -/
def IsReflexive (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)

/--
Is there a Banach space with property `(W)` universal (isometrically or isomorphically) for all
Banach spaces with property `(W)`? (1) `(W)` = separable and weakly compact (every bounded sequence
has a weakly convergent subsequence), that is, separable reflexive.

No, not even isomorphically: Szlenk [Sz68] (the Szlenk index). Weak sequential compactness of the
ball is equivalent to reflexivity (Eberlein–Šmulian, Kakutani), which is how we state `(W)`.
-/
@[category research solved, question, AMS 46]
theorem scottish_book_49.parts.i :
    ¬ ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (_ : CompleteSpace U),
      TopologicalSpace.SeparableSpace U ∧ IsReflexive U ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
        TopologicalSpace.SeparableSpace E → IsReflexive E → EmbedsIsomorphically E U := by
  sorry

/--
(2) `(W)` = the space has a (countable Schauder) basis.

Yes, even isometrically: by the Banach–Mazur theorem [Ba32] `C[0, 1]` contains an isometric copy
of every separable Banach space, and `C[0, 1]` has a Schauder basis (the commentary credits (2) to
Banach and Mazur). In the second-edition commentary Diestel adds that Pełczyński [Pe69] built a
space with a basis containing every space with a basis isomorphically as a complemented subspace.
Mathlib's `SchauderBasis` is indexed by `ℕ`, so finite-dimensional spaces are not covered by the
hypothesis; they embed anyway.
-/
@[category research solved, question, AMS 46]
theorem scottish_book_49.parts.ii :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (_ : CompleteSpace U),
      Nonempty (SchauderBasis ℝ U) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
        Nonempty (SchauderBasis ℝ E) → Nonempty (E →ₗᵢ[ℝ] U) := by
  sorry

/--
(3) `(W)` = the dual space is separable.

No, not even isomorphically: Szlenk's method [Sz68], Wojtaszczyk [Wo70].
-/
@[category research solved, question, AMS 46]
theorem scottish_book_49.parts.iii :
    ¬ ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (_ : CompleteSpace U),
      TopologicalSpace.SeparableSpace (StrongDual ℝ U) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
        TopologicalSpace.SeparableSpace (StrongDual ℝ E) → EmbedsIsomorphically E U := by
  sorry

end ScottishBook49
