/-
Copyright 2026 Functor Foundation.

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
import FormalConjectures.ScottishBook.«171»

/-!
# Scottish Book Problem 171: the printed hypotheses are incomplete

On `A = Bool` the projection `U(f, g) = f` is associative, permutation-invariant, onto and not
identically `id`, but `U(id, const true) = id` differs from `id ∘ const true` and from
`const true ∘ id`. On any set with two points `a ≠ b` the same projection works.
-/

namespace Funktor.ScottishBook171

/-- Scottish Book Problem 171 (Schreier, Ulam): the theorem as printed fails. -/
theorem scottish_book_171 : type_of% ScottishBook171.scottish_book_171 := by
  intro H
  have h := H Bool (fun f _ ↦ f) ⟨fun _ ↦ true, id, fun e ↦ by simpa using congrFun e false⟩
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) id (fun _ ↦ true)
  simpa using congrFun h false

/-- The 2015 reading with onto `U` (Goldstein, p. 265): the projection is onto, so the theorem still
fails. -/
theorem scottish_book_171_surjective :
    type_of% ScottishBook171.scottish_book_171.variants.surjective := by
  intro H
  have h := H Bool (fun f _ ↦ f) ⟨fun _ ↦ true, id, fun e ↦ by simpa using congrFun e false⟩
    (fun h ↦ ⟨h, id, rfl⟩) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) id (fun _ ↦ true)
  simpa using congrFun h false

/-- The printed theorem holds on `A` iff `A` has at most one point. -/
theorem scottish_book_171_iff_subsingleton :
    type_of% ScottishBook171.scottish_book_171.variants.iff_subsingleton := by
  intro A
  refine ⟨fun H ↦ ?_, fun _ U ⟨f, g, hfg⟩ ↦ (hfg (Subsingleton.elim _ _)).elim⟩
  by_contra hA
  obtain ⟨a, b, hab⟩ := (not_subsingleton_iff_nontrivial.1 hA).exists_pair_ne
  have h := H (fun f _ ↦ f) ⟨fun _ ↦ a, id, fun e ↦ hab (congrFun e b)⟩
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) id (fun _ ↦ a)
  exact hab (congrFun h b).symm

/-- Neither `f ∘ g` nor `g ∘ f`: the projection again. -/
theorem scottish_book_171_comp_or_flip :
    type_of% ScottishBook171.scottish_book_171.variants.comp_or_flip := by
  intro H
  rcases H Bool (fun f _ ↦ f) ⟨fun _ ↦ true, id, fun e ↦ by simpa using congrFun e false⟩
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) with h | h
  · simpa using congrFun (h id fun _ ↦ true) false
  · simpa using congrFun (h id fun _ ↦ true) false

end Funktor.ScottishBook171
