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
import FormalConjectures.ScottishBook.«49»
import FormalConjecturesForMathlib.Analysis.Normed.Module.ContinuousMapCountableDual
import FormalConjecturesForMathlib.Analysis.Normed.Module.SzlenkContinuousMap
import FormalConjecturesForMathlib.Topology.CantorBendixsonOrdinal

/-!
# Scottish Book entry 49 (iii): no universal space for spaces with separable dual

Proof of `ScottishBook49.scottish_book_49.parts.iii` (type identical with the statement): there is
no Banach space `U` with separable dual into which every Banach space with separable dual embeds
isomorphically (Szlenk 1968 and Wojtaszczyk 1970, by Szlenk's method; Mauldin 2015, Diestel's
commentary, pp. 126–127). The commentary states stronger results that we do not formalize:
Wojtaszczyk showed that a separable space containing every separable reflexive space is not
isomorphic to a dual space, and Bourgain (1979) that a space containing every `C(K)` with `K`
countable compact contains every separable space; our test spaces are these `C(K)`. The proof is the
standard Szlenk index argument, with spaces `C(K, ℝ)` for countable compact `K` as test spaces (our
choice; the papers of Szlenk and Wojtaszczyk were not consulted):

* `U` is separable (its dual is), so for every `n` the Szlenk iterates of the ball of radius
  `n + 1` with parameter `1 / (n + 1)` vanish at a countable ordinal `β n`
  (`WeakDual.Szlenk.exists_lt_omega_one_iterate_eq_empty`); `β = sup β n < ω₁`;
* `K = ω ^ β + 1` is countable, compact and has a nonempty `β`-th Cantor–Bendixson derivative
  (`CantorBendixson.exists_countable_compactSpace_iteratedDerivedSet_nonempty`), and `C(K, ℝ)`
  has separable dual (`ContinuousMap.separableSpace_strongDual_of_countable`);
* the Dirac functionals put the derivative into the `β`-th Szlenk iterate of the dual ball of
  `C(K, ℝ)` (`WeakDual.Szlenk.iterate_closedBall_nonempty_of_iteratedDerivedSet`), while an
  isomorphic embedding into `U` would make it empty
  (`WeakDual.Szlenk.iterate_closedBall_eq_empty_of_embedding`).
-/

open WeakDual WeakDual.Szlenk CantorBendixson Metric Ordinal

namespace Funktor.ScottishBook49iii

/-- Scottish Book 49 (iii): no Banach space with separable dual is isomorphically universal for
Banach spaces with separable dual. -/
theorem scottish_book_49.parts.iii :
    ¬ ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (_ : CompleteSpace U),
      TopologicalSpace.SeparableSpace (StrongDual ℝ U) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
        TopologicalSpace.SeparableSpace (StrongDual ℝ E) →
          ScottishBook49.EmbedsIsomorphically E U := by
  rintro ⟨U, _, _, _, hU, huniv⟩
  have : TopologicalSpace.SeparableSpace U :=
    NormedSpace.separableSpace_of_separableSpace_strongDual ℝ
  have hβ : ∀ n : ℕ, ∃ β < ω₁, iterate (1 / ((n : ℝ) + 1))
      (toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ U) ((n : ℝ) + 1)) β = ∅ := fun n =>
    exists_lt_omega_one_iterate_eq_empty (by positivity) (WeakDual.isCompact_closedBall 0 _)
  choose β hβlt hβ using hβ
  obtain ⟨K, _, _, _, _, hne⟩ :=
    exists_countable_compactSpace_iteratedDerivedSet_nonempty (Ordinal.iSup_lt_omega_one hβlt)
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ C(K, ℝ)) :=
    ContinuousMap.separableSpace_strongDual_of_countable
  obtain ⟨T, c, hc, hT⟩ := huniv C(K, ℝ) this
  set M : ℝ := ‖T‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * M) (1 / c))
  have hn1 : 2 * M ≤ (n : ℝ) + 1 := by linarith [le_max_left (2 * M) (1 / c)]
  have hn2 : 1 / c ≤ (n : ℝ) + 1 := by linarith [le_max_right (2 * M) (1 / c)]
  have hempty : iterate (1 / (2 * M))
      (toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ U) (1 / c)) (⨆ m, β m) = ∅ := by
    refine Set.eq_empty_of_subset_empty ?_
    calc _ ⊆ iterate (1 / ((n : ℝ) + 1))
          (toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ U) ((n : ℝ) + 1)) (⨆ m, β m) :=
          iterate_anti (one_div_le_one_div_of_le (by positivity) hn1)
            (Set.preimage_mono (closedBall_subset_closedBall hn2)) _
      _ ⊆ iterate (1 / ((n : ℝ) + 1))
          (toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ U) ((n : ℝ) + 1)) (β n) :=
          iterate_antitone _ _ (Ordinal.le_iSup β n)
      _ = ∅ := hβ n
  have h0 := iterate_closedBall_eq_empty_of_embedding T hc hT hM (by simp [M]) zero_le_one
    (ε := 1) (by simpa using hempty)
  have h1 := iterate_closedBall_nonempty_of_iteratedDerivedSet (by norm_num : (1 : ℝ) < 2) hne
  rw [h0] at h1
  exact Set.not_nonempty_empty h1

example : type_of% scottish_book_49.parts.iii =
    type_of% ScottishBook49.scottish_book_49.parts.iii := rfl

end Funktor.ScottishBook49iii

