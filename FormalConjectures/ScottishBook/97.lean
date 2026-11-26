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
# Scottish Book Problem 97 (Kuratowski, Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 97 and its
  commentary (S. Ferry).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 97.
- [Fe79] S. Ferry, Amer. J. Math. 101 (1979), 567–582.
-/

@[expose] public section

namespace ScottishBook97

/-- An `ε`-map onto: a continuous surjection whose fibres have diameter less than `ε`. -/
def IsEpsMapOnto {A B : Type} [MetricSpace A] [MetricSpace B] (f : A → B) (ε : ℝ) : Prop :=
  Continuous f ∧ Function.Surjective f ∧ ∀ x y, f x = f y → dist x y < ε

/-- `A` and `B` are quasi-homeomorphic: for every `ε > 0` there are `ε`-maps of `A` onto `B` and of
`B` onto `A`. -/
def QuasiHomeomorphic (A B : Type) [MetricSpace A] [MetricSpace B] : Prop :=
  ∀ ε > 0, (∃ f : A → B, IsEpsMapOnto f ε) ∧ ∃ g : B → A, IsEpsMapOnto g ε

/--
Are two quasi-homeomorphic manifolds necessarily homeomorphic?

We state it for closed (compact) topological `n`-manifolds with a metric. According to Ferry's 1981
commentary: affirmative in dimensions `> 4` [Fe79] and easily in dimensions `≤ 2`; dimension `3`
probably affirmative via later work (our inference); "Nothing seems to be known in dimension 4".
Hence open as stated for all `n`; see `variants.dim_ge_five`.
-/
@[category research open, question, AMS 54 57]
theorem scottish_book_97 (n : ℕ) (M N : Type) [MetricSpace M] [MetricSpace N] [CompactSpace M]
    [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (h : QuasiHomeomorphic M N) :
    Nonempty (M ≃ₜ N) := by
  sorry

/-- Dimensions at least `5`: affirmative (Ferry [Fe79], per the 1981 commentary). -/
@[category research solved, AMS 54 57]
theorem scottish_book_97.variants.dim_ge_five (n : ℕ) (hn : 5 ≤ n) (M N : Type) [MetricSpace M]
    [MetricSpace N] [CompactSpace M] [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (h : QuasiHomeomorphic M N) :
    Nonempty (M ≃ₜ N) := by
  sorry

end ScottishBook97
