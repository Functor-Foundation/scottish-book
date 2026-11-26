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
# Scottish Book Problem 77 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 77 and its
  commentary.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 77.
- [Fo47] R. H. Fox, Fund. Math. 34 (1947), 278–287.
- [Fo71] G. Fournier, *On a problem of S. Ulam*, Proc. Amer. Math. Soc. 29 (1971), 622 (as listed
  in [Ly26]).
- [Jo57] B. Jónsson, Math. Scand. 5 (1957).
- [Ly26] A. Lytchak, *A question of Ulam and a theorem of de Rham*, arXiv:2610.00200 (2026),
  preprint.
- [AF00] S. Avgustinovich, D. Fon-Der-Flaass, *Cartesian products of graphs and metric spaces*,
  European J. Combin. 21 (2000), no. 7, 847–851, doi:10.1006/eujc.2000.0401 (as cited in [Ly26]
  and [FA26]).
- [FA26] C. Fanning, M. Aktas, *Square metric spaces*, arXiv:2606.08821 (2026), preprint.
-/

@[expose] public section

namespace ScottishBook77

/--
(a) If the squares `A²` and `B²` of two topological spaces are homeomorphic, are `A` and `B`
homeomorphic? (Prize for (a): one bottle of wine, S. Eilenberg.)

No: Fox [Fo47] gave two nonhomeomorphic compact 4-dimensional manifolds with homeomorphic squares
(1981 commentary).
-/
@[category research solved, question, AMS 54 57]
theorem scottish_book_77.parts.a :
    ¬ ∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B],
      Nonempty ((A × A) ≃ₜ (B × B)) → Nonempty (A ≃ₜ B) := by
  sorry

/--
(a) for compact metrizable spaces: still negative, by Fox's compact 4-manifolds. The literal
statement `parts.a` admits arbitrary topological spaces, for which spaces that are not even `T₀`
(disjoint unions of indiscrete blocks) give a combinatorial counterexample; this variant excludes
them.
-/
@[category research solved, AMS 54 57]
theorem scottish_book_77.variants.compact_metrizable :
    ¬ ∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B] [CompactSpace A] [CompactSpace B]
      [TopologicalSpace.MetrizableSpace A] [TopologicalSpace.MetrizableSpace B],
      Nonempty ((A × A) ≃ₜ (B × B)) → Nonempty (A ≃ₜ B) := by
  sorry

/--
(b) If `A²` and `B²` are isometric (with the Euclidean product metric), are `A` and `B` isometric?

No in general: Fournier [Fo71] (`A = ℚ`, `B = √2 · ℚ`, as described in [Ly26], p. 1); open when
`A` and `B` are complete or compact, as of the 1981 commentary (`variants.complete`,
`variants.compact`). The product carries the `ℓ²` metric `WithLp 2 (A × A)`.
-/
@[category research solved, question, AMS 54]
theorem scottish_book_77.parts.b :
    ¬ ∀ (A B : Type) [MetricSpace A] [MetricSpace B],
      Nonempty (WithLp 2 (A × A) ≃ᵢ WithLp 2 (B × B)) → Nonempty (A ≃ᵢ B) := by
  sorry

/-- (b) for complete metric spaces: open as of the 1981 commentary (reprinted in the 2015 edition,
p. 158), which says it is not known whether the answer is affirmative for complete spaces. -/
@[category research open, AMS 54]
theorem scottish_book_77.variants.complete :
    ∀ (A B : Type) [MetricSpace A] [MetricSpace B] [CompleteSpace A] [CompleteSpace B],
      Nonempty (WithLp 2 (A × A) ≃ᵢ WithLp 2 (B × B)) → Nonempty (A ≃ᵢ B) := by
  sorry

/-- (b) for compact spaces: open as of the 1981 commentary ("part (b) is open in the case where `A`
and `B` are assumed to be compact"). Answered affirmatively in the preprint [Ly26] (Theorem A, for
proper spaces and every `n`), which has not been refereed yet; the category stays `research open`
until it is published. -/
@[category research open, AMS 54]
theorem scottish_book_77.variants.compact :
    ∀ (A B : Type) [MetricSpace A] [MetricSpace B] [CompactSpace A] [CompactSpace B],
      Nonempty (WithLp 2 (A × A) ≃ᵢ WithLp 2 (B × B)) → Nonempty (A ≃ᵢ B) := by
  sorry

/-- (b) for finite spaces: yes. Avgustinovich and Fon-Der-Flaass [AF00] proved that the
decomposition of a finite metric space into indecomposable factors is unique for a class of
product metrics including the `ℓᵖ`-products, `1 ≤ p < ∞` ([Ly26], p. 1; [FA26], p. 7). The
multiset of factors of `A²` is twice that of `A`, so `A² ≅ B²` gives equal multisets for `A` and
`B`, hence `A ≅ B`. This is also the finite case of `variants.compact`. -/
@[category research solved, AMS 54]
theorem scottish_book_77.variants.finite :
    ∀ (A B : Type) [MetricSpace A] [MetricSpace B] [Finite A] [Finite B],
      Nonempty (WithLp 2 (A × A) ≃ᵢ WithLp 2 (B × B)) → Nonempty (A ≃ᵢ B) := by
  sorry

/--
(c) If `A²` and `B²` are isomorphic groups, are `A` and `B` isomorphic?

No: Jónsson [Jo57], with torsion-free abelian groups of rank two (1981 commentary of Kaplansky).
The scan reads "isometric groups"; the 1981 edition reads "isomorphic".
-/
@[category research solved, question, AMS 20]
theorem scottish_book_77.parts.c :
    ¬ ∀ (A B : Type) [Group A] [Group B], Nonempty ((A × A) ≃* (B × B)) → Nonempty (A ≃* B) := by
  sorry

end ScottishBook77
