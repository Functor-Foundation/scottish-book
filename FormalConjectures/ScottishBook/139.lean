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
# Scottish Book Problem 139 (S. Ulam)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 139 and the addendum
  "Theorems: von Neumann" (printed there as a separate entry "140.").
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, p. 240 (the addendum to 139).
-/

@[expose] public section

namespace ScottishBook139

open MeasureTheory

/--
Is every one-to-one continuous mapping of Euclidean space into itself equivalent (conjugate by a
homeomorphism of the space) to a mapping that carries sets of measure zero to sets of measure zero?

Positive by von Neumann's theorem (b) in the addendum (one conjugating homeomorphism for a whole
sequence of one-to-one mappings; see `variants.sequence`); we have not seen von Neumann's proof.
The measure-theoretic tool is a theorem of Oxtoby–Ulam type (J. C. Oxtoby, S. M. Ulam, Ann. of
Math. (2) 42 (1941) 874–920).
-/
@[category research solved, question, AMS 28 54]
theorem scottish_book_139 (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) (hinj : Function.Injective f) :
    ∃ h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      ∀ N : Set (EuclideanSpace ℝ (Fin n)), volume N = 0 → volume ((h ∘ f ∘ h.symm) '' N) = 0 := by
  sorry

/-- The one-dimensional case (the main statement for `n = 1`, on `ℝ`): every
continuous injective map of the line is conjugate, by a homeomorphism of the line, to a map that
carries Lebesgue null sets to Lebesgue null sets. In dimension one the straightening of a measure
without atoms by a homeomorphism of the line is standard. -/
@[category research solved, AMS 28 54]
theorem scottish_book_139.variants.line (f : ℝ → ℝ) (hf : Continuous f)
    (hinj : Function.Injective f) :
    ∃ h : ℝ ≃ₜ ℝ, ∀ N : Set ℝ, volume N = 0 → volume ((h ∘ f ∘ h.symm) '' N) = 0 := by
  sorry

/-- Von Neumann's theorem (b) in the addendum: for a sequence `fₖ` of one-to-one mappings of
Euclidean space there is one homeomorphism `h` such that every `h ∘ fₖ ∘ h⁻¹` carries sets of
measure zero to sets of measure zero. The addendum says only "one-to-one mappings"; we assume Borel
measurability, which covers the continuous mappings of the problem (the main statement is the case
of a constant sequence of continuous maps). -/
@[category research solved, AMS 28 54]
theorem scottish_book_139.variants.sequence (n : ℕ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : ∀ k, Measurable (f k))
    (hinj : ∀ k, Function.Injective (f k)) :
    ∃ h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n), ∀ k,
      ∀ N : Set (EuclideanSpace ℝ (Fin n)), volume N = 0 →
        volume ((h ∘ f k ∘ h.symm) '' N) = 0 := by
  sorry

/-- Von Neumann's theorem (a) in the addendum: a compact group of transformations of Euclidean
space is equivalent to a group of transformations carrying sets of measure zero to sets of measure
zero, that is, one homeomorphism `h` makes every `h ∘ g ∘ h⁻¹` carry Lebesgue null sets to Lebesgue
null sets. The addendum does not say in which topology the group is compact; we read "compact group
of transformations" as any compact topological group acting jointly continuously on the space,
with no Hausdorff, countability or faithfulness assumption. This covers a group of homeomorphisms
that is compact in the compact-open topology, acting by evaluation (on `ℝⁿ` evaluation is jointly
continuous and, by Arens 1946, the homeomorphisms form a topological group); it leaves out
topologies in which the action is not jointly continuous, such as pointwise convergence. -/
@[category research solved, AMS 22 28 54 57]
theorem scottish_book_139.variants.compact_group (n : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MulAction G (EuclideanSpace ℝ (Fin n))] [ContinuousSMul G (EuclideanSpace ℝ (Fin n))] :
    ∃ h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n), ∀ g : G,
      ∀ N : Set (EuclideanSpace ℝ (Fin n)), volume N = 0 →
        volume ((h ∘ (g • ·) ∘ h.symm) '' N) = 0 := by
  sorry

end ScottishBook139
