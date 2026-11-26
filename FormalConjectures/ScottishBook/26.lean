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
# Scottish Book Problem 26 (S. Mazur, W. Orlicz)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 26 and the addendum
  of M. Eidelheit (4 June 1938: negative answer).
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 96–97 (definition of
  type `(F₀)`; commentary by S. Rolewicz: negative even for locally convex spaces, via Słowikowski's
  example [Sł57] of a Montel space that is not a Schwartz space, also presented in [Ro72]).
- [Sł57] W. Słowikowski, *On (S)- and (DS)-spaces*, Bull. Acad. Pol. Sci. Cl. III 5 (1957),
  599–600.
- [Ro72] S. Rolewicz, *Metric Linear Spaces*, Monografie Matematyczne 56, PWN, Warszawa 1972.
-/

@[expose] public section

namespace ScottishBook26

open Filter Topology

/-- Type `(F₀)`: for every null sequence `xₙ` and every absolutely summable sequence of scalars
`tₙ`, the series `∑ tₙ xₙ` converges. We use unconditional summability (`HasSum`). The
condition is invariant under permutations of the sequences, so it gives convergence of every
rearrangement; in a complete space with a uniform additive group structure this is equivalent to
`HasSum`, so in the setting of the theorems below it agrees with convergence of the partial sums. -/
def IsTypeF0 (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop :=
  ∀ x : ℕ → E, Tendsto x atTop (𝓝 0) → ∀ t : ℕ → ℝ, Summable (fun n ↦ |t n|) →
    ∃ s, HasSum (fun n ↦ t n • x n) s

/--
Let `E` be a space of type `(F₀)` (an `F`-space, i.e. a complete metrizable topological vector
space, with the property above) and `Fₙ` continuous linear functionals (Banach's "linear
functionals") converging to zero uniformly on every bounded set. Do they converge to zero uniformly
on some neighbourhood of zero?

Negative (Eidelheit's addendum); by the commentary in the 2015 edition, even for locally convex
spaces. Bounded sets are von Neumann bounded sets, which is the definition in the problem
(`xₙ ∈ R`, `tₙ → 0` imply `tₙ xₙ → 0`).
-/
@[category research solved, question, AMS 46]
theorem scottish_book_26 :
    ¬ ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
      [ContinuousSMul ℝ E] [CompleteSpace E] [TopologicalSpace.MetrizableSpace E],
      IsTypeF0 E → ∀ F : ℕ → E →L[ℝ] ℝ,
        (∀ R : Set E, Bornology.IsVonNBounded ℝ R →
          TendstoUniformlyOn (fun n x ↦ F n x) (fun _ ↦ 0) atTop R) →
        ∃ U ∈ 𝓝 (0 : E), TendstoUniformlyOn (fun n x ↦ F n x) (fun _ ↦ 0) atTop U := by
  sorry

/-- The commentary's stronger claim: the answer is negative already for locally convex spaces
(Fréchet spaces). The commentary uses Słowikowski's Montel space that is not a Schwartz space;
the Montel property is not part of this statement. -/
@[category research solved, AMS 46]
theorem scottish_book_26.variants.locally_convex :
    ¬ ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
      [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [CompleteSpace E]
      [TopologicalSpace.MetrizableSpace E],
      IsTypeF0 E → ∀ F : ℕ → E →L[ℝ] ℝ,
        (∀ R : Set E, Bornology.IsVonNBounded ℝ R →
          TendstoUniformlyOn (fun n x ↦ F n x) (fun _ ↦ 0) atTop R) →
        ∃ U ∈ 𝓝 (0 : E), TendstoUniformlyOn (fun n x ↦ F n x) (fun _ ↦ 0) atTop U := by
  sorry

/-- In a normed space the answer is positive, since the unit ball is a bounded neighbourhood of
zero (a special case of `variants.locally_bounded`). -/
@[category textbook, AMS 46]
theorem scottish_book_26.variants.normed (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → E →L[ℝ] ℝ)
    (h : ∀ R : Set E, Bornology.IsVonNBounded ℝ R →
      TendstoUniformlyOn (fun n x ↦ F n x) (fun _ ↦ 0) atTop R) :
    ∃ U ∈ 𝓝 (0 : E), TendstoUniformlyOn (fun n x ↦ F n x) (fun _ ↦ 0) atTop U := by
  sorry

/-- The answer is positive in every locally bounded space (one with a bounded neighbourhood of zero,
e.g. `ℓ^p` for `0 < p < 1`), so a counterexample cannot be locally bounded; for Fréchet spaces this
means non-normable (Kolmogorov's normability criterion). -/
@[category textbook, AMS 46]
theorem scottish_book_26.variants.locally_bounded (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (hE : ∃ V ∈ 𝓝 (0 : E), Bornology.IsVonNBounded ℝ V)
    (F : ℕ → E →L[ℝ] ℝ)
    (h : ∀ R : Set E, Bornology.IsVonNBounded ℝ R →
      TendstoUniformlyOn (fun n x ↦ F n x) (fun _ ↦ 0) atTop R) :
    ∃ U ∈ 𝓝 (0 : E), TendstoUniformlyOn (fun n x ↦ F n x) (fun _ ↦ 0) atTop U := by
  sorry

/-- The example of the commentary (attributed there to Słowikowski [Sł57]) is a Montel space
(closed bounded sets are compact), so the answer is negative already for Fréchet–Montel spaces.
Mathlib's `MontelSpace` is only this Heine–Borel property; together with completeness,
metrizability and local convexity (a Fréchet space, hence barrelled) it is the classical notion.
This variant implies `variants.locally_convex` and the main statement. -/
@[category research solved, AMS 46]
theorem scottish_book_26.variants.montel :
    ¬ ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
      [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [MontelSpace ℝ E] [CompleteSpace E]
      [TopologicalSpace.MetrizableSpace E],
      IsTypeF0 E → ∀ F : ℕ → E →L[ℝ] ℝ,
        (∀ R : Set E, Bornology.IsVonNBounded ℝ R →
          TendstoUniformlyOn (fun n x ↦ F n x) (fun _ ↦ 0) atTop R) →
        ∃ U ∈ 𝓝 (0 : E), TendstoUniformlyOn (fun n x ↦ F n x) (fun _ ↦ 0) atTop U := by
  sorry

end ScottishBook26
