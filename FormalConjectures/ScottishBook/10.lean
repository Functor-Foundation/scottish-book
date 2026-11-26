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
# Scottish Book entry 10 (Banach, Mazur; theorem)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), entry 10.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), entry 10.
-/

@[expose] public section

open Filter Topology

namespace ScottishBook10

/-- `f` is sequentially continuous for pointwise convergence of real functions on `H`. -/
def PointwiseSeqContinuous {H : Type} (f : (H → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ (x : ℕ → H → ℝ) (y : H → ℝ), (∀ t, Tendsto (fun n ↦ x n t) atTop (𝓝 (y t))) →
    Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f y))

/--
Theorem (Banach, Mazur): let `E` be the set of all real functions on an abstract set `H`, with
convergence of sequences meaning pointwise convergence. Each linear functional on `E` (linear and
sequentially continuous, in Banach's sense) has the form `f(x) = Σᵢ₌₁ⁿ aᵢ x(tᵢ)`.

We state it for countable `H`. For arbitrary `H` the statement is not a theorem of ZFC: it holds
exactly when every countably complete ultrafilter on `H` is principal (variants below), which is
provable whenever `#H ≤ 𝔠` and fails when `#H` is at least a measurable cardinal.
-/
@[category research solved, AMS 46]
theorem scottish_book_10 (H : Type) [Countable H] (f : (H → ℝ) →ₗ[ℝ] ℝ)
    (hf : PointwiseSeqContinuous f) :
    ∃ (s : Finset H) (a : H → ℝ), ∀ x, f x = ∑ t ∈ s, a t * x t := by
  sorry

/-- Every countably complete ultrafilter on `H` is principal; equivalently, `H` carries no nonzero
two-valued countably additive measure on all subsets vanishing on points (Ulam). This holds exactly
for the `H` of cardinality below the least measurable cardinal (if there is one), e.g. whenever
`#H ≤ 𝔠`; the existence of a measurable cardinal is not provable in ZFC. -/
def UlamNonmeasurable (H : Type) : Prop :=
  ∀ U : Ultrafilter H, CountableInterFilter (U : Filter H) → ∃ t, ({t} : Set H) ∈ U

/--
Variant (arbitrary `H`): the conclusion of entry 10 holds for `H` if and only if every countably
complete ultrafilter on `H` is principal. If `U` is a nonprincipal countably complete ultrafilter,
the limit along `U` is a sequentially continuous linear functional vanishing on every point mass.
The commentary in the 2015 edition (p. 62) argues for arbitrary `H` through a set function on all
subsets of `H`; its step from "no infinite disjoint family of sets of nonzero measure" to "finitely
many point masses" needs this condition.
-/
@[category research solved, AMS 3 46]
theorem scottish_book_10.variants.iff_ulam_nonmeasurable (H : Type) :
    (∀ f : (H → ℝ) →ₗ[ℝ] ℝ, PointwiseSeqContinuous f →
      ∃ (s : Finset H) (a : H → ℝ), ∀ x, f x = ∑ t ∈ s, a t * x t) ↔ UlamNonmeasurable H := by
  sorry

/-- Variant (`#H ≤ 𝔠`): entry 10 for every set `H` of cardinality at most the continuum. -/
@[category research solved, AMS 46]
theorem scottish_book_10.variants.card_le_continuum (H : Type)
    (hH : Cardinal.mk H ≤ Cardinal.continuum) (f : (H → ℝ) →ₗ[ℝ] ℝ)
    (hf : PointwiseSeqContinuous f) :
    ∃ (s : Finset H) (a : H → ℝ), ∀ x, f x = ∑ t ∈ s, a t * x t := by
  sorry

end ScottishBook10
