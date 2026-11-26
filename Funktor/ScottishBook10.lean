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
import FormalConjectures.ScottishBook.«10»
import FormalConjecturesForMathlib.Topology.Algebra.Module.SeqContinuousPi

/-!
# Scottish Book entry 10: sequentially continuous functionals on `ℝ^H`, `H` countable

Proof of `ScottishBook10.scottish_book_10`. The notion `PointwiseSeqContinuous` of the entry is
sequential continuity for the product topology on `H → ℝ` (`pointwiseSeqContinuous_iff`), and the
statement is Mazur's theorem (Fund. Math. 1952) for countable `H`
(library: `LinearMap.exists_finset_eq_sum_of_seqContinuous_of_countable`,
`FormalConjecturesForMathlib/Topology/Algebra/Module/SeqContinuousPi`). There, only finitely many
`f (eₜ)` are nonzero (otherwise a suitable pointwise convergent series is sent to a divergent one),
and after subtracting these point masses the set function `A ↦ f (1_A)` vanishes, because a
nonzero one would give a countably complete ultrafilter without singletons on a set injecting
into `ℝ`.
-/

open ScottishBook10

namespace Funktor.ScottishBook10

/-- The continuity notion of entry 10 is sequential continuity for the product topology. -/
theorem pointwiseSeqContinuous_iff {H : Type} (f : (H → ℝ) →ₗ[ℝ] ℝ) :
    PointwiseSeqContinuous f ↔ SeqContinuous f :=
  seqContinuous_pi_iff.symm

/-- Scottish Book entry 10 (Banach, Mazur), countable `H`. -/
theorem scottish_book_10 (H : Type) [Countable H] (f : (H → ℝ) →ₗ[ℝ] ℝ)
    (hf : PointwiseSeqContinuous f) :
    ∃ (s : Finset H) (a : H → ℝ), ∀ x, f x = ∑ t ∈ s, a t * x t :=
  LinearMap.exists_finset_eq_sum_of_seqContinuous_of_countable f
    ((pointwiseSeqContinuous_iff f).1 hf)

example : type_of% @scottish_book_10 = type_of% @_root_.ScottishBook10.scottish_book_10 := rfl

end Funktor.ScottishBook10
