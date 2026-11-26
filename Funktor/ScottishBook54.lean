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
import FormalConjectures.ScottishBook.«54»
import Mathlib
import FormalConjecturesForMathlib.Topology.FixedPoint.Tychonoff

/-!
# Scottish Book Problem 54, locally convex variant

Proof of `ScottishBook54.scottish_book_54.variants.locally_convex` (the Schauder–Tychonoff
theorem), from our proof of the Brouwer fixed point theorem (`Funktor.Brouwer`).
-/

namespace Funktor.ScottishBook54

theorem scottish_book_54_locally_convex
    (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    (K : Set E) (f : E → E) (hne : K.Nonempty) (hconv : Convex ℝ K) (hK : IsCompact K)
    (hf : ContinuousOn f K) (hmaps : Set.MapsTo f K K) :
    ∃ x ∈ K, f x = x :=
  Brouwer.tychonoff_fixed_point hne hK hconv hf hmaps

end Funktor.ScottishBook54
