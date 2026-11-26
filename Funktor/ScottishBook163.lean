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
import FormalConjectures.ScottishBook.«163»
import FormalConjecturesForMathlib.Order.BooleanAlgebra.CountablyAdditive

/-!
# Scottish Book Problem 163: the conditions (5) and (6) are necessary

Proof of `ScottishBook163.scottish_book_163.variants.necessary`. The mathematics is in the library
(`FormalConjecturesForMathlib.Order.BooleanAlgebra.CountablyAdditive`):
`IsCountablyAdditive.countableChainCondition` and `IsCountablyAdditive.weaklyDistributive`.
Here we only identify the definitions of the statement with the library ones.
-/

open ScottishBook163

namespace Funktor.ScottishBook163

variable {B : Type} [CompleteBooleanAlgebra B] {μ : B → ℝ}

lemma isCountablyAdditive (hμ : IsStrictlyPositiveMeasure μ) : IsCountablyAdditive μ :=
  ⟨hμ.1, fun a ha ↦ hμ.2.2 a fun _ _ hij ↦ disjoint_iff.1 (ha hij)⟩

lemma countableChainCondition_iff :
    CountableChainCondition B ↔ Order.CountableChainCondition B := by
  refine ⟨fun h S hS ↦ h S fun a ha b hb hab ↦ disjoint_iff.1 (hS ha hb hab),
    fun h S hS ↦ h S fun a ha b hb hab ↦ disjoint_iff.2 (hS a ha b hb hab)⟩

lemma weaklyDistributive_iff : WeaklyDistributive B ↔ Order.WeaklyDistributive B := Iff.rfl

/-- Scottish Book Problem 163 (von Neumann): (5) and (6) are necessary for a measure. -/
theorem scottish_book_163.variants.necessary (B : Type) [CompleteBooleanAlgebra B] (μ : B → ℝ)
    (hμ : IsStrictlyPositiveMeasure μ) :
    CountableChainCondition B ∧ WeaklyDistributive B :=
  ⟨countableChainCondition_iff.2 ((isCountablyAdditive hμ).countableChainCondition hμ.2.1),
    weaklyDistributive_iff.2 ((isCountablyAdditive hμ).weaklyDistributive hμ.2.1)⟩

end Funktor.ScottishBook163
