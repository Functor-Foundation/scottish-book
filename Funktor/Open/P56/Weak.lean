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
import FormalConjectures.ScottishBook.«56»

/-!
# Scottish Book Problem 56: the weak property follows from the strong one
-/

namespace Funktor.Open.P56

open ScottishBook56 Filter Topology

theorem weak_of_strong {E : Type} [NormedAddCommGroup E] {F : E → ℝ}
    (h : HasBlowUpSequence F) : HasWeakBlowUpSequence F := by
  obtain ⟨x, hx, hF⟩ := h
  exact ⟨x, hx, fun y C ↦ ((hF y).eventually_gt_atTop C).frequently⟩

end Funktor.Open.P56
