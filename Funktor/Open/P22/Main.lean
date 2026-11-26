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
import FormalConjectures.ScottishBook.«22»

/-!
# Scottish Book Problem 22: the literal statement fails by symmetry

Every additive subgroup of `ℝ` is symmetric, and symmetry is preserved by countable unions and by
differences, so `{1}` is not Borel with respect to the additive subgroups.
-/

namespace Funktor.Open.P22

open ScottishBook22

/-- Every set that is Borel with respect to the additive subgroups is symmetric. -/
theorem neg_mem_of_borelWrt {Z : Set ℝ} (h : BorelWrt subgroups Z) : ∀ x ∈ Z, -x ∈ Z := by
  induction h with
  | basic s hs =>
    obtain ⟨G, rfl⟩ := hs
    intro x hx
    exact G.neg_mem hx
  | iUnion f _ ih =>
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n, ih n x hn⟩
  | diff s t _ _ ihs iht =>
    intro x hx
    exact ⟨ihs x hx.1, fun h ↦ hx.2 (by simpa using iht (-x) h)⟩

/-- Scottish Book Problem 22, as stated in `FormalConjectures/ScottishBook/22.lean`. -/
theorem main : type_of% scottish_book_22 := by
  intro h
  have h1 : (-1 : ℝ) ∈ ({1} : Set ℝ) := neg_mem_of_borelWrt (h {1}) 1 rfl
  norm_num at h1

end Funktor.Open.P22

#print axioms Funktor.Open.P22.main
