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
import Funktor.Open.P58.Shorten
import Funktor.Open.P58.ExamplesMulti

/-!
# An interval of lengths from one chain of ideals

A test of `Tm.hasChain_interval` on the configuration of `ExamplesMulti.lean`: for
`z₂ = ω·C(σ)`, the first point over `g₃ ⊔ g₂` and the blocks `g₄, g₅` followed by the four last
blocks, the hypotheses `Tm.Base`, `Tm.ChainHyp` and `Tm.Movable` hold (by `decide`), so part (a)
holds for every `N` from 4 to 6. The lengths are not new (see `ExamplesLarge.lean`); the point is
that the hypotheses of the general theorems can be satisfied.
-/

namespace Funktor.Open.P58

namespace Tm

namespace MultiEx

theorem base6 : Base z2 (sum g3 g2) where
  nz := by decide
  pz := by decide
  nW := by decide
  hWP := by decide
  hWz := by decide
  hzW := by decide
  hD1 := by decide
  hK := by decide

theorem chain6 : ChainHyp z2 (sum g3 g2) ([g4, g5] ++ tail) := by
  simp only [ChainHyp, List.cons_append, List.nil_append, tail]
  decide

theorem movable6 : ∀ Y ∈ [g4, g5], Movable z2 Y := by
  intro Y hY
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
  rcases hY with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩

/-- Part (a) for `4 ≤ N ≤ 6` from one chain of ideals. -/
theorem four_to_six (N : ℕ) (h1 : 4 ≤ N) (h2 : N ≤ 6) : HasChain N :=
  hasChain_interval base6 [g4, g5] tail (by decide) chain6 movable6 h1 h2

end MultiEx

end Tm

end Funktor.Open.P58
