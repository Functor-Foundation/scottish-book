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

public import Mathlib.GroupTheory.Nilpotent

/-!
# Commutators of terms of the lower central series

We prove the three subgroups lemma modulo a normal subgroup and deduce the standard inclusion
`⁅γᵢ, γⱼ⁆ ≤ γᵢ₊ⱼ₊₁` for the lower central series `γ₀ = G`, `γₙ₊₁ = ⁅γₙ, G⁆` of a group.

## Main statements

* `Subgroup.commutator_commutator_le_of_rotate`: the three subgroups lemma modulo a normal
  subgroup.
* `Subgroup.lowerCentralSeries_commutator_le`: `⁅γᵢ, γⱼ⁆ ≤ γᵢ₊ⱼ₊₁`.
-/

@[expose] public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- **The three subgroups lemma** modulo a normal subgroup `N`: if `⁅⁅H₂, H₃⁆, H₁⁆` and
`⁅⁅H₃, H₁⁆, H₂⁆` are contained in `N`, then so is `⁅⁅H₁, H₂⁆, H₃⁆`. -/
theorem commutator_commutator_le_of_rotate {N H₁ H₂ H₃ : Subgroup G} [N.Normal]
    (h1 : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ N) (h2 : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ N) : ⁅⁅H₁, H₂⁆, H₃⁆ ≤ N := by
  have key : ∀ A B C : Subgroup G, ⁅⁅A, B⁆, C⁆ ≤ N ↔
      ⁅⁅A.map (QuotientGroup.mk' N), B.map (QuotientGroup.mk' N)⁆,
        C.map (QuotientGroup.mk' N)⁆ = ⊥ := by
    intro A B C
    rw [← map_commutator, ← map_commutator, map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [key] at h1 h2 ⊢
  exact commutator_commutator_eq_bot_of_rotate h1 h2

/-- The lower central series `γ₀ = G`, `γₙ₊₁ = ⁅γₙ, G⁆` satisfies `⁅γᵢ, γⱼ⁆ ≤ γᵢ₊ⱼ₊₁`. -/
theorem lowerCentralSeries_commutator_le (i j : ℕ) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries i, (⊤ : Subgroup G).lowerCentralSeries j⁆ ≤
      (⊤ : Subgroup G).lowerCentralSeries (i + j + 1) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [lowerCentralSeries_succ _ j, commutator_comm]
    refine commutator_commutator_le_of_rotate ?_ ?_
    · rw [commutator_comm ⊤, ← lowerCentralSeries_succ]
      have := ih (i + 1)
      rwa [show i + 1 + j + 1 = i + (j + 1) + 1 by omega] at this
    · rw [show i + (j + 1) + 1 = (i + j + 1) + 1 by omega, lowerCentralSeries_succ]
      exact commutator_mono (ih i) le_rfl

end Subgroup
