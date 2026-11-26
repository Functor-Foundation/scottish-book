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
import Funktor.Open.P56.CounterFamily
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Scottish Book Problem 56: a counterexample in infinite dimension

On the Banach space `E = G × G × G`, where `G` is the space of bounded real sequences, there is a
discontinuous functional of degree `2` without a blow-up sequence (`counterexample`).

The Hamel dimension of `G` is the continuum: it is at most the cardinality of `G`, and the
geometric sequences `(rⁿ)`, `0 < r < 1`, are linearly independent by Dedekind's theorem on the
independence of characters. The family of functionals comes from `exists_family` and the
functional is the cyclic form of `CounterMain.lean`. The construction uses the axiom of choice.
-/

namespace Funktor.Open.P56

open ScottishBook56 Cardinal BoundedContinuousFunction

/-- The geometric sequence `(rⁿ)` as a bounded sequence. -/
noncomputable def geomSeq (r : Set.Ioo (0 : ℝ) 1) : ℕ →ᵇ ℝ :=
  ofNormedAddCommGroupDiscrete (fun n ↦ (r : ℝ) ^ n) 1 fun n ↦ by
    rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_pos r.2.1]
    exact r.2.2.le

/-- Evaluation of a bounded sequence, as a linear map into functions on `Multiplicative ℕ`. -/
def evalMul : (ℕ →ᵇ ℝ) →ₗ[ℝ] Multiplicative ℕ → ℝ where
  toFun x m := x m.toAdd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem linearIndependent_geomSeq : LinearIndependent ℝ geomSeq := by
  have h := (linearIndependent_monoidHom (Multiplicative ℕ) ℝ).comp
    (fun r : Set.Ioo (0 : ℝ) 1 ↦ powersHom ℝ (r : ℝ))
    (fun r s h ↦ Subtype.ext ((powersHom ℝ).injective h))
  have e : evalMul ∘ geomSeq =
      (fun f : Multiplicative ℕ →* ℝ ↦ (f : Multiplicative ℕ → ℝ)) ∘
        fun r : Set.Ioo (0 : ℝ) 1 ↦ powersHom ℝ (r : ℝ) := by
    funext r m
    simp [evalMul, geomSeq, powersHom_apply]
  refine LinearIndependent.of_comp evalMul ?_
  rw [e]
  exact h

theorem mk_bcf_le : #(ℕ →ᵇ ℝ) ≤ 𝔠 := by
  have h := mk_le_of_injective (DFunLike.coe_injective (F := ℕ →ᵇ ℝ))
  rwa [← power_def, mk_real, mk_nat, continuum_power_aleph0] at h

theorem continuum_le_basis : 𝔠 ≤ #(Module.Basis.ofVectorSpaceIndex ℝ (ℕ →ᵇ ℝ)) := by
  have h := linearIndependent_geomSeq.cardinal_le_rank
  rwa [mk_Ioo_real zero_lt_one, ← (Module.Basis.ofVectorSpace ℝ (ℕ →ᵇ ℝ)).mk_eq_rank''] at h

/-- A Banach space with a discontinuous functional of degree `2` that has no blow-up sequence. -/
theorem counterexample :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (F : E → ℝ), IsOfDegree F 2 ∧ ¬ Continuous F ∧ ¬ HasBlowUpSequence F := by
  obtain ⟨Λ, hU, hS⟩ :=
    exists_family (Module.Basis.ofVectorSpace ℝ (ℕ →ᵇ ℝ)) mk_bcf_le continuum_le_basis
  have : Infinite (Module.Basis.ofVectorSpaceIndex ℝ (ℕ →ᵇ ℝ)) :=
    Cardinal.infinite_iff.mpr (aleph0_le_continuum.trans continuum_le_basis)
  exact ⟨(ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ), inferInstance, inferInstance, inferInstance,
    cyc (Module.Basis.ofVectorSpace ℝ (ℕ →ᵇ ℝ)) Λ, isOfDegree_cyc _ Λ, cyc_not_continuous hU,
    cyc_not_blowUp hU hS⟩

theorem infinite_dimensional : type_of% scottish_book_56.variants.infinite_dimensional :=
  counterexample

/-- The strong question of Problem 56 has a negative answer for Banach spaces in general. -/
theorem counter_main : type_of% scottish_book_56 := by
  intro h
  obtain ⟨E, i1, i2, i3, F, hd, hc, hb⟩ := counterexample
  exact hb (@h E i1 i2 i3 2 F hd hc)

end Funktor.Open.P56
