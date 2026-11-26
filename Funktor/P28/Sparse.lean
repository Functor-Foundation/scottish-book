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
import Funktor.P28.Gaps
import Funktor.P28.Greedy

/-!
# Sparse nonzero terms: the rearrangement set is a closed group

If every `C₁`-convergent rearrangement of `∑ a n` has long gaps of zeros and some rearrangement is
`C₁`-convergent, then the set `R` of `C₁`-sums of rearrangements equals the set of initially
accessible numbers (`rearrSums_eq_initAcc`); if moreover `0 ∈ R`, then `R` is `ℝ` or the set of
integer multiples of one number (`rearrSums_eq_univ_or_zmultiples`). This is §4 of Bagemihl and
Erdős (their Lemmas 2–8), with Lemma 3 from `Funktor.P28.Greedy`.
-/

open Finset Filter Topology

namespace Funktor.P28

variable {a : ℕ → ℝ}

/-- A sequence with long gaps of zeros has infinitely many zero terms. -/
theorem HasGaps.infinite_zero {x : ℕ → ℝ} (hg : HasGaps x) : {k | x k = 0}.Infinite := by
  obtain ⟨η, hη, hgap⟩ := hg
  refine Set.infinite_of_forall_exists_gt fun K ↦ ?_
  obtain ⟨N, hN, M, hM, hzero⟩ := hgap (K + ⌈2 / η⌉₊)
  refine ⟨N + 1, hzero (N + 1) (Nat.lt_succ_self N) ?_, by omega⟩
  have h1 : 2 / η ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 / η⌉₊ ≤ N))
  have h2 : 2 ≤ η * N := by
    rw [div_le_iff₀ hη] at h1
    linarith
  have h3 : ((N : ℝ) + 1) < M := by nlinarith
  exact_mod_cast h3

/-- If `a ∘ π` has infinitely many zero terms, so has `a`. -/
lemma infinite_zero_of_comp {π : Equiv.Perm ℕ} (h : {k | a (π k) = 0}.Infinite) :
    {i | a i = 0}.Infinite := by
  refine (h.image π.injective.injOn).mono ?_
  rintro _ ⟨k, hk, rfl⟩
  exact hk

/-- **Lemmas 2 and 3 of Bagemihl–Erdős.** If some rearrangement is `C₁`-convergent and every
`C₁`-convergent rearrangement has long gaps of zeros, the `C₁`-sums of rearrangements are exactly
the initially accessible numbers. -/
theorem rearrSums_eq_initAcc (hne : (rearrSums a).Nonempty)
    (hg : ∀ (π : Equiv.Perm ℕ) (σ : ℝ), Tendsto (cesaroMean (a ∘ π)) atTop (𝓝 σ) →
      HasGaps (a ∘ π)) :
    rearrSums a = {β | InitAcc a β} := by
  obtain ⟨σ, π₀, hπ₀⟩ := hne
  have hz : {i | a i = 0}.Infinite :=
    infinite_zero_of_comp (π := π₀) (hg π₀ σ hπ₀).infinite_zero
  ext β
  constructor
  · rintro ⟨π, hπ⟩
    exact initAcc_of_hasGaps hπ (hg π β hπ)
  · intro hβ
    exact mem_rearrSums_of_initAcc hz hβ

/-- **§4 of Bagemihl–Erdős.** If `0` is the `C₁`-sum of a rearrangement and every `C₁`-convergent
rearrangement has long gaps of zeros, the set of `C₁`-sums of rearrangements is `ℝ` or the set of
integer multiples of one number. -/
theorem rearrSums_eq_univ_or_zmultiples (h0 : (0 : ℝ) ∈ rearrSums a)
    (hg : ∀ (π : Equiv.Perm ℕ) (σ : ℝ), Tendsto (cesaroMean (a ∘ π)) atTop (𝓝 σ) →
      HasGaps (a ∘ π)) :
    rearrSums a = Set.univ ∨ ∃ β : ℝ, rearrSums a = Set.range fun x : ℤ ↦ β * x := by
  have hR := rearrSums_eq_initAcc ⟨0, h0⟩ hg
  have h0' : InitAcc a 0 := by
    have := h0
    rw [hR] at this
    exact this
  rw [hR]
  exact eq_univ_or_eq_range_of_isClosed (accessibleSubgroup a h0') (isClosed_initAcc a)

end Funktor.P28
