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

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Iterated Rolle's theorem

If the zeros of a real function `g` accumulate at `x` and the derivatives of `g` up to order `n` are
continuous near `x`, then `g⁽ⁿ⁾ x = 0`: by Rolle's theorem, between two zeros of `g⁽ᵏ⁾` there is a
zero of `g⁽ᵏ⁺¹⁾`, so the zeros of every derivative accumulate at `x` from the same side, and
continuity gives the value at `x`.

## Main results

* `frequently_iteratedDeriv_eq_zero_nhdsGT`, `frequently_iteratedDeriv_eq_zero_nhdsLT`: zeros
  accumulating from one side propagate to the derivatives.
* `iteratedDeriv_eq_zero_of_frequently_eq_zero`: the conclusion at `x`.
* `ContDiffOn.iteratedDeriv_eq_zero_of_frequently_eq_zero`: the same for a function of class `Cⁿ`
  on an open set.
-/

@[expose] public section

open Set Filter Topology

variable {g : ℝ → ℝ} {x : ℝ}

/-- Zeros accumulating at `x` from the right propagate to the `n`-th derivative, provided the
derivatives of order `< n` are continuous near `x`. -/
theorem frequently_iteratedDeriv_eq_zero_nhdsGT {n : ℕ}
    (hc : ∀ k < n, ∀ᶠ y in 𝓝 x, ContinuousAt (iteratedDeriv k g) y)
    (hz : ∃ᶠ y in 𝓝[>] x, g y = 0) : ∃ᶠ y in 𝓝[>] x, iteratedDeriv n g y = 0 := by
  induction n with
  | zero => simpa using hz
  | succ k ih =>
    have ih := ih fun j hj ↦ hc j (by omega)
    obtain ⟨δ, hδ, hδc⟩ := Metric.eventually_nhds_iff.mp (hc k (by omega))
    rw [(nhdsGT_basis x).frequently_iff] at ih ⊢
    intro b hb
    obtain ⟨y₁, hy₁, h₁⟩ := ih (min b (x + δ)) (lt_min hb (by linarith))
    have hy₁' := lt_min_iff.mp hy₁.2
    obtain ⟨y₂, hy₂, h₂⟩ := ih y₁ hy₁.1
    have hcont : ContinuousOn (iteratedDeriv k g) (Icc y₂ y₁) := fun t ht ↦
      (hδc (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hy₂.1]))
        |>.continuousWithinAt
    obtain ⟨c, hc', hd⟩ := exists_deriv_eq_zero hy₂.2 hcont (h₂.trans h₁.symm)
    exact ⟨c, ⟨by linarith [hc'.1, hy₂.1], by linarith [hc'.2]⟩,
      by rw [iteratedDeriv_succ]; exact hd⟩

/-- Zeros accumulating at `x` from the left propagate to the `n`-th derivative, provided the
derivatives of order `< n` are continuous near `x`. -/
theorem frequently_iteratedDeriv_eq_zero_nhdsLT {n : ℕ}
    (hc : ∀ k < n, ∀ᶠ y in 𝓝 x, ContinuousAt (iteratedDeriv k g) y)
    (hz : ∃ᶠ y in 𝓝[<] x, g y = 0) : ∃ᶠ y in 𝓝[<] x, iteratedDeriv n g y = 0 := by
  induction n with
  | zero => simpa using hz
  | succ k ih =>
    have ih := ih fun j hj ↦ hc j (by omega)
    obtain ⟨δ, hδ, hδc⟩ := Metric.eventually_nhds_iff.mp (hc k (by omega))
    rw [(nhdsLT_basis x).frequently_iff] at ih ⊢
    intro b hb
    obtain ⟨y₁, hy₁, h₁⟩ := ih (max b (x - δ)) (max_lt hb (by linarith))
    have hy₁' := max_lt_iff.mp hy₁.1
    obtain ⟨y₂, hy₂, h₂⟩ := ih y₁ hy₁.2
    have hcont : ContinuousOn (iteratedDeriv k g) (Icc y₁ y₂) := fun t ht ↦
      (hδc (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hy₂.2]))
        |>.continuousWithinAt
    obtain ⟨c, hc', hd⟩ := exists_deriv_eq_zero hy₂.1 hcont (h₁.trans h₂.symm)
    exact ⟨c, ⟨by linarith [hc'.1], by linarith [hc'.2, hy₂.2]⟩,
      by rw [iteratedDeriv_succ]; exact hd⟩

/-- **Iterated Rolle's theorem.** If the zeros of `g` accumulate at `x` and the derivatives of `g`
of order `≤ n` are continuous near `x`, then `g⁽ⁿ⁾ x = 0`. -/
theorem iteratedDeriv_eq_zero_of_frequently_eq_zero {n : ℕ}
    (hc : ∀ k ≤ n, ∀ᶠ y in 𝓝 x, ContinuousAt (iteratedDeriv k g) y)
    (hz : ∃ᶠ y in 𝓝[≠] x, g y = 0) : iteratedDeriv n g x = 0 := by
  have hc' : ∀ k < n, ∀ᶠ y in 𝓝 x, ContinuousAt (iteratedDeriv k g) y := fun k hk ↦ hc k hk.le
  have hz' : ∃ᶠ y in 𝓝 x, iteratedDeriv n g y = 0 := by
    rw [← nhdsLT_sup_nhdsGT, frequently_sup] at hz
    exact hz.elim (fun h ↦ (frequently_iteratedDeriv_eq_zero_nhdsLT hc' h).filter_mono
      nhdsWithin_le_nhds) fun h ↦ (frequently_iteratedDeriv_eq_zero_nhdsGT hc' h).filter_mono
      nhdsWithin_le_nhds
  by_contra hne
  exact hz' ((hc n le_rfl).self_of_nhds.eventually_ne hne)

/-- **Iterated Rolle's theorem** for a function of class `Cⁿ` on an open set `U ∋ x`: if the zeros
of `g` accumulate at `x`, then the derivatives of `g` of order `≤ n` vanish at `x`. -/
theorem ContDiffOn.iteratedDeriv_eq_zero_of_frequently_eq_zero {n : WithTop ℕ∞} {U : Set ℝ}
    (hg : ContDiffOn ℝ n g U) (hU : IsOpen U) (hx : x ∈ U) (hz : ∃ᶠ y in 𝓝[≠] x, g y = 0)
    {m : ℕ} (hm : (m : WithTop ℕ∞) ≤ n) : iteratedDeriv m g x = 0 := by
  refine _root_.iteratedDeriv_eq_zero_of_frequently_eq_zero (fun k hk ↦ ?_) hz
  have hkn : (k : WithTop ℕ∞) ≤ n := le_trans (by exact_mod_cast hk) hm
  have hcU : ContinuousOn (iteratedDeriv k g) U :=
    (hg.continuousOn_iteratedDerivWithin hkn hU.uniqueDiffOn).congr
      (iteratedDerivWithin_of_isOpen hU).symm
  filter_upwards [hU.mem_nhds hx] with y hy
  exact hcU.continuousAt (hU.mem_nhds hy)
