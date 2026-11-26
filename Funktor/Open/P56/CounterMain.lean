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
import Funktor.Open.P56.Counter

/-!
# Scottish Book Problem 56: the cyclic form has no blow-up sequence

Under the hypotheses `(U)` and `(S)` on the family `Λ`:

* `cyc_not_blowUp`: the cyclic quadratic form `cyc b Λ` has no blow-up sequence. If one of the
  three component sequences of `xₙ` has a linearly independent subsequence, a suitable basis
  vector `y` in the next block makes `cyc (x + y)` vanish along the subsequence; otherwise all
  `xₙ` lie in a finite-dimensional subspace, where the form is continuous.
* `cyc_not_continuous`: if the basis is infinite, `cyc b Λ` is not continuous.
-/

namespace Funktor.Open.P56

open ScottishBook56 Finset Filter Topology

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type}
  (b : Module.Basis ι ℝ G) (Λ : ι → G →ₗ[ℝ] ℝ)

theorem cyc_add_block1 (x : G × G × G) (w : G) :
    cyc b Λ (x + (w, 0, 0)) = cyc b Λ x + 2 * betaF b Λ x.2.1 w + 2 * betaF b Λ w x.2.2 := by
  simp [cyc]
  ring

theorem cyc_add_block2 (x : G × G × G) (w : G) :
    cyc b Λ (x + (0, w, 0)) = cyc b Λ x + 2 * betaF b Λ w x.1 + 2 * betaF b Λ x.2.2 w := by
  simp [cyc]
  ring

theorem cyc_add_block3 (x : G × G × G) (w : G) :
    cyc b Λ (x + (0, 0, w)) = cyc b Λ x + 2 * betaF b Λ w x.2.1 + 2 * betaF b Λ x.1 w := by
  simp [cyc]
  ring

/-- The bilinear form is continuous on finitely generated subspaces. -/
theorem tendsto_betaF (W₁ W₂ : Submodule ℝ G) (h₁ : W₁.FG) (h₂ : W₂.FG) (u v : ℕ → G)
    (hu : ∀ n, u n ∈ W₁) (hv : ∀ n, v n ∈ W₂) (hu0 : Tendsto u atTop (𝓝 0))
    (hv0 : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n ↦ betaF b Λ (u n) (v n)) atTop (𝓝 0) := by
  have : Module.Finite ℝ W₁ := Module.Finite.iff_fg.mpr h₁
  have : Module.Finite ℝ W₂ := Module.Finite.iff_fg.mpr h₂
  let B' : W₁ →L[ℝ] W₂ →L[ℝ] ℝ := ((betaF b Λ).domRestrict₁₂ W₁ W₂).toContinuousBilinearMap
  have hu' : Tendsto (fun n ↦ (⟨u n, hu n⟩ : W₁)) atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    exact hu0
  have hv' : Tendsto (fun n ↦ (⟨v n, hv n⟩ : W₂)) atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    exact hv0
  have hc : Continuous fun q : W₁ × W₂ ↦ B' q.1 q.2 := B'.continuous₂
  have h := (hc.tendsto (0, 0)).comp (hu'.prodMk_nhds hv')
  simp only [map_zero] at h
  exact h

variable {b Λ}

theorem cyc_not_blowUp (hU : HypU Λ) (hS : HypS b Λ) : ¬ HasBlowUpSequence (cyc b Λ) := by
  rintro ⟨x, hx0, hx⟩
  have h1lim : Tendsto (fun n ↦ (x n).1) atTop (𝓝 0) := (continuous_fst.tendsto 0).comp hx0
  have h2lim : Tendsto (fun n ↦ (x n).2.1) atTop (𝓝 0) :=
    ((continuous_fst.comp continuous_snd).tendsto 0).comp hx0
  have h3lim : Tendsto (fun n ↦ (x n).2.2) atTop (𝓝 0) :=
    ((continuous_snd.comp continuous_snd).tendsto 0).comp hx0
  -- a subsequence on which `cyc (x + y)` vanishes contradicts the blow-up
  have key : ∀ (φ : ℕ → ℕ) (y : G × G × G), StrictMono φ →
      (∀ k, cyc b Λ (x (φ k) + y) = 0) → False := by
    intro φ y hφ hy
    have h := (hx y).comp hφ.tendsto_atTop
    have h0 : Tendsto ((fun n ↦ |cyc b Λ (x n + y)|) ∘ φ) atTop (𝓝 0) := by
      have : ((fun n ↦ |cyc b Λ (x n + y)|) ∘ φ) = fun _ ↦ (0 : ℝ) := by
        funext k
        simp [hy k]
      rw [this]
      exact tendsto_const_nhds
    exact not_tendsto_atTop_of_tendsto_nhds h0 h
  by_cases f1 : (Submodule.span ℝ (Set.range fun n ↦ (x n).1)).FG
  · by_cases f2 : (Submodule.span ℝ (Set.range fun n ↦ (x n).2.1)).FG
    · by_cases f3 : (Submodule.span ℝ (Set.range fun n ↦ (x n).2.2)).FG
      · -- everything lies in a finite-dimensional subspace
        have m1 : ∀ n, (x n).1 ∈ Submodule.span ℝ (Set.range fun n ↦ (x n).1) :=
          fun n ↦ Submodule.subset_span (Set.mem_range_self n)
        have m2 : ∀ n, (x n).2.1 ∈ Submodule.span ℝ (Set.range fun n ↦ (x n).2.1) :=
          fun n ↦ Submodule.subset_span (Set.mem_range_self n)
        have m3 : ∀ n, (x n).2.2 ∈ Submodule.span ℝ (Set.range fun n ↦ (x n).2.2) :=
          fun n ↦ Submodule.subset_span (Set.mem_range_self n)
        have t1 := tendsto_betaF b Λ _ _ f2 f1 _ _ m2 m1 h2lim h1lim
        have t2 := tendsto_betaF b Λ _ _ f3 f2 _ _ m3 m2 h3lim h2lim
        have t3 := tendsto_betaF b Λ _ _ f1 f3 _ _ m1 m3 h1lim h3lim
        have hlim : Tendsto (fun n ↦ |cyc b Λ (x n + 0)|) atTop (𝓝 0) := by
          have h := (((t1.add t2).add t3).const_mul 2).abs
          simp only [add_zero, mul_zero, abs_zero] at h
          refine h.congr fun n ↦ ?_
          rw [add_zero]
          rfl
        exact not_tendsto_atTop_of_tendsto_nhds hlim (hx 0)
      · -- the third components have an independent subsequence
        obtain ⟨φ, hφ, hli⟩ := exists_indep_subseq (fun n ↦ (x n).2.2) f3
        obtain ⟨h, hh1, hh2⟩ := exists_code b Λ hU hS (fun k ↦ (x (φ k)).2.2)
          (fun k ↦ (x (φ k)).2.1) hli (fun k ↦ -cyc b Λ (x (φ k)) / 2)
        refine key φ (b h, 0, 0) hφ fun k ↦ ?_
        rw [cyc_add_block1, hh1 k, hh2 k]
        ring
    · -- the second components have an independent subsequence
      obtain ⟨φ, hφ, hli⟩ := exists_indep_subseq (fun n ↦ (x n).2.1) f2
      obtain ⟨h, hh1, hh2⟩ := exists_code b Λ hU hS (fun k ↦ (x (φ k)).2.1)
        (fun k ↦ (x (φ k)).1) hli (fun k ↦ -cyc b Λ (x (φ k)) / 2)
      refine key φ (0, 0, b h) hφ fun k ↦ ?_
      rw [cyc_add_block3, hh1 k, hh2 k]
      ring
  · -- the first components have an independent subsequence
    obtain ⟨φ, hφ, hli⟩ := exists_indep_subseq (fun n ↦ (x n).1) f1
    obtain ⟨h, hh1, hh2⟩ := exists_code b Λ hU hS (fun k ↦ (x (φ k)).1)
      (fun k ↦ (x (φ k)).2.2) hli (fun k ↦ -cyc b Λ (x (φ k)) / 2)
    refine key φ (0, b h, 0) hφ fun k ↦ ?_
    rw [cyc_add_block2, hh1 k, hh2 k]
    ring

theorem cyc_not_continuous [Infinite ι] (hU : HypU Λ) : ¬ Continuous (cyc b Λ) := by
  intro hc
  -- a linearly independent sequence tending to zero
  obtain ⟨c, hc0, hcdef⟩ : ∃ c : ℕ → ℝ, (∀ n, c n ≠ 0) ∧
      ∀ n, c n = (((n : ℝ) + 1) * (‖b (Infinite.natEmbedding ι n)‖ + 1))⁻¹ :=
    ⟨_, fun n ↦ by positivity, fun _ ↦ rfl⟩
  have hli : LinearIndependent ℝ fun n ↦ c n • b (Infinite.natEmbedding ι n) := by
    have h1 : LinearIndependent ℝ fun n ↦ b (Infinite.natEmbedding ι n) :=
      b.linearIndependent.comp _ (Infinite.natEmbedding ι).injective
    exact h1.units_smul fun n ↦ Units.mk0 (c n) (hc0 n)
  have hnull : Tendsto (fun n ↦ c n • b (Infinite.natEmbedding ι n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [norm_smul, hcdef, Real.norm_eq_abs, abs_inv,
      abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) * (‖b (Infinite.natEmbedding ι n)‖ + 1)),
      one_div, mul_inv, mul_assoc]
    apply mul_le_of_le_one_right (by positivity)
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  obtain ⟨h, -, hh⟩ := hU _ hli (fun _ ↦ 1) ∅ Set.countable_empty
  have hpts : Tendsto (fun n ↦ ((c n • b (Infinite.natEmbedding ι n), b h, (0 : G)) : G × G × G))
      atTop (𝓝 (0, b h, 0)) :=
    hnull.prodMk_nhds tendsto_const_nhds
  have hval := (hc.tendsto (0, b h, 0)).comp hpts
  have e1 : ∀ n, cyc b Λ (c n • b (Infinite.natEmbedding ι n), b h, (0 : G)) = 2 := by
    intro n
    simp only [cyc, map_zero, LinearMap.zero_apply, add_zero]
    rw [betaF_basis, hh n, mul_one]
  have e2 : cyc b Λ ((0 : G), b h, (0 : G)) = 0 := by
    simp [cyc]
  rw [e2] at hval
  have hconst : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 0) :=
    hval.congr fun n ↦ by rw [Function.comp_apply, e1 n]
  have := tendsto_nhds_unique hconst tendsto_const_nhds
  norm_num at this

end Funktor.Open.P56
