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
import Funktor.Open.P58.Covers

/-!
# The spaces of the example are sets of reals (towards Scottish Book Problem 58)

The cone over countably many copies of the line embeds in the line: the `n`-th copy is placed in
the interval `(1 / (n + 2), 1 / (n + 1))` and the top point at `0` (`cone_real_emb`). Consequently
the spaces that embed in the line are closed under cones over sequences, countable disjoint sums
and sums, and all the spaces of the example embed in the line.
-/

namespace Funktor.Open.P58

open Set Filter Topology

/-- An embedding of the line into the interval `(-1, 1)`. -/
noncomputable def ub (x : ℝ) : ℝ := (Homeomorph.unitBall x : ℝ)

theorem isEmbedding_ub : IsEmbedding ub :=
  IsEmbedding.subtypeVal.comp (Homeomorph.unitBall (E := ℝ)).isEmbedding

theorem abs_ub_lt (x : ℝ) : |ub x| < 1 := by
  have h := (Homeomorph.unitBall x).2
  rwa [mem_ball_zero_iff, Real.norm_eq_abs] at h

/-- The position of a point of the cone before inversion: the `n`-th copy of the line is placed
in the interval `(n + 1, n + 2)`. -/
noncomputable def level (p : Σ _ : ℕ, ℝ) : ℝ := (p.1 : ℝ) + (3 + ub p.2) / 2

theorem lt_level (p : Σ _ : ℕ, ℝ) : (p.1 : ℝ) + 1 < level p := by
  have h := abs_lt.mp (abs_ub_lt p.2)
  unfold level
  linarith [h.1]

theorem level_lt (p : Σ _ : ℕ, ℝ) : level p < (p.1 : ℝ) + 2 := by
  have h := abs_lt.mp (abs_ub_lt p.2)
  unfold level
  linarith [h.2]

theorem level_pos (p : Σ _ : ℕ, ℝ) : 0 < level p := by
  have h1 := lt_level p
  have h2 : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
  linarith

theorem level_injective : Function.Injective level := by
  rintro ⟨n, x⟩ ⟨m, y⟩ h
  have h1 := lt_level ⟨n, x⟩
  have h2 := level_lt ⟨n, x⟩
  have h3 := lt_level ⟨m, y⟩
  have h4 := level_lt ⟨m, y⟩
  rw [h] at h1 h2
  have hnm : n = m := by
    have a : (n : ℝ) < m + 1 := by linarith
    have b : (m : ℝ) < n + 1 := by linarith
    have a' : n < m + 1 := by exact_mod_cast a
    have b' : m < n + 1 := by exact_mod_cast b
    omega
  subst hnm
  have h' : (n : ℝ) + (3 + ub x) / 2 = n + (3 + ub y) / 2 := h
  have hub : ub x = ub y := by linarith
  rw [isEmbedding_ub.injective hub]

/-- The embedding of the cone over copies of the line into the line. -/
noncomputable def realConeMap : Cone ℝ → ℝ
  | none => 0
  | some p => (level p)⁻¹

theorem realConeMap_top : realConeMap SCone.top = 0 := rfl

theorem realConeMap_mk (p : Σ _ : ℕ, ℝ) : realConeMap (SCone.mk p) = (level p)⁻¹ := rfl

theorem isEmbedding_realConeMap : IsEmbedding realConeMap := by
  refine ⟨isInducing_iff_nhds.mpr fun c ↦ ?_, fun a b h ↦ ?_⟩
  · induction c using SCone.rec with
    | htop =>
      ext U
      rw [SCone.mem_nhds_top, mem_comap, realConeMap_top]
      constructor
      · rintro ⟨N, hN⟩
        refine ⟨Iio ((N : ℝ) + 1)⁻¹, Iio_mem_nhds (by positivity), fun c hc ↦ ?_⟩
        induction c using SCone.rec with
        | htop => exact hN (SCone.top_mem_tail N)
        | hmk p =>
          refine hN (SCone.mk_mem_tail.mpr ?_)
          have h1 : (level p)⁻¹ < ((N : ℝ) + 1)⁻¹ := hc
          have h2 : (N : ℝ) + 1 < level p := (inv_lt_inv₀ (level_pos p) (by positivity)).mp h1
          have h3 := level_lt p
          have h4 : (N : ℝ) < p.1 + 1 := by linarith
          have h5 : N < p.1 + 1 := by exact_mod_cast h4
          omega
      · rintro ⟨V, hV, hVU⟩
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, ?_⟩
        rintro c (rfl | ⟨p, hp, rfl⟩)
        · exact hVU (hball (Metric.mem_ball_self hε))
        · refine hVU (hball ?_)
          have h1 := lt_level p
          have h2 : (N : ℝ) ≤ p.1 := by exact_mod_cast hp
          have h3 : (level p)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (by linarith)
          have h4 : 0 < (level p)⁻¹ := inv_pos.mpr (level_pos p)
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, realConeMap_mk, abs_of_pos h4]
          rw [one_div] at hN
          linarith
    | hmk p =>
      obtain ⟨n, x⟩ := p
      rw [SCone.nhds_mk, Sigma.nhds_mk, Filter.map_map]
      have hne : level ⟨n, x⟩ ≠ 0 := (level_pos _).ne'
      apply le_antisymm
      · rw [← map_le_iff_le_comap, Filter.map_map]
        have hcont : ContinuousAt (fun x' : ℝ ↦ (level ⟨n, x'⟩)⁻¹) x :=
          ContinuousAt.inv₀ (continuous_const.add
            ((continuous_const.add isEmbedding_ub.continuous).div_const 2)).continuousAt hne
        exact hcont
      · intro U hU
        rw [isEmbedding_ub.isInducing.nhds_eq_comap] at hU
        obtain ⟨V, hV, hVU⟩ := mem_comap.mp (mem_map.mp hU)
        have hG : 2 * (level ⟨n, x⟩ - n) - 3 = ub x := by
          simp only [level]
          ring
        rw [mem_comap]
        refine ⟨Ioi 0 ∩ (fun y : ℝ ↦ y⁻¹) ⁻¹' (Ioo ((n : ℝ) + 1) (n + 2) ∩
          (fun t : ℝ ↦ 2 * (t - n) - 3) ⁻¹' V), ?_, ?_⟩
        · refine inter_mem (Ioi_mem_nhds (inv_pos.mpr (level_pos _)))
            ((continuousAt_inv₀ (inv_ne_zero hne)).preimage_mem_nhds ?_)
          rw [inv_inv]
          refine inter_mem (Ioo_mem_nhds (lt_level ⟨n, x⟩) (level_lt ⟨n, x⟩))
            (ContinuousAt.preimage_mem_nhds (by fun_prop) ?_)
          rw [hG]
          exact hV
        · intro c hc
          induction c using SCone.rec with
          | htop => exact absurd (show (0 : ℝ) < 0 from hc.1) (lt_irrefl _)
          | hmk q =>
            obtain ⟨m, x'⟩ := q
            have h2 : level ⟨m, x'⟩ ∈ Ioo ((n : ℝ) + 1) (n + 2) ∩
                (fun t : ℝ ↦ 2 * (t - n) - 3) ⁻¹' V := by
              have h := hc.2
              rwa [mem_preimage, realConeMap_mk, inv_inv] at h
            have h3 := lt_level ⟨m, x'⟩
            have h4 := level_lt ⟨m, x'⟩
            have hmn : m = n := by
              have a : (n : ℝ) < m + 1 := by linarith [h2.1.1]
              have b : (m : ℝ) < n + 1 := by linarith [h2.1.2]
              have a' : n < m + 1 := by exact_mod_cast a
              have b' : m < n + 1 := by exact_mod_cast b
              omega
            subst hmn
            have h5 : 2 * (level ⟨m, x'⟩ - m) - 3 = ub x' := by
              simp only [level]
              ring
            have h6 : ub x' ∈ V := by
              rw [← h5]
              exact h2.2
            exact hVU h6
  · induction a using SCone.rec with
    | htop =>
      induction b using SCone.rec with
      | htop => rfl
      | hmk q => exact absurd h (inv_pos.mpr (level_pos q)).ne
    | hmk p =>
      induction b using SCone.rec with
      | htop => exact absurd h (inv_pos.mpr (level_pos p)).ne'
      | hmk q => rw [level_injective (inv_inj.mp h)]

/-- The cone over countably many copies of the line embeds in the line. -/
theorem cone_real_emb : Cone ℝ ≼ ℝ := ⟨realConeMap, isEmbedding_realConeMap⟩

section closure

variable {X : ℕ → Type} [∀ n, TopologicalSpace (X n)] {Y Z : Type} [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- A cone over blocks that embed in the line embeds in the line. -/
theorem SCone.emb_real (h : ∀ n, X n ≼ ℝ) : SCone X ≼ ℝ :=
  (SCone.emb_of_blocks (Y := fun _ ↦ ℝ) h).trans cone_real_emb

/-- A countable disjoint sum of spaces that embed in the line embeds in the line. -/
theorem sigma_emb_real (h : ∀ n, X n ≼ ℝ) : (Σ n, X n) ≼ ℝ :=
  emb_sigma_scone.trans (SCone.emb_real h)

/-- A sum of two spaces that embed in the line embeds in the line. -/
theorem sum_emb_real (hY : Y ≼ ℝ) (hZ : Z ≼ ℝ) : Y ⊕ Z ≼ ℝ :=
  ((Emb.sum hY hZ).trans sum_self_emb_sigma_nat).trans (sigma_emb_real fun _ ↦ Emb.refl ℝ)

end closure

theorem Pt_emb_real : Pt ≼ ℝ := ⟨fun _ ↦ 0, IsEmbedding.of_subsingleton _⟩

theorem Sg_emb_real : Sg ≼ ℝ := SCone.emb_real fun _ ↦ Pt_emb_real

theorem Nn_emb_real : Nn ≼ ℝ := sigma_emb_real fun _ ↦ Pt_emb_real

theorem Ww_emb_real : Ww ≼ ℝ := SCone.emb_real fun _ ↦ Nn_emb_real

theorem T0_emb_real : T0 ≼ ℝ := sigma_emb_real fun _ ↦ Sg_emb_real

theorem G1_emb_real : G1 ≼ ℝ := SCone.emb_real fun _ ↦ Sg_emb_real

theorem G2_emb_real : G2 ≼ ℝ := SCone.emb_real fun _ ↦ T0_emb_real

theorem G3_emb_real : G3 ≼ ℝ := SCone.emb_real fun _ ↦ Ww_emb_real

theorem G4_emb_real : G4 ≼ ℝ := SCone.emb_real fun _ ↦ sum_emb_real T0_emb_real Ww_emb_real

theorem G5_emb_real : G5 ≼ ℝ := SCone.emb_real fun _ ↦ sigma_emb_real fun _ ↦ Ww_emb_real

theorem H1_emb_real : H1 ≼ ℝ :=
  SCone.emb_real fun _ ↦ sum_emb_real (sigma_emb_real fun _ ↦ Ww_emb_real) G1_emb_real

theorem H3_emb_real : H3 ≼ ℝ := SCone.emb_real fun _ ↦ G3_emb_real

theorem AA_emb_real : AA ≼ ℝ :=
  sum_emb_real (sigma_emb_real fun _ ↦ G2_emb_real) (sigma_emb_real fun _ ↦ G3_emb_real)

end Funktor.Open.P58
