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
import Funktor.P149.Solid

/-!
# Scottish Book entry 149: the counterexample is not degenerate

The counterexample in `Funktor/P149/Solid.lean` shows `V₁(Q) ≤ V₂(Q)`, which refutes
`V₂(Q) < V₁(Q)`. This file checks that the two potentials are genuine positive real numbers:
`0 < V₁(Q)` and `V₂(Q) < ∞`. So the refutation does not rest on `∞ ≤ ∞` or on `0 ≤ 0` (for
example on a wrong normalisation of the Hausdorff measure).

The boundary of the box `K₂` is covered by six faces, each an affine image of the square
`[-1, 1]²`. On the bottom face through `Q` the integrand is `1 / ‖p‖`, which is integrable in two
dimensions; on the other five faces it is at most `2`. The bottom face also lies in the boundary of
`K₁`, and the integrand is at least `1 / 2` on a part of it of positive area.
-/

namespace Funktor.P149

open MeasureTheory Set Module ScottishBook149

/-- The parameter square `[-1, 1]²`. -/
def sq : Set U := {p | |p 0| ≤ 1 ∧ |p 1| ≤ 1}

lemma norm_U (p : U) : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [sq_abs]

lemma norm_le_two {p : U} (hp : p ∈ sq) : ‖p‖ ≤ 2 := by
  rw [norm_U, Real.sqrt_le_left (by norm_num)]
  obtain ⟨h0, h1⟩ := hp
  have := sq_le_one_iff_abs_le_one (p 0) |>.2 h0
  have := sq_le_one_iff_abs_le_one (p 1) |>.2 h1
  linarith

lemma isCompact_sq : IsCompact sq := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous.abs continuous_const).inter
      (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous.abs continuous_const)
  · exact (Metric.isBounded_closedBall (x := (0 : U)) (r := 2)).subset fun p hp ↦ by
      simpa using norm_le_two hp

/-- A face: the affine image of the square. -/
def face (L : U →ₗ[ℝ] E3) (a : E3) : Set E3 := (fun p ↦ a + L p) '' sq

lemma measure_face_lt_top (L : U →ₗ[ℝ] E3) (a : E3) : (μH[2] : Measure E3) (face L a) < ⊤ := by
  have h := L.hausdorffMeasure_image_add a sq
  have hs : (μH[finrank ℝ U] : Measure U) sq < ⊤ := isCompact_sq.measure_lt_top
  rw [finrank_U] at h hs
  rw [face, h]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs

/-- Linear part of the parametrization of the faces `x₀ = ±1`. -/
noncomputable def LX : U →ₗ[ℝ] E3 where
  toFun p := !₂[0, p 0, p 1]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp

/-- Linear part of the parametrization of the faces `x₁ = ±1`. -/
noncomputable def LY : U →ₗ[ℝ] E3 where
  toFun p := !₂[p 0, 0, p 1]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp

lemma LX_apply (p : U) : LX p = !₂[0, p 0, p 1] := rfl

lemma LY_apply (p : U) : LY p = !₂[p 0, 0, p 1] := rfl

/-- The five faces of the box other than the bottom face. -/
def rest : Set E3 :=
  face LT 0 ∪ face LX !₂[1, 0, 0] ∪ face LX !₂[-1, 0, 0] ∪ face LY !₂[0, 1, 0] ∪
    face LY !₂[0, -1, 0]

lemma abs_le_one_of_mem_K₂ {x : E3} (hx : x ∈ K₂) : |x 2| ≤ 1 :=
  abs_le.2 ⟨by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩

/-- The boundary of the box lies in its six faces. -/
lemma frontier_K₂_subset : frontier K₂ ⊆ face LT Q ∪ rest := by
  intro x hx
  rw [frontier, isClosed_K₂.closure_eq] at hx
  obtain ⟨hK, hint⟩ := hx
  have hO : x ∉ O₂ := fun h ↦ hint (O₂_subset_interior h)
  obtain ⟨h0, h1, h2, h3⟩ := hK
  have h2' := abs_le_one_of_mem_K₂ (x := x) ⟨h0, h1, h2, h3⟩
  simp only [rest, face, mem_union]
  by_cases a0 : |x 0| < 1
  · by_cases a1 : |x 1| < 1
    · by_cases a2 : -(1 / 2) < x 2
      · have a3 : x 2 = 0 := by
          by_contra hne
          exact hO ⟨a0, a1, a2, lt_of_le_of_ne h3 hne⟩
        refine Or.inr (Or.inl (Or.inl (Or.inl (Or.inl ⟨!₂[x 0, x 1], ⟨by simpa using h0,
          by simpa using h1⟩, ?_⟩))))
        ext i; fin_cases i <;> simp [LT_apply, a3]
      · have a3 : x 2 = -(1 / 2) := le_antisymm (not_lt.1 a2) h2
        refine Or.inl ⟨!₂[x 0, x 1], ⟨by simpa using h0, by simpa using h1⟩, ?_⟩
        ext i; fin_cases i <;> simp [LT_apply, Q, a3]
    · have a1' : |x 1| = 1 := le_antisymm h1 (not_lt.1 a1)
      rcases abs_eq (zero_le_one' ℝ) |>.1 a1' with e | e
      · refine Or.inr (Or.inl (Or.inr ⟨!₂[x 0, x 2], ⟨by simpa using h0, by simpa using h2'⟩,
          ?_⟩))
        ext i; fin_cases i <;> simp [LY_apply, e]
      · refine Or.inr (Or.inr ⟨!₂[x 0, x 2], ⟨by simpa using h0, by simpa using h2'⟩, ?_⟩)
        ext i; fin_cases i <;> simp [LY_apply, e]
  · have a0' : |x 0| = 1 := le_antisymm h0 (not_lt.1 a0)
    rcases abs_eq (zero_le_one' ℝ) |>.1 a0' with e | e
    · refine Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨!₂[x 1, x 2], ⟨by simpa using h1,
        by simpa using h2'⟩, ?_⟩))))
      ext i; fin_cases i <;> simp [LX_apply, e]
    · refine Or.inr (Or.inl (Or.inl (Or.inr ⟨!₂[x 1, x 2], ⟨by simpa using h1,
        by simpa using h2'⟩, ?_⟩)))
      ext i; fin_cases i <;> simp [LX_apply, e]

lemma measure_rest_lt_top : (μH[2] : Measure E3) rest < ⊤ := by
  refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, measure_face_lt_top _ _⟩)
  refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, measure_face_lt_top _ _⟩)
  refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, measure_face_lt_top _ _⟩)
  exact (measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.2 ⟨measure_face_lt_top _ _, measure_face_lt_top _ _⟩)

lemma f_le_two {x : E3} (h : 1 / 4 ≤ x 0 ^ 2 + x 1 ^ 2 + (x 2 + 1 / 2) ^ 2) : f x ≤ 2 := by
  have hd : 1 / 2 ≤ dist Q x := by
    rw [dist_E3, Real.le_sqrt' (by norm_num)]
    simp [Q]
    nlinarith
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_ofNat 2)
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma f_le_two_of_mem_rest {x : E3} (hx : x ∈ rest) : f x ≤ 2 := by
  simp only [rest, face, mem_union] at hx
  rcases hx with ((((⟨p, -, rfl⟩ | ⟨p, -, rfl⟩) | ⟨p, -, rfl⟩) | ⟨p, -, rfl⟩) | ⟨p, -, rfl⟩) <;>
    refine f_le_two ?_ <;> simp [LT_apply, LX_apply, LY_apply] <;>
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 1 + 2⁻¹)]

lemma lintegral_rest_lt_top : ∫⁻ M in rest, f M ∂(μH[2] : Measure E3) < ⊤ := by
  calc ∫⁻ M in rest, f M ∂(μH[2] : Measure E3) ≤ ∫⁻ _ in rest, 2 ∂(μH[2] : Measure E3) :=
        setLIntegral_mono measurable_const fun x hx ↦ f_le_two_of_mem_rest hx
    _ = 2 * (μH[2] : Measure E3) rest := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top (by simp) measure_rest_lt_top

/-- The integrand on the bottom face. -/
lemma f_bottom (p : U) : f (Q + LT p) = ENNReal.ofReal ‖p‖⁻¹ := by
  rw [f, dist_self_add_right, one_div]
  congr 2
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [LT_apply]

lemma lintegral_bottom :
    ∫⁻ M in face LT Q, f M ∂(μH[2] : Measure E3) =
      ∫⁻ p in sq, ENNReal.ofReal ‖p‖⁻¹ ∂(μH[2] : Measure U) := by
  have h := LinearMap.setLIntegral_hausdorffMeasure_image_add injective_LT Q sq f
  rw [finrank_U, normDet_LT, ENNReal.ofReal_one, one_mul] at h
  simpa only [f_bottom, face] using h

lemma lintegral_bottom_lt_top : ∫⁻ M in face LT Q, f M ∂(μH[2] : Measure E3) < ⊤ := by
  have hloc : LocallyIntegrable (fun p : U ↦ ‖p‖⁻¹) (μH[finrank ℝ U] : Measure U) :=
    locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp)
      (ae_of_all _ fun p ↦ by simp [Real.rpow_neg_one])
      measurable_norm.inv.aestronglyMeasurable
  have h := (hloc.integrableOn_isCompact isCompact_sq).lintegral_lt_top
  rw [finrank_U] at h
  rw [lintegral_bottom]
  exact h

/-- The potential of the box at `Q` is finite. -/
theorem potential_K₂_lt_top : potential K₂ Q < ⊤ := by
  rw [potential_eq]
  calc ∫⁻ M in frontier K₂, f M ∂(μH[2] : Measure E3)
      ≤ ∫⁻ M in face LT Q ∪ rest, f M ∂(μH[2] : Measure E3) :=
        lintegral_mono_set frontier_K₂_subset
    _ ≤ ∫⁻ M in face LT Q, f M ∂(μH[2] : Measure E3) + ∫⁻ M in rest, f M ∂(μH[2] : Measure E3) :=
        lintegral_union_le _ _ _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨lintegral_bottom_lt_top, lintegral_rest_lt_top⟩

/-- The bottom face of the box lies in the boundary of `K₁`. -/
lemma face_bottom_subset : face LT Q ⊆ frontier K₁ := by
  rintro _ ⟨p, ⟨h0, h1⟩, rfl⟩
  rw [frontier, isClosed_K₁.closure_eq]
  refine ⟨K₂_subset ⟨by simpa [LT_apply, Q] using h0, by simpa [LT_apply, Q] using h1, ?_, ?_⟩,
    not_mem_interior_of_ge (i := 2) (c := -(1 / 2)) (fun x hx ↦ hx.2.2.1) ?_⟩ <;>
    simp [LT_apply, Q]

/-- An open piece of the square away from the origin. -/
def sq' : Set U := {p | 1 / 2 < p 0 ∧ p 0 < 1 ∧ |p 1| < 1}

lemma isOpen_sq' : IsOpen sq' :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous.abs continuous_const))

lemma sq'_subset : sq' ⊆ sq := fun p ⟨h0, h1, h2⟩ ↦
  ⟨abs_le.2 ⟨by linarith, h1.le⟩, h2.le⟩

/-- The potential of `K₁` at `Q` is positive. -/
theorem potential_K₁_pos : 0 < potential K₁ Q := by
  have hpos : 0 < (μH[2] : Measure U) sq' := by
    have : Measure.IsOpenPosMeasure (μH[finrank ℝ U] : Measure U) := inferInstance
    rw [finrank_U] at this
    exact isOpen_sq'.measure_pos _ ⟨!₂[3 / 4, 0], by simp [sq']; norm_num⟩
  rw [potential_eq]
  calc (0 : ENNReal) < ENNReal.ofReal (1 / 2) * (μH[2] : Measure U) sq' :=
        ENNReal.mul_pos (by simp) hpos.ne'
    _ = ∫⁻ _ in sq', ENNReal.ofReal (1 / 2) ∂(μH[2] : Measure U) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ p in sq', ENNReal.ofReal ‖p‖⁻¹ ∂(μH[2] : Measure U) := by
        refine setLIntegral_mono measurable_norm.inv.ennreal_ofReal fun p hp ↦ ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 := norm_le_two (sq'_subset hp)
        have hp0 : 0 < ‖p‖ := norm_pos_iff.2 fun h ↦ by
          have := hp.1; simp [h] at this; linarith
        rw [← one_div, div_le_div_iff₀ (by norm_num) hp0]
        linarith
    _ ≤ ∫⁻ p in sq, ENNReal.ofReal ‖p‖⁻¹ ∂(μH[2] : Measure U) := lintegral_mono_set sq'_subset
    _ = ∫⁻ M in face LT Q, f M ∂(μH[2] : Measure E3) := lintegral_bottom.symm
    _ ≤ ∫⁻ M in frontier K₁, f M ∂(μH[2] : Measure E3) := lintegral_mono_set face_bottom_subset

/-- Both potentials in the counterexample are positive real numbers, and `V₁(Q) ≤ V₂(Q)`. -/
theorem potential_nondegenerate :
    0 < potential K₁ Q ∧ potential K₁ Q ≤ potential K₂ Q ∧ potential K₂ Q < ⊤ :=
  ⟨potential_K₁_pos, potential_K₁_le, potential_K₂_lt_top⟩

end Funktor.P149
