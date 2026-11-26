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
import Funktor.P149.Pieces

/-!
# Scottish Book entry 149: the two bodies

`K₂` is the box `[-1, 1]² × [-1/2, 0]`, `K₁` is the box with the pyramid of height `7/24` over its
top face, and `Q = (0, 0, -1/2)` is the centre of the bottom face. The boundary of `K₁` outside
the pyramid surface `S` lies in the boundary of `K₂` and misses the top face `T`; the top face lies
in the boundary of `K₂`. Hence `V₁(Q) ≤ ∫_{∂K₁ \ S} + ∫_S ≤ ∫_{∂K₁ \ S} + ∫_T ≤ V₂(Q)`.
-/

namespace Funktor.P149

open MeasureTheory Set Metric ScottishBook149

/-- The box `[-1, 1]² × [-1/2, 0]`. -/
def K₂ : Set E3 := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ -(1 / 2) ≤ x 2 ∧ x 2 ≤ 0}

/-- The box with a pyramid of height `7/24` over its top face. -/
def K₁ : Set E3 :=
  {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ -(1 / 2) ≤ x 2 ∧ x 2 ≤ 7 / 24 * (1 - max |x 0| |x 1|)}

lemma cont (i : Fin 3) : Continuous fun x : E3 ↦ x i := (EuclideanSpace.proj i).continuous

lemma cont_max : Continuous fun x : E3 ↦ max |x 0| |x 1| :=
  ((cont 0).abs).max ((cont 1).abs)

lemma isClosed_K₁ : IsClosed K₁ :=
  (isClosed_le (cont 0).abs continuous_const).inter <|
    (isClosed_le (cont 1).abs continuous_const).inter <|
    (isClosed_le continuous_const (cont 2)).inter
      (isClosed_le (cont 2) (continuous_const.mul (continuous_const.sub cont_max)))

lemma isClosed_K₂ : IsClosed K₂ :=
  (isClosed_le (cont 0).abs continuous_const).inter <|
    (isClosed_le (cont 1).abs continuous_const).inter <|
    (isClosed_le continuous_const (cont 2)).inter (isClosed_le (cont 2) continuous_const)

lemma K₂_subset : K₂ ⊆ K₁ := by
  rintro x ⟨h0, h1, h2, h3⟩
  exact ⟨h0, h1, h2, h3.trans (by have := max_le h0 h1; nlinarith)⟩

lemma isBounded_K₁ : Bornology.IsBounded K₁ := by
  refine (isBounded_iff_forall_norm_le).2 ⟨2, fun x ⟨h0, h1, h2, h3⟩ ↦ ?_⟩
  have hm : 0 ≤ max |x 0| |x 1| := (abs_nonneg _).trans (le_max_left _ _)
  have h4 : |x 2| ≤ 1 := abs_le.2 ⟨by linarith, by nlinarith⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_left (by norm_num)]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_le.1 h0, abs_le.1 h1, abs_le.1 h4, sq_abs (x 0), sq_abs (x 1), sq_abs (x 2),
    mul_self_le_mul_self (abs_nonneg _) h0, mul_self_le_mul_self (abs_nonneg _) h1,
    mul_self_le_mul_self (abs_nonneg _) h4]

lemma convex_K₁ : Convex ℝ K₁ := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x0, x1, x2, x3⟩ := hx
  obtain ⟨y0, y1, y2, y3⟩ := hy
  have e : ∀ i, (a • x + b • y) i = a * x i + b * y i := fun i ↦ by simp
  have hab' : ∀ i, |a * x i + b * y i| ≤ a * |x i| + b * |y i| := fun i ↦ by
    calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hmax : max |a * x 0 + b * y 0| |a * x 1 + b * y 1| ≤
      a * max |x 0| |x 1| + b * max |y 0| |y 1| := by
    apply max_le
    · exact (hab' 0).trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
    · exact (hab' 1).trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  simp only [K₁, mem_ofPred_eq, e]
  refine ⟨(hab' 0).trans ?_, (hab' 1).trans ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left x3 ha, mul_le_mul_of_nonneg_left y3 hb]

lemma convex_K₂ : Convex ℝ K₂ := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x0, x1, x2, x3⟩ := hx
  obtain ⟨y0, y1, y2, y3⟩ := hy
  have e : ∀ i, (a • x + b • y) i = a * x i + b * y i := fun i ↦ by simp
  have hab' : ∀ i, |a * x i + b * y i| ≤ a * |x i| + b * |y i| := fun i ↦ by
    calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  simp only [K₂, mem_ofPred_eq, e]
  refine ⟨(hab' 0).trans ?_, (hab' 1).trans ?_, ?_, ?_⟩ <;> nlinarith

/-- The open box, inside `K₂`. -/
def O₂ : Set E3 := {x | |x 0| < 1 ∧ |x 1| < 1 ∧ -(1 / 2) < x 2 ∧ x 2 < 0}

/-- The open part of `K₁`. -/
def O₁ : Set E3 :=
  {x | |x 0| < 1 ∧ |x 1| < 1 ∧ -(1 / 2) < x 2 ∧ x 2 < 7 / 24 * (1 - max |x 0| |x 1|)}

lemma O₁_subset_interior : O₁ ⊆ interior K₁ := by
  apply interior_maximal
  · rintro x ⟨h0, h1, h2, h3⟩; exact ⟨h0.le, h1.le, h2.le, h3.le⟩
  · exact (isOpen_lt (cont 0).abs continuous_const).inter <|
      (isOpen_lt (cont 1).abs continuous_const).inter <| (isOpen_lt continuous_const (cont 2)).inter
        (isOpen_lt (cont 2) (continuous_const.mul (continuous_const.sub cont_max)))

lemma O₂_subset_interior : O₂ ⊆ interior K₂ := by
  apply interior_maximal
  · rintro x ⟨h0, h1, h2, h3⟩; exact ⟨h0.le, h1.le, h2.le, h3.le⟩
  · exact (isOpen_lt (cont 0).abs continuous_const).inter <|
      (isOpen_lt (cont 1).abs continuous_const).inter <| (isOpen_lt continuous_const (cont 2)).inter
        (isOpen_lt (cont 2) continuous_const)

/-- The centre of the open box. -/
noncomputable def P₀ : E3 := !₂[0, 0, -(1 / 4)]

lemma P₀_mem : P₀ ∈ O₂ := by simp [P₀, O₂]; norm_num

lemma isConvexBody_K₂ : IsConvexBody K₂ :=
  ⟨Metric.isCompact_of_isClosed_isBounded isClosed_K₂ (isBounded_K₁.subset K₂_subset), convex_K₂,
    ⟨P₀, O₂_subset_interior P₀_mem⟩⟩

lemma isConvexBody_K₁ : IsConvexBody K₁ :=
  ⟨Metric.isCompact_of_isClosed_isBounded isClosed_K₁ isBounded_K₁, convex_K₁,
    ⟨P₀, interior_mono K₂_subset (O₂_subset_interior P₀_mem)⟩⟩

lemma K₂_ne : K₂ ≠ K₁ := by
  intro h
  have : (!₂[0, 0, 7 / 24] : E3) ∈ K₁ := by simp [K₁]; norm_num
  rw [← h] at this
  have := this.2.2.2
  simp at this
  linarith

/-- A point where a coordinate attains its bound on `K` is not interior. -/
lemma not_mem_interior_of_le {K : Set E3} {i : Fin 3} {c : ℝ} (hK : ∀ x ∈ K, x i ≤ c) {x : E3}
    (hx : x i = c) : x ∉ interior K := by
  intro h
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x h
  have hy : x + EuclideanSpace.single i (ε / 2) ∈ ball x ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  have := hK _ (interior_subset (hb hy))
  simp at this
  linarith

lemma not_mem_interior_of_ge {K : Set E3} {i : Fin 3} {c : ℝ} (hK : ∀ x ∈ K, c ≤ x i) {x : E3}
    (hx : x i = c) : x ∉ interior K := by
  intro h
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x h
  have hy : x - EuclideanSpace.single i (ε / 2) ∈ ball x ε := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, PiLp.norm_single,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have := hK _ (interior_subset (hb hy))
  simp at this
  linarith

lemma Q_mem_frontier_K₁ : Q ∈ frontier K₁ := by
  rw [frontier, isClosed_K₁.closure_eq]
  refine ⟨?_, not_mem_interior_of_ge (i := 2) (c := -(1 / 2)) (fun x hx ↦ hx.2.2.1) (by simp [Q])⟩
  simp [Q, K₁]; norm_num

lemma Q_mem_frontier_K₂ : Q ∈ frontier K₂ := by
  rw [frontier, isClosed_K₂.closure_eq]
  refine ⟨?_, not_mem_interior_of_ge (i := 2) (c := -(1 / 2)) (fun x hx ↦ hx.2.2.1) (by simp [Q])⟩
  simp [Q, K₂]

/-- A boundary point of `K₁` off the pyramid surface lies in `K₂` strictly below the top face. -/
lemma frontier_K₁_diff {x : E3} (hx : x ∈ frontier K₁) (hS : x ∉ S) : x ∈ K₂ ∧ x 2 < 0 := by
  rw [frontier, isClosed_K₁.closure_eq] at hx
  obtain ⟨⟨h0, h1, h2, h3⟩, hint⟩ := hx
  have h3' : x 2 < 7 / 24 * (1 - max |x 0| |x 1|) :=
    lt_of_le_of_ne h3 fun h ↦ hS ⟨h0, h1, h⟩
  have hm : max |x 0| |x 1| ≤ 1 := max_le h0 h1
  have key : x 2 < 0 := by
    by_contra hneg
    push Not at hneg
    apply hint
    apply O₁_subset_interior
    refine ⟨?_, ?_, by linarith, h3'⟩
    · by_contra h; push Not at h
      have : max |x 0| |x 1| = 1 := le_antisymm hm (h.trans (le_max_left _ _))
      rw [this] at h3'; linarith
    · by_contra h; push Not at h
      have : max |x 0| |x 1| = 1 := le_antisymm hm (h.trans (le_max_right _ _))
      rw [this] at h3'; linarith
  exact ⟨⟨h0, h1, h2, key.le⟩, key⟩

lemma frontier_K₁_diff_subset : frontier K₁ \ S ⊆ frontier K₂ := by
  rintro x ⟨hx, hS⟩
  have h := frontier_K₁_diff hx hS
  rw [frontier, isClosed_K₂.closure_eq]
  refine ⟨h.1, fun hi ↦ ?_⟩
  rw [frontier, isClosed_K₁.closure_eq] at hx
  exact hx.2 (interior_mono K₂_subset hi)

lemma T_subset : T ⊆ frontier K₂ := by
  rintro x ⟨h0, h1, h2⟩
  rw [frontier, isClosed_K₂.closure_eq]
  exact ⟨⟨h0, h1, by rw [h2]; norm_num, h2.le⟩,
    not_mem_interior_of_le (i := 2) (c := 0) (fun y hy ↦ hy.2.2.2) h2⟩

lemma disjoint_T : Disjoint (frontier K₁ \ S) T := by
  rw [Set.disjoint_left]
  rintro x ⟨hx, hS⟩ ⟨-, -, h2⟩
  have := (frontier_K₁_diff hx hS).2
  linarith

lemma measurableSet_T : MeasurableSet T :=
  ((isClosed_le (cont 0).abs continuous_const).inter <|
    (isClosed_le (cont 1).abs continuous_const).inter
      (isClosed_eq (cont 2) continuous_const)).measurableSet

lemma potential_eq (K : Set E3) : potential K Q = ∫⁻ M in frontier K, f M ∂(μH[2] : Measure E3) :=
  rfl

/-- The potential at `Q` of the larger body is at most that of the smaller one. -/
theorem potential_K₁_le : potential K₁ Q ≤ potential K₂ Q := by
  rw [potential_eq, potential_eq]
  calc ∫⁻ M in frontier K₁, f M ∂(μH[2] : Measure E3)
      ≤ ∫⁻ M in (frontier K₁ \ S) ∪ S, f M ∂(μH[2] : Measure E3) :=
        lintegral_mono_set fun x hx ↦ by
          by_cases h : x ∈ S
          · exact Or.inr h
          · exact Or.inl ⟨hx, h⟩
    _ ≤ ∫⁻ M in frontier K₁ \ S, f M ∂(μH[2] : Measure E3) +
          ∫⁻ M in S, f M ∂(μH[2] : Measure E3) := lintegral_union_le _ _ _
    _ ≤ ∫⁻ M in frontier K₁ \ S, f M ∂(μH[2] : Measure E3) +
          ∫⁻ M in T, f M ∂(μH[2] : Measure E3) := add_le_add le_rfl lintegral_S_le_T
    _ = ∫⁻ M in (frontier K₁ \ S) ∪ T, f M ∂(μH[2] : Measure E3) :=
        (lintegral_union measurableSet_T disjoint_T).symm
    _ ≤ ∫⁻ M in frontier K₂, f M ∂(μH[2] : Measure E3) :=
        lintegral_mono_set (union_subset frontier_K₁_diff_subset T_subset)

/-- Entry 149 as stated is false. -/
theorem not_scottish_book_149 :
    ¬ ∀ (K₁ K₂ : Set E3), IsConvexBody K₁ → IsConvexBody K₂ → K₂ ⊆ K₁ → K₂ ≠ K₁ →
      ∀ Q : E3, Q ∈ frontier K₁ → Q ∈ frontier K₂ → potential K₂ Q < potential K₁ Q := by
  intro h
  exact (h K₁ K₂ isConvexBody_K₁ isConvexBody_K₂ K₂_subset K₂_ne Q Q_mem_frontier_K₁
    Q_mem_frontier_K₂).not_ge potential_K₁_le

end Funktor.P149
