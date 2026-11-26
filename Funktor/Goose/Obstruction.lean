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
import Mathlib

/-!
# The trace obstruction to Mazur's approximation (steps O1–O5 of `Funktor/Goose/PLAN.md`)

Let `M W : ℕ → ℕ → ℝ`, with `M` bounded and tending to zero in each index uniformly in the other,
`W` absolutely summable, and

* (Z) `∑' (i, j), W i j * M a j * M i b = 0` for all `a b`,
* (T) `∑' (i, j), W i j * M i j ≠ 0`.

Then Mazur's question (Scottish Book Problem 153) has a negative answer: we build a continuous
`f` on the unit square with `f (tᵢ) (tⱼ) = M i j` on the nodes `tᵢ = 2⁻ⁱ`, using bumps with
pairwise disjoint supports, and the functional `g ↦ ∑' (i, j), W i j * g tᵢ tⱼ` separates `f`
from all of Mazur's approximants `∑ₖ cₖ f(aₖ, y) f(x, bₖ)`.

This is Grothendieck's trace criterion for the approximation property in the concrete form
needed for Problem 153; no Banach space theory is used.
-/

namespace Funktor.Goose

open Set Filter Topology unitInterval

noncomputable section

/-! ### Nodes and bumps -/

/-- The nodes `tᵢ = 2⁻ⁱ`. -/
def node (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i

lemma node_pos (i : ℕ) : 0 < node i := by unfold node; positivity

lemma node_le_one (i : ℕ) : node i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma node_le_half {i k : ℕ} (h : i < k) : node k ≤ node i / 2 := by
  unfold node
  calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ (i + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    _ = (1 / 2) ^ i / 2 := by rw [pow_succ]; ring

/-- The bump around `tᵢ` of radius `tᵢ / 8`. -/
def hat (i : ℕ) (x : ℝ) : ℝ := max 0 (1 - |x - node i| / (node i / 8))

lemma hat_nonneg (i : ℕ) (x : ℝ) : 0 ≤ hat i x := le_max_left _ _

lemma hat_le_one (i : ℕ) (x : ℝ) : hat i x ≤ 1 := by
  have : 0 ≤ |x - node i| / (node i / 8) :=
    div_nonneg (abs_nonneg _) (by linarith [node_pos i])
  exact max_le zero_le_one (by linarith)

lemma hat_self (i : ℕ) : hat i (node i) = 1 := by simp [hat]

lemma continuous_hat (i : ℕ) : Continuous (hat i) := by
  unfold hat; fun_prop

lemma lt_of_hat_ne_zero {i : ℕ} {x : ℝ} (h : hat i x ≠ 0) : |x - node i| < node i / 8 := by
  have hp := node_pos i
  by_contra hcon
  rw [not_lt] at hcon
  apply h
  unfold hat
  apply max_eq_left
  have : 1 ≤ |x - node i| / (node i / 8) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  linarith

/-- Distinct bumps have disjoint supports. -/
lemma hat_disjoint {i k : ℕ} {x : ℝ} (hi : hat i x ≠ 0) (hk : hat k x ≠ 0) : i = k := by
  have h1 := abs_lt.1 (lt_of_hat_ne_zero hi)
  have h2 := abs_lt.1 (lt_of_hat_ne_zero hk)
  have pi := node_pos i
  have pk := node_pos k
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := node_le_half h
    linarith [h1.1, h1.2, h2.1, h2.2]
  · have := node_le_half h
    linarith [h1.1, h1.2, h2.1, h2.2]

lemma exists_act (x : ℝ) : ∃ i₀, ∀ i, i ≠ i₀ → hat i x = 0 := by
  by_cases h : ∃ i, hat i x ≠ 0
  · obtain ⟨i₀, hi₀⟩ := h
    exact ⟨i₀, fun i hi ↦ by
      by_contra hne
      exact hi (hat_disjoint hne hi₀)⟩
  · simp only [not_exists, not_not] at h
    exact ⟨0, fun i _ ↦ h i⟩

/-- The only bump that may be nonzero at `x`. -/
def act (x : ℝ) : ℕ := Classical.choose (exists_act x)

lemma hat_eq_zero_of_ne_act {i : ℕ} {x : ℝ} (h : i ≠ act x) : hat i x = 0 :=
  Classical.choose_spec (exists_act x) i h

lemma act_node (i : ℕ) : act (node i) = i := by
  by_contra h
  have := hat_eq_zero_of_ne_act (Ne.symm h)
  rw [hat_self] at this
  exact one_ne_zero this

/-! ### Interpolation -/

/-- The interpolating function: `F M (tᵢ) (tⱼ) = M i j`. -/
def F (M : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ := hat (act x) x * hat (act y) y * M (act x) (act y)

lemma F_node (M : ℕ → ℕ → ℝ) (i j : ℕ) : F M (node i) (node j) = M i j := by
  simp [F, act_node, hat_self]

lemma F_left (M : ℕ → ℕ → ℝ) (a : ℝ) (j : ℕ) : F M a (node j) = hat (act a) a * M (act a) j := by
  simp [F, act_node, hat_self]

lemma F_right (M : ℕ → ℕ → ℝ) (i : ℕ) (b : ℝ) :
    F M (node i) b = hat (act b) b * M i (act b) := by
  simp [F, act_node, hat_self]

lemma abs_F_le (M : ℕ → ℕ → ℝ) (x y : ℝ) : |F M x y| ≤ |M (act x) (act y)| := by
  unfold F
  rw [abs_mul, abs_mul, abs_of_nonneg (hat_nonneg _ _), abs_of_nonneg (hat_nonneg _ _)]
  have h1 := hat_le_one (act x) x
  have h2 := hat_le_one (act y) y
  have h3 := hat_nonneg (act x) x
  have h4 := hat_nonneg (act y) y
  calc hat (act x) x * hat (act y) y * |M (act x) (act y)|
      ≤ 1 * 1 * |M (act x) (act y)| := by gcongr
    _ = |M (act x) (act y)| := by ring

/-- Finite truncations of the interpolation. -/
def FN (M : ℕ → ℕ → ℝ) (N : ℕ) (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, hat i x * hat j y * M i j

lemma sum_hat (N : ℕ) (g : ℕ → ℝ) (x : ℝ) :
    ∑ i ∈ Finset.range N, hat i x * g i = if act x < N then hat (act x) x * g (act x) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (act x)]
    · intro b _ hb; rw [hat_eq_zero_of_ne_act hb, zero_mul]
    · intro h'; exact absurd (Finset.mem_range.2 h) h'
  · apply Finset.sum_eq_zero
    intro i hi
    have : i ≠ act x := by
      rintro rfl; exact h (Finset.mem_range.1 hi)
    rw [hat_eq_zero_of_ne_act this, zero_mul]

lemma FN_eq (M : ℕ → ℕ → ℝ) (N : ℕ) (x y : ℝ) :
    FN M N x y = if act x < N ∧ act y < N then F M x y else 0 := by
  have h1 : FN M N x y = ∑ i ∈ Finset.range N, hat i x * ∑ j ∈ Finset.range N, hat j y * M i j := by
    unfold FN
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, sum_hat]
  by_cases hx : act x < N <;> by_cases hy : act y < N <;> simp [hx, hy, F, sum_hat, mul_assoc]

lemma continuous_FN (M : ℕ → ℕ → ℝ) (N : ℕ) : Continuous fun q : ℝ × ℝ ↦ FN M N q.1 q.2 := by
  unfold FN
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact (((continuous_hat i).comp continuous_fst).mul ((continuous_hat j).comp continuous_snd)).mul
    continuous_const

/-- The interpolation is continuous when `M` decays in each index uniformly in the other. -/
theorem continuous_F (M : ℕ → ℕ → ℝ) (hrow : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j, |M i j| ≤ ε)
    (hcol : ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ i, |M i j| ≤ ε) :
    Continuous fun q : ℝ × ℝ ↦ F M q.1 q.2 := by
  refine TendstoUniformly.continuous (F := fun N (q : ℝ × ℝ) ↦ FN M N q.1 q.2) (p := atTop) ?_
    (Eventually.of_forall fun N ↦ continuous_FN M N).frequently
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N1, h1⟩ := hrow (ε / 2) (by linarith)
  obtain ⟨N2, h2⟩ := hcol (ε / 2) (by linarith)
  filter_upwards [eventually_ge_atTop (max N1 N2)] with N hN
  intro q
  rw [Real.dist_eq, FN_eq]
  split_ifs with h
  · simpa using hε
  · rw [sub_zero]
    have hM : |M (act q.1) (act q.2)| ≤ ε / 2 := by
      rcases not_and_or.1 h with h | h
      · exact h1 _ (by omega) _
      · exact h2 _ (by omega) _
    linarith [abs_F_le M q.1 q.2]

/-! ### The obstruction -/

/-- The unit-interval node `tᵢ`. -/
def ndI (i : ℕ) : I := ⟨node i, (node_pos i).le, node_le_one i⟩

lemma summable_of_abs_le (W : ℕ → ℕ → ℝ) (hW : Summable fun p : ℕ × ℕ ↦ |W p.1 p.2|)
    (u : ℕ × ℕ → ℝ) (C : ℝ) (hu : ∀ p, |u p| ≤ |W p.1 p.2| * C) : Summable u :=
  Summable.of_norm_bounded (hW.mul_right C) fun p ↦ by rw [Real.norm_eq_abs]; exact hu p

/-- The functional `g ↦ ∑' W g` is bounded by `‖W‖₁ ‖g‖∞` (O3). -/
lemma abs_tsum_le_of_le (W : ℕ → ℕ → ℝ) (hW : Summable fun p : ℕ × ℕ ↦ |W p.1 p.2|)
    (u : ℕ × ℕ → ℝ) (ε : ℝ) (hu : ∀ p, |u p| ≤ |W p.1 p.2| * ε) :
    |∑' p, u p| ≤ (∑' p : ℕ × ℕ, |W p.1 p.2|) * ε := by
  have hs : Summable fun p ↦ ‖u p‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ by rw [Real.norm_eq_abs]; exact hu p) (hW.mul_right ε)
  calc |∑' p, u p| = ‖∑' p, u p‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' p, ‖u p‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' p : ℕ × ℕ, |W p.1 p.2| * ε :=
        Summable.tsum_le_tsum (fun p ↦ by rw [Real.norm_eq_abs]; exact hu p) hs (hW.mul_right ε)
    _ = _ := tsum_mul_right

/-- The functional kills every product `(x, y) ↦ F a y * F x b` (O4). -/
lemma tsum_F_prod (M W : ℕ → ℕ → ℝ)
    (hZ : ∀ a b, ∑' p : ℕ × ℕ, W p.1 p.2 * M a p.2 * M p.1 b = 0) (a b : ℝ) :
    ∑' p : ℕ × ℕ, W p.1 p.2 * (F M a (node p.2) * F M (node p.1) b) = 0 := by
  have : ∀ p : ℕ × ℕ, W p.1 p.2 * (F M a (node p.2) * F M (node p.1) b) =
      (hat (act a) a * hat (act b) b) * (W p.1 p.2 * M (act a) p.2 * M p.1 (act b)) := by
    intro p; rw [F_left, F_right]; ring
  simp_rw [this]
  rw [tsum_mul_left, hZ, mul_zero]

/-- If `F M` has a Mazur approximation within `ε`, then `|T| ≤ ‖W‖₁ ε`. -/
lemma abs_trace_le (M W : ℕ → ℕ → ℝ) (B : ℝ) (hB : ∀ i j, |M i j| ≤ B)
    (hW : Summable fun p : ℕ × ℕ ↦ |W p.1 p.2|)
    (hZ : ∀ a b, ∑' p : ℕ × ℕ, W p.1 p.2 * M a p.2 * M p.1 b = 0)
    (n : ℕ) (a b : Fin n → ℝ) (c : Fin n → ℝ) (ε : ℝ)
    (hc : ∀ i j, |F M (node i) (node j) - ∑ k, c k * F M (a k) (node j) * F M (node i) (b k)| ≤ ε) :
    |∑' p : ℕ × ℕ, W p.1 p.2 * M p.1 p.2| ≤ (∑' p : ℕ × ℕ, |W p.1 p.2|) * ε := by
  have hfB : ∀ x y, |F M x y| ≤ B := fun x y ↦ (abs_F_le M x y).trans (hB _ _)
  set u : ℕ × ℕ → ℝ := fun p ↦ W p.1 p.2 * (F M (node p.1) (node p.2) -
    ∑ k, c k * F M (a k) (node p.2) * F M (node p.1) (b k)) with hu
  set v : Fin n → ℕ × ℕ → ℝ := fun k p ↦ c k * (W p.1 p.2 * (F M (a k) (node p.2) *
    F M (node p.1) (b k))) with hv
  have hsplit : ∀ p : ℕ × ℕ, W p.1 p.2 * M p.1 p.2 = u p + ∑ k, v k p := by
    intro p
    have e : ∑ k, v k p = W p.1 p.2 * ∑ k, c k * F M (a k) (node p.2) * F M (node p.1) (b k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp only [hv]; ring
    rw [e, hu]; simp only; rw [F_node]; ring
  have hus : ∀ p, |u p| ≤ |W p.1 p.2| * ε := by
    intro p; simp only [hu]; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hc p.1 p.2) (abs_nonneg _)
  have hvs : ∀ k, Summable (v k) := by
    intro k
    refine summable_of_abs_le W hW (v k) (|c k| * (B * B)) fun p ↦ ?_
    simp only [hv]
    rw [abs_mul, abs_mul, abs_mul]
    have h1 := hfB (a k) (node p.2)
    have h2 := hfB (node p.1) (b k)
    have h3 := abs_nonneg (c k)
    have h4 := abs_nonneg (W p.1 p.2)
    have h5 := abs_nonneg (F M (a k) (node p.2))
    have h6 := abs_nonneg (F M (node p.1) (b k))
    have h7 : 0 ≤ B := h5.trans h1
    calc |c k| * (|W p.1 p.2| * (|F M (a k) (node p.2)| * |F M (node p.1) (b k)|))
        ≤ |c k| * (|W p.1 p.2| * (B * B)) := by gcongr
      _ = |W p.1 p.2| * (|c k| * (B * B)) := by ring
  have hv0 : ∀ k, ∑' p, v k p = 0 := by
    intro k; simp only [hv]; rw [tsum_mul_left, tsum_F_prod M W hZ, mul_zero]
  have hT : ∑' p : ℕ × ℕ, W p.1 p.2 * M p.1 p.2 = ∑' p, u p := by
    simp_rw [hsplit]
    rw [Summable.tsum_add (summable_of_abs_le W hW u ε hus) (summable_sum fun k _ ↦ hvs k),
      Summable.tsum_finsetSum fun k _ ↦ hvs k]
    simp [hv0]
  rw [hT]
  exact abs_tsum_le_of_le W hW u ε hus

/-- **Obstruction lemma (O5).** A bounded matrix `M` decaying in each index, with an absolutely
summable `W` satisfying (Z) and (T), gives a negative answer to Mazur's question. -/
theorem not_mazur_of_obstruction (M W : ℕ → ℕ → ℝ) (hB : ∃ B, ∀ i j, |M i j| ≤ B)
    (hrow : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j, |M i j| ≤ ε)
    (hcol : ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ i, |M i j| ≤ ε)
    (hW : Summable fun p : ℕ × ℕ ↦ |W p.1 p.2|)
    (hZ : ∀ a b, ∑' p : ℕ × ℕ, W p.1 p.2 * M a p.2 * M p.1 b = 0)
    (hT : ∑' p : ℕ × ℕ, W p.1 p.2 * M p.1 p.2 ≠ 0) :
    ¬ ∀ f : I → I → ℝ, Continuous (Function.uncurry f) → ∀ ε > 0,
      ∃ (n : ℕ) (a b : Fin n → I) (c : Fin n → ℝ),
        ∀ x y, |f x y - ∑ k, c k * f (a k) y * f x (b k)| ≤ ε := by
  intro H
  obtain ⟨B, hB⟩ := hB
  have hT0 : 0 < |∑' p : ℕ × ℕ, W p.1 p.2 * M p.1 p.2| := abs_pos.2 hT
  have hS : 0 ≤ ∑' p : ℕ × ℕ, |W p.1 p.2| := tsum_nonneg fun _ ↦ abs_nonneg _
  have hf : Continuous (Function.uncurry fun x y : I ↦ F M x y) :=
    (continuous_F M hrow hcol).comp (continuous_subtype_val.prodMap continuous_subtype_val)
  obtain ⟨n, a, b, c, hc⟩ := H (fun x y : I ↦ F M x y) hf
    (|∑' p : ℕ × ℕ, W p.1 p.2 * M p.1 p.2| / (2 * (∑' p : ℕ × ℕ, |W p.1 p.2| + 1)))
    (div_pos hT0 (by positivity))
  have hle := abs_trace_le M W B hB hW hZ n (fun k ↦ a k) (fun k ↦ b k) c _
    (fun i j ↦ hc (ndI i) (ndI j))
  generalize |∑' p : ℕ × ℕ, W p.1 p.2 * M p.1 p.2| = T at hT0 hle
  generalize ∑' p : ℕ × ℕ, |W p.1 p.2| = S at hS hle
  rw [mul_div_assoc', le_div_iff₀ (by positivity)] at hle
  nlinarith

end

end Funktor.Goose
