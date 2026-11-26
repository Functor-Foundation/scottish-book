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

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# An injective bounded operator from a separable space into `ℓ²`

In a separable real normed space `E`, countably many functionals `g k` of norm `≤ 1` separate
points (`exists_seq_strongDual_separating`, Hahn–Banach at the points of a dense sequence). The
weighted coordinate operator `x ↦ ((1/2)ᵏ g k x)ₖ` (`StrongDual.toLp2`) is then an injective bounded
operator `E → ℓ²(ℕ)` of norm `≤ 2`, and it sends bounded weakly null sequences to norm null ones
(dominated convergence for series, `StrongDual.tendsto_toLp2`). Packaged: `exists_injective_toLp2`.

The proof of `StrongDual.tendsto_toLp2` uses `lp.norm_rpow_two_eq_tsum` (the squared `ℓ²` norm as a
series), `StrongDual.tendsto_toLp2_apply_rpow_two` (convergence of each coordinate),
`StrongDual.norm_toLp2_apply_rpow_two_le` (the summable bound `(1/4)ᵏ` on the unit ball) and
`tendsto_zero_of_tendsto_norm_rpow_two` (from `‖f n‖ ^ 2 → 0` to `f n → 0`).
The bound `‖StrongDual.toLp2 g hg‖ ≤ 2` is `StrongDual.norm_le_two_mul_of_forall_apply_eq`, via
`StrongDual.tsum_norm_half_pow_mul_apply_rpow_two_le` (the weighted squares sum to at most
`4/3 · ‖x‖ ^ 2`).

Used in the proof of the second question of Problem 89 of the Scottish Book (separable spaces).
-/

@[expose] public section

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A functional of norm `≤ 1` satisfies `|f x| ≤ ‖x‖`. -/
lemma StrongDual.abs_apply_le_of_norm_le {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) (x : E) :
    |f x| ≤ ‖x‖ := by
  simpa using f.le_of_opNorm_le hf x

/-- In a separable normed space, countably many functionals of norm `≤ 1` separate points. -/
lemma exists_seq_strongDual_separating [TopologicalSpace.SeparableSpace E] :
    ∃ g : ℕ → StrongDual ℝ E, (∀ k, ‖g k‖ ≤ 1) ∧ ∀ x : E, (∀ k, g k x = 0) → x = 0 := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  choose g hg hgd using fun k ↦ exists_dual_vector'' ℝ (d k)
  refine ⟨g, hg, fun x hx ↦ ?_⟩
  by_contra hx0
  have hpos : 0 < ‖x‖ / 2 := by positivity
  obtain ⟨k, hk⟩ := hd.exists_dist_lt x hpos
  rw [dist_eq_norm] at hk
  have h1 : ‖d k‖ ≤ ‖x - d k‖ := by
    have : g k (d k) = g k (d k - x) := by rw [map_sub, hx k, sub_zero]
    have h := StrongDual.abs_apply_le_of_norm_le (hg k) (d k - x)
    rw [← this, hgd k, RCLike.ofReal_real_eq_id, id, abs_of_nonneg (norm_nonneg _),
      norm_sub_rev] at h
    exact h
  have h2 : ‖x‖ ≤ ‖x - d k‖ + ‖d k‖ := norm_le_norm_sub_add x (d k)
  linarith

/- ### Squared norms -/

/-- In `ℓ²`, the square of the norm (as a real power) is the sum of the squares of the norms of
the coordinates. -/
lemma lp.norm_rpow_two_eq_tsum {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    (v : lp F 2) : ‖v‖ ^ (2 : ℝ) = ∑' k, ‖v k‖ ^ (2 : ℝ) := by
  have := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) v
  rwa [show (2 : ENNReal).toReal = 2 by norm_num] at this

/-- If `‖f n‖ ^ 2 → 0` (a real power), then `f n → 0`. -/
lemma tendsto_zero_of_tendsto_norm_rpow_two {α G : Type*} [SeminormedAddCommGroup G]
    {l : Filter α} {f : α → G} (h : Tendsto (fun n ↦ ‖f n‖ ^ (2 : ℝ)) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have := (Real.continuous_sqrt.tendsto 0).comp h
  simp only [Real.sqrt_zero] at this
  refine this.congr fun n ↦ ?_
  simp [Function.comp, Real.sqrt_sq (norm_nonneg _)]

/- ### The weighted coordinate operator -/

namespace StrongDual

variable (g : ℕ → StrongDual ℝ E)

lemma sq_half_pow_mul_apply_le (hg : ∀ k, ‖g k‖ ≤ 1) (x : E) (k : ℕ) :
    ‖(1 / 2 : ℝ) ^ k * g k x‖ ^ (2 : ℝ) ≤ (1 / 4 : ℝ) ^ k * ‖x‖ ^ 2 := by
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
  have h : (g k x) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_of_norm_le (hg k) x) 2
  have h4 : ((1 / 2 : ℝ) ^ 2) ^ k = (1 / 4 : ℝ) ^ k := by norm_num
  rw [h4]
  gcongr

lemma memℓp_half_pow_mul_apply (hg : ∀ k, ‖g k‖ ≤ 1) (x : E) :
    Memℓp (fun k ↦ (1 / 2 : ℝ) ^ k * g k x) 2 := by
  refine memℓp_gen ?_
  have hs : Summable fun k : ℕ ↦ (1 / 4 : ℝ) ^ k * ‖x‖ ^ 2 :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  refine hs.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
  simpa using sq_half_pow_mul_apply_le g hg x k

/-- The weighted squares `‖(1/2)ᵏ g k x‖ ^ 2` of a sequence of functionals of norm `≤ 1` sum to
at most `4/3 · ‖x‖ ^ 2`. -/
lemma tsum_norm_half_pow_mul_apply_rpow_two_le (hg : ∀ k, ‖g k‖ ≤ 1) (x : E) :
    ∑' k, ‖(1 / 2 : ℝ) ^ k * g k x‖ ^ (2 : ℝ) ≤ 4 / 3 * ‖x‖ ^ 2 := by
  have hs : Summable fun k : ℕ ↦ (1 / 4 : ℝ) ^ k * ‖x‖ ^ 2 :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  refine (Summable.tsum_le_tsum (fun k ↦ sq_half_pow_mul_apply_le g hg x k) ?_ hs).trans_eq ?_
  · simpa [h2] using (memℓp_half_pow_mul_apply g hg x).summable
      (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  · rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

/-- A vector of `ℓ²` with coordinates `(1/2)ᵏ g k x`, for functionals `g k` of norm `≤ 1`, has
norm at most `2 ‖x‖`. -/
lemma norm_le_two_mul_of_forall_apply_eq (hg : ∀ k, ‖g k‖ ≤ 1) (x : E)
    {v : lp (fun _ : ℕ ↦ ℝ) 2} (hv : ∀ k, v k = (1 / 2 : ℝ) ^ k * g k x) : ‖v‖ ≤ 2 * ‖x‖ := by
  refine lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  simp only [h2, hv]
  refine (tsum_norm_half_pow_mul_apply_rpow_two_le g hg x).trans ?_
  rw [Real.rpow_two]
  nlinarith [sq_nonneg ‖x‖]

/-- The weighted coordinate operator `x ↦ ((1/2)ᵏ g k x)ₖ ∈ ℓ²` of a sequence of functionals of
norm `≤ 1`; its norm is at most `2`. -/
noncomputable def toLp2 (hg : ∀ k, ‖g k‖ ≤ 1) : E →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ (1 / 2 : ℝ) ^ k * g k x, memℓp_half_pow_mul_apply g hg x⟩
      map_add' := fun x y ↦ lp.ext <| funext fun k ↦ by
        rw [lp.coeFn_add, Pi.add_apply]
        change (1 / 2 : ℝ) ^ k * g k (x + y) = (1 / 2 : ℝ) ^ k * g k x + (1 / 2 : ℝ) ^ k * g k y
        rw [map_add, mul_add]
      map_smul' := fun t x ↦ lp.ext <| funext fun k ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
        ring }
    2 fun x ↦ norm_le_two_mul_of_forall_apply_eq g hg x fun _ ↦ rfl

lemma toLp2_apply (hg : ∀ k, ‖g k‖ ≤ 1) (x : E) (k : ℕ) :
    toLp2 g hg x k = (1 / 2 : ℝ) ^ k * g k x := rfl

lemma toLp2_injective (hg : ∀ k, ‖g k‖ ≤ 1) (hsep : ∀ x : E, (∀ k, g k x = 0) → x = 0) :
    Function.Injective (toLp2 g hg) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine hsep x fun k ↦ ?_
  have := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v k) hx
  simp only [toLp2_apply] at this
  change (1 / 2 : ℝ) ^ k * g k x = 0 at this
  exact (mul_eq_zero.mp this).resolve_left (by positivity)

/-- On the unit ball the coordinates of `toLp2` satisfy `‖toLp2 g hg x k‖ ^ 2 ≤ (1/4)ᵏ`. -/
lemma norm_toLp2_apply_rpow_two_le (hg : ∀ k, ‖g k‖ ≤ 1) {x : E} (hx : ‖x‖ ≤ 1) (k : ℕ) :
    ‖toLp2 g hg x k‖ ^ (2 : ℝ) ≤ (1 / 4 : ℝ) ^ k :=
  (sq_half_pow_mul_apply_le g hg x k).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hx))

/-- If `g k (u n) → 0`, then the square of the `k`-th coordinate of `toLp2 g hg (u n)` tends
to `0`. -/
lemma tendsto_toLp2_apply_rpow_two (hg : ∀ k, ‖g k‖ ≤ 1) {α : Type*} {l : Filter α}
    {u : α → E} {k : ℕ} (hk : Tendsto (fun n ↦ g k (u n)) l (𝓝 0)) :
    Tendsto (fun n ↦ ‖toLp2 g hg (u n) k‖ ^ (2 : ℝ)) l (𝓝 0) := by
  have : Tendsto (fun n ↦ (1 / 2 : ℝ) ^ k * g k (u n)) l (𝓝 ((1 / 2 : ℝ) ^ k * 0)) :=
    hk.const_mul _
  rw [mul_zero] at this
  have h := ((continuous_norm.tendsto 0).comp this).rpow_const (p := (2 : ℝ))
    (Or.inr (by norm_num))
  simpa [Function.comp_def, toLp2_apply] using h

/-- `toLp2` sends bounded weakly null sequences to norm null ones. -/
lemma tendsto_toLp2 (hg : ∀ k, ‖g k‖ ≤ 1) (u : ℕ → E) (hu : ∀ n, ‖u n‖ ≤ 1)
    (hw : ∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (u n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ toLp2 g hg (u n)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n ↦ ‖toLp2 g hg (u n)‖ ^ (2 : ℝ)) atTop (𝓝 0) := by
    simp_rw [lp.norm_rpow_two_eq_tsum]
    simpa using tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun n k ↦ ‖toLp2 g hg (u n) k‖ ^ (2 : ℝ)) (g := fun _ ↦ (0 : ℝ))
      (bound := fun k ↦ (1 / 4 : ℝ) ^ k)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      (fun k ↦ tendsto_toLp2_apply_rpow_two g hg (hw (g k)))
      (Eventually.of_forall fun n k ↦ (Real.norm_of_nonneg (by positivity)).trans_le
        (norm_toLp2_apply_rpow_two_le g hg (hu n) k))
  exact tendsto_zero_of_tendsto_norm_rpow_two hsq

end StrongDual

/-- A separable real normed space admits an injective bounded operator into `ℓ²(ℕ)` that sends
bounded weakly null sequences to norm null sequences. -/
theorem exists_injective_toLp2 [TopologicalSpace.SeparableSpace E] :
    ∃ T : E →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2, Function.Injective T ∧
      ∀ u : ℕ → E, (∀ n, ‖u n‖ ≤ 1) →
        (∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (u n)) atTop (𝓝 0)) →
          Tendsto (fun n ↦ T (u n)) atTop (𝓝 0) := by
  obtain ⟨g, hg, hsep⟩ := exists_seq_strongDual_separating (E := E)
  exact ⟨StrongDual.toLp2 g hg, StrongDual.toLp2_injective g hg hsep,
    StrongDual.tendsto_toLp2 g hg⟩
