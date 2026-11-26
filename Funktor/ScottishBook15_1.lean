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
import FormalConjectures.ScottishBook.«15_1»

/-!
# Scottish Book Problem 15.1: a complete metrizable space with a bounded ball, not normable

Proof of `ScottishBook15_1.scottish_book_15_1` with Mazur's example `ℓᵖ`, `p = 1/2` (the answer
in the statement file), the details in our words. `E` is the space of real sequences with
`Σ √|xₙ| < ∞`, with the `F`-norm `‖x‖ = Σ √|xₙ|` (a group norm with `‖t x‖ = √|t| ‖x‖`). It is a
complete metrizable topological vector space, the unit ball is bounded (`‖x / t‖ = ‖x‖ / √|t|`),
but it is not locally convex: a convex neighbourhood of `0` inside the unit ball contains
`t eₙ` for a fixed `t > 0`, hence their averages `(t / N) (e₀ + ⋯ + e_{N-1})`, whose `F`-norm is
`√(t N)`.
-/

open ScottishBook15_1

namespace Funktor.ScottishBook15_1

open Topology Filter

lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  simpa only [Real.sqrt_eq_rpow] using Real.rpow_add_le_add_rpow ha hb (by norm_num) (by norm_num)

lemma sqrt_abs_add_le (a b : ℝ) : √|a + b| ≤ √|a| + √|b| :=
  (Real.sqrt_le_sqrt (abs_add_le a b)).trans (sqrt_add_le (abs_nonneg a) (abs_nonneg b))

/-- The sequences with `Σ √|xₙ| < ∞`. -/
def S : Submodule ℝ (ℕ → ℝ) where
  carrier := {x | Summable fun n ↦ √|x n|}
  add_mem' {x y} hx hy :=
    (hx.add hy).of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) fun n ↦ sqrt_abs_add_le (x n) (y n)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simpa [abs_mul, Real.sqrt_mul (abs_nonneg c)] using hx.mul_left √|c|

/-- The space `ℓ^{1/2}`. -/
def E : Type := S

instance : AddCommGroup E := inferInstanceAs (AddCommGroup S)

instance : Module ℝ E := inferInstanceAs (Module ℝ S)

/-- The coordinates. -/
def E.c (x : E) (n : ℕ) : ℝ := (x : S).1 n

lemma E.summable (x : E) : Summable fun n ↦ √|x.c n| := (x : S).2

@[simp] lemma c_add (x y : E) (n : ℕ) : (x + y).c n = x.c n + y.c n := rfl
@[simp] lemma c_neg (x : E) (n : ℕ) : (-x).c n = -x.c n := rfl
@[simp] lemma c_sub (x y : E) (n : ℕ) : (x - y).c n = x.c n - y.c n := rfl
@[simp] lemma c_smul (t : ℝ) (x : E) (n : ℕ) : (t • x).c n = t * x.c n := rfl
@[simp] lemma c_zero (n : ℕ) : (0 : E).c n = 0 := rfl

lemma E.ext {x y : E} (h : ∀ n, x.c n = y.c n) : x = y :=
  (Subtype.ext (funext h) : (x : S) = (y : S))

/-- The coordinate maps are linear. -/
def cL (n : ℕ) : E →ₗ[ℝ] ℝ where
  toFun x := x.c n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma cL_apply (n : ℕ) (x : E) : cL n x = x.c n := rfl

/-- The `F`-norm `Σ √|xₙ|`. -/
noncomputable def fnorm : AddGroupNorm E where
  toFun x := ∑' n, √|x.c n|
  map_zero' := by simp
  add_le' x y := by
    rw [← x.summable.tsum_add y.summable]
    exact (x + y).summable.tsum_le_tsum (fun n ↦ by simpa using sqrt_abs_add_le (x.c n) (y.c n))
      (x.summable.add y.summable)
  neg' x := by simp
  eq_zero_of_map_eq_zero' x hx := E.ext fun n ↦ by
    have := congrFun ((hasSum_zero_iff_of_nonneg fun k ↦ Real.sqrt_nonneg |x.c k|).mp
      (hx ▸ x.summable.hasSum)) n
    simp only [Pi.zero_apply, Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero] at this
    simpa using this

noncomputable instance : NormedAddCommGroup E := fnorm.toNormedAddCommGroup

lemma norm_def (x : E) : ‖x‖ = ∑' n, √|x.c n| := rfl

lemma norm_smul' (t : ℝ) (x : E) : ‖t • x‖ = √|t| * ‖x‖ := by
  rw [norm_def, norm_def, ← tsum_mul_left]
  congr 1
  funext n
  rw [c_smul, abs_mul, Real.sqrt_mul (abs_nonneg _)]

lemma sqrt_abs_c_le (x : E) (n : ℕ) : √|x.c n| ≤ ‖x‖ :=
  x.summable.le_tsum n fun _ _ ↦ Real.sqrt_nonneg _

instance : ContinuousSMul ℝ E := by
  refine .of_nhds_zero ?_ (fun x ↦ ?_) (fun a ↦ ?_) <;>
    rw [tendsto_zero_iff_norm_tendsto_zero] <;> simp only [norm_smul']
  · rw [← nhds_prod_eq]
    exact (by fun_prop : Continuous fun p : ℝ × E ↦ √|p.1| * ‖p.2‖).tendsto' 0 0 (by simp)
  · exact (by fun_prop : Continuous fun a : ℝ ↦ √|a| * ‖x‖).tendsto' 0 0 (by simp)
  · exact (by fun_prop : Continuous fun m : E ↦ √|a| * ‖m‖).tendsto' 0 0 (by simp)

lemma uniformContinuous_c (n : ℕ) : UniformContinuous fun x : E ↦ x.c n := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨√ε, by positivity, fun {a b} hab ↦ ?_⟩
  have := (sqrt_abs_c_le (a - b) n).trans_lt (dist_eq_norm a b ▸ hab)
  rwa [c_sub, Real.sqrt_lt_sqrt_iff (abs_nonneg _), ← Real.dist_eq] at this

instance : CompleteSpace E := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  choose x hx using fun n ↦
    cauchySeq_tendsto_of_complete ((uniformContinuous_c n).comp_cauchySeq hu)
  -- partial sums of the tail
  have key : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ s : Finset ℕ, ∑ n ∈ s, √|(u k).c n - x n| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun k hk s ↦ ?_⟩
    have hlim : Tendsto (fun m ↦ ∑ n ∈ s, √|(u k).c n - (u m).c n|) atTop
        (𝓝 (∑ n ∈ s, √|(u k).c n - x n|)) :=
      tendsto_finsetSum _ fun n _ ↦
        ((Real.continuous_sqrt.comp continuous_abs).comp
          (continuous_const.sub continuous_id)).tendsto (x n) |>.comp (hx n)
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    have hs := (u k - u m).summable.sum_le_tsum s fun _ _ ↦ Real.sqrt_nonneg _
    simp only [c_sub] at hs
    have := hN k hk m hm
    rw [dist_eq_norm, norm_def] at this
    exact hs.trans (le_of_lt (by simpa using this))
  have hsum : ∀ ε > 0, ∃ N, ∀ k ≥ N, Summable (fun n ↦ √|(u k).c n - x n|) ∧
      ∑' n, √|(u k).c n - x n| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := key ε hε
    exact ⟨N, fun k hk ↦ ⟨summable_of_sum_le (fun _ ↦ Real.sqrt_nonneg _) (hN k hk),
      Real.tsum_le_of_sum_le (fun _ ↦ Real.sqrt_nonneg _) (hN k hk)⟩⟩
  obtain ⟨N₁, hN₁⟩ := hsum 1 one_pos
  have hxS : Summable fun n ↦ √|x n| :=
    ((u N₁).summable.add (hN₁ N₁ le_rfl).1).of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _)
      fun n ↦ by
        have := sqrt_abs_add_le ((u N₁).c n) (-((u N₁).c n - x n))
        rw [abs_neg] at this
        simpa using this
  let X : E := (⟨x, hxS⟩ : S)
  refine ⟨X, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hsum (ε / 2) (by positivity)
  exact ⟨N, fun k hk ↦ by
    rw [dist_eq_norm, norm_def]; exact (hN k hk).2.trans_lt (half_lt_self hε)⟩

/-- The unit vectors. -/
def e (n : ℕ) : E :=
  (⟨Pi.single n 1, (hasSum_single n fun k hk ↦ by simp [hk]).summable⟩ : S)

lemma e_c (n k : ℕ) : (e n).c k = if k = n then 1 else 0 := by
  simp [e, E.c, Pi.single_apply]

lemma norm_e (n : ℕ) : ‖e n‖ = 1 := by
  rw [norm_def, tsum_eq_single n fun k hk ↦ by simp [e_c, hk]]
  simp [e_c]

lemma isVonNBounded_ball : Bornology.IsVonNBounded ℝ (Metric.ball (0 : E) 1) := by
  refine Metric.nhds_basis_ball.isVonNBounded_iff.mpr fun δ hδ ↦
    absorbs_iff_norm.mpr ⟨1 / δ ^ 2, fun c hc x hx ↦ ?_⟩
  rw [Real.norm_eq_abs, div_le_iff₀ (by positivity)] at hc
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  refine ⟨c⁻¹ • x, ?_, smul_inv_smul₀ hc0 x⟩
  rw [mem_ball_zero_iff] at hx ⊢
  have h1 : 1 ≤ √|c| * δ := by
    rw [← Real.sqrt_sq hδ.le, ← Real.sqrt_mul (abs_nonneg _)]
    exact Real.one_le_sqrt.mpr hc
  rw [norm_smul', abs_inv, Real.sqrt_inv, inv_mul_lt_iff₀ (by positivity)]
  nlinarith [Real.sqrt_nonneg |c|]

lemma not_locallyConvex : ¬ LocallyConvexSpace ℝ E := by
  intro hlc
  obtain ⟨U, ⟨hU0, hUc⟩, hU1⟩ :=
    (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp (Metric.ball_mem_nhds (0 : E) one_pos)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU0
  set t := (r / 2) ^ 2 with ht
  have ht0 : 0 < t := by positivity
  have hte : ∀ n, t • e n ∈ U := fun n ↦ hrU (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul', norm_e, mul_one, abs_of_pos ht0, ht,
      Real.sqrt_sq (by positivity)]
    linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNt : 1 ≤ N * t := by rw [div_lt_iff₀ ht0] at hN; linarith
  have hy : ∑ n ∈ Finset.range N, (1 / (N : ℝ)) • (t • e n) ∈ U :=
    hUc.sum_mem (fun _ _ ↦ by positivity) (by simp [hN0.ne'])
      fun n _ ↦ hte n
  have hyc : ∀ k, (∑ n ∈ Finset.range N, (1 / (N : ℝ)) • (t • e n)).c k =
      if k < N then t / N else 0 := by
    intro k
    show cL k (∑ n ∈ Finset.range N, (1 / (N : ℝ)) • (t • e n)) = _
    rw [map_sum]
    simp only [cL_apply]
    simp only [c_smul, e_c, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs <;> ring
  have hnorm : ‖∑ n ∈ Finset.range N, (1 / (N : ℝ)) • (t • e n)‖ = N * √(t / N) := by
    rw [norm_def, tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
      rw [hyc, if_neg (by simpa using hk)]
      simp]
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hyc, if_pos (Finset.mem_range.mp hk)]]
    simp [abs_of_pos (div_pos ht0 hN0)]
  have hlt := hU1 hy
  rw [Metric.mem_ball, dist_zero_right, hnorm] at hlt
  have hsq : (N * √(t / N)) ^ 2 = N * t := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  nlinarith [mul_nonneg hN0.le (Real.sqrt_nonneg (t / N))]

/-- Scottish Book Problem 15.1: negative answer, with Mazur's example `ℓ^{1/2}`. -/
theorem scottish_book_15_1 : type_of% _root_.ScottishBook15_1.scottish_book_15_1 :=
  ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 one_pos, isVonNBounded_ball⟩,
    not_locallyConvex⟩

example : type_of% scottish_book_15_1 = type_of% _root_.ScottishBook15_1.scottish_book_15_1 := rfl

/-- The literal form ("not normable"): a seminormed topology is locally convex. -/
theorem scottish_book_15_1.variants.not_normable :
    type_of% _root_.ScottishBook15_1.scottish_book_15_1.variants.not_normable := by
  obtain ⟨E, i1, i2, i3, i4, i5, i6, i7, hb, hlc⟩ := scottish_book_15_1
  exact ⟨E, i1, i2, i3, i4, i5, i6, i7, hb, fun ⟨_, hp⟩ ↦ hlc hp.toLocallyConvexSpace⟩

example : type_of% scottish_book_15_1.variants.not_normable =
    type_of% _root_.ScottishBook15_1.scottish_book_15_1.variants.not_normable := rfl

end Funktor.ScottishBook15_1
