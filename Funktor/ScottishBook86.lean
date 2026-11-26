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
import FormalConjectures.ScottishBook.«86»
import Funktor.P86.Walsh

/-!
# Scottish Book Problem 86: proof of the literal statement

Banach asks whether a uniformly bounded orthonormal sequence `(φₙ)` on `[0, 1]` can always be
completed to a complete orthonormal system *using functions with the same bound*. The statement
`ScottishBook86.scottish_book_86` keeps that literal reading (same bound `M`, infinite-dimensional
orthogonal complement), and in this reading the answer is negative by an elementary example; the
example below was found independently (we did not look for it in the literature). Kazarian's theorem
[Ka90] is stronger (in its `L^∞` form: the complement may contain no nonzero bounded function at
all, whatever the bound); it is proved separately in `Funktor.P86.Kazarian`
(`Funktor.ScottishBook86.scottish_book_86.variants.kazarian`).

The example. Put `b₀ = 9 / 16` and `M₀ = 4 / 3 = 1 / √b₀`. The functions `φ₀ n = M₀ · walsh b₀ n`
on `[0, b₀)`, zero on `[b₀, 1]`, form an orthonormal system bounded by `M₀`
(`ScottishBook86Walsh.integral_walsh_mul_walsh`), and it is complete in `L²[0, b₀)`: a function
orthogonal to all of it has zero integral over every dyadic cell of `[0, b₀]`
(`ScottishBook86Walsh.integral_cell_eq_zero`), hence vanishes almost everywhere on `(0, b₀)` by
Lebesgue's differentiation theorem. The orthogonal complement therefore consists of functions
living on `[b₀, 1]`; it is infinite-dimensional (indicators of disjoint intervals `I n`). A unit
vector `ψ` of the complement bounded by `M₀` would satisfy
`1 = ‖ψ‖² ≤ M₀² (1 - b₀) = (16 / 9) (7 / 16) = 7 / 9`, a contradiction, and a completion needs at
least one such vector.

*Reference:* [Ka90] K. S. Kazarian, *On a problem of S. Banach from the Scottish Book*, Proc. Amer.
Math. Soc. 110 (1990), 881–887.
-/

open MeasureTheory Set Filter ScottishBook86 ScottishBook86Walsh
open scoped Interval

namespace Funktor.ScottishBook86

/-- Length of the interval carrying the orthonormal system. -/
noncomputable def b₀ : ℝ := 9 / 16

/-- The common bound `4 / 3 = 1 / √b₀`. -/
noncomputable def M₀ : ℝ := 4 / 3

/-- The `n`-th function of the system: `(4 / 3) walsh b₀ n` on `[0, b₀)`, zero elsewhere. -/
noncomputable def F (n : ℕ) : ℝ → ℝ := (Ico 0 b₀).indicator fun x ↦ M₀ * walsh b₀ n x

theorem measurable_walsh (b : ℝ) (n : ℕ) : Measurable (walsh b n) := by
  unfold walsh
  split_ifs
  · exact measurable_const
  · have hc : Measurable (cell b (lvl n + 1)) := by
      unfold cell
      exact (measurable_const.mul measurable_id |>.div_const b).nat_floor
    exact (measurable_from_top (f := fun i : ℕ ↦ (wd (row n) i : ℝ))).comp hc

theorem measurable_F (n : ℕ) : Measurable (F n) :=
  (measurable_const.mul (measurable_walsh b₀ n)).indicator measurableSet_Ico

theorem abs_F_le (n : ℕ) (x : ℝ) : |F n x| ≤ M₀ := by
  unfold F
  by_cases hx : x ∈ Ico 0 b₀
  · rw [indicator_of_mem hx, abs_mul, abs_of_pos (by norm_num [M₀] : (0 : ℝ) < M₀)]
    exact mul_le_of_le_one_right (by norm_num [M₀]) (abs_walsh_le _ _ _)
  · rw [indicator_of_notMem hx, abs_zero]; norm_num [M₀]

instance : IsFiniteMeasure μ := by unfold μ; infer_instance

theorem memLp_F (n : ℕ) : MemLp (F n) 2 μ :=
  MemLp.of_bound (measurable_F n).aestronglyMeasurable M₀
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_F_le n x)

/-- The orthonormal system. -/
noncomputable def φ₀ (n : ℕ) : Lp ℝ 2 μ := (memLp_F n).toLp (F n)

/-- Integrals against `μ` of functions supported in `[0, b₀)`. -/
theorem integral_indicator_Ico (f : ℝ → ℝ) :
    ∫ x, (Ico 0 b₀).indicator f x ∂μ = ∫ x in (0 : ℝ)..b₀, f x := by
  have hb : (0 : ℝ) ≤ b₀ := by norm_num [b₀]
  unfold μ
  rw [setIntegral_indicator measurableSet_Ico,
    show Icc (0 : ℝ) 1 ∩ Ico 0 b₀ = Ico 0 b₀ from
      inter_eq_right.2 (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num [b₀]))),
    intervalIntegral.integral_of_le hb, integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

theorem inner_φ₀ (n : ℕ) (g : Lp ℝ 2 μ) :
    inner ℝ (φ₀ n) g = M₀ * ∫ x in (0 : ℝ)..b₀, walsh b₀ n x * g x := by
  rw [L2.inner_def]
  have : (fun x ↦ inner ℝ (φ₀ n x) (g x)) =ᵐ[μ] fun x ↦ (Ico 0 b₀).indicator
      (fun x ↦ M₀ * (walsh b₀ n x * g x)) x := by
    filter_upwards [(memLp_F n).coeFn_toLp] with x hx
    rw [φ₀, hx, F, real_inner_eq_re_inner, RCLike.inner_apply]
    by_cases hx : x ∈ Ico 0 b₀
    · simp [indicator_of_mem hx]; ring
    · simp [indicator_of_notMem hx]
  rw [integral_congr_ae this, integral_indicator_Ico, intervalIntegral.integral_const_mul]

theorem orthonormal_φ₀ : Orthonormal ℝ φ₀ := by
  classical
  rw [orthonormal_iff_ite]
  intro m n
  have hb : (0 : ℝ) < b₀ := by norm_num [b₀]
  rw [inner_φ₀]
  have : ∫ x in (0 : ℝ)..b₀, walsh b₀ m x * φ₀ n x =
      ∫ x in (0 : ℝ)..b₀, walsh b₀ m x * (M₀ * walsh b₀ n x) := by
    refine intervalIntegral.integral_congr_ae ?_
    have h1 : ∀ᵐ x ∂μ, φ₀ n x = F n x := (memLp_F n).coeFn_toLp
    have h2 : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc (0 : ℝ) 1 → φ₀ n x = F n x :=
      (ae_restrict_iff' measurableSet_Icc).1 h1
    have h3 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ b₀ := by simp [ae_iff, measure_singleton]
    filter_upwards [h2, h3] with x hx hxb hmem
    rw [Set.uIoc_of_le hb.le] at hmem
    have hI : x ∈ Ico 0 b₀ := ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hxb⟩
    rw [hx ⟨hI.1, hI.2.le.trans (by norm_num [b₀])⟩, F, indicator_of_mem hI]
  rw [this]
  simp_rw [mul_left_comm _ M₀]
  rw [intervalIntegral.integral_const_mul, integral_walsh_mul_walsh hb]
  split_ifs <;> norm_num [M₀, b₀]

theorem boundedBy_φ₀ (n : ℕ) : BoundedBy M₀ (φ₀ n) := by
  filter_upwards [(memLp_F n).coeFn_toLp] with x hx
  rw [φ₀, hx]
  exact abs_F_le n x

/-- A vector orthogonal to the whole system vanishes almost everywhere on `(0, b₀)`. -/
theorem ae_eq_zero_of_orthogonal (g : Lp ℝ 2 μ) (hg : ∀ n, inner ℝ (φ₀ n) g = 0) :
    ∀ᵐ x ∂μ, x ∈ Ioo 0 b₀ → g x = 0 := by
  have hb : (0 : ℝ) < b₀ := by norm_num [b₀]
  have hint : Integrable g μ := (Lp.memLp g).integrable (by norm_num)
  have hgi : IntervalIntegrable g volume 0 b₀ := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hb.le]
    have h01 : IntegrableOn g (Icc 0 1) volume := hint
    exact h01.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num [b₀])))
  have h : ∀ n, ∫ x in (0 : ℝ)..b₀, walsh b₀ n x * g x = 0 := by
    intro n
    have := hg n
    rw [inner_φ₀] at this
    exact (mul_eq_zero.1 this).resolve_left (by norm_num [M₀])
  exact ae_restrict_of_ae (intervalIntegral.ae_eq_zero_of_integral_dyadic_eq_zero hb hgi (integral_cell_eq_zero hb hgi h))

/-- A vector orthogonal to the system and bounded by `M₀` has norm at most `√(7 / 9)`. -/
theorem norm_sq_le (g : Lp ℝ 2 μ) (hg : ∀ n, inner ℝ (φ₀ n) g = 0) (hM : BoundedBy M₀ g) :
    ‖g‖ ^ 2 ≤ 7 / 9 := by
  have h0 := ae_eq_zero_of_orthogonal g hg
  have hmem : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hne : ∀ᵐ x ∂μ, x ≠ 0 := ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  have hle : (fun x ↦ g x * g x) ≤ᵐ[μ] (Icc b₀ 1).indicator fun _ ↦ M₀ ^ 2 := by
    filter_upwards [h0, hmem, hne, hM] with x hx0 hx01 hxne hxM
    by_cases hxb : x < b₀
    · rw [hx0 ⟨lt_of_le_of_ne hx01.1 (Ne.symm hxne), hxb⟩, mul_zero]
      exact indicator_nonneg (fun _ _ ↦ by positivity) x
    · rw [indicator_of_mem (show x ∈ Icc b₀ 1 from ⟨not_lt.1 hxb, hx01.2⟩)]
      rw [abs_le] at hxM
      nlinarith
  have hint : Integrable ((Icc b₀ 1).indicator fun _ ↦ M₀ ^ 2) μ :=
    (integrable_const _).indicator measurableSet_Icc
  have key := integral_mono_of_nonneg (Eventually.of_forall fun x ↦ mul_self_nonneg (g x)) hint hle
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul] at key
  have hvol : μ.real (Icc b₀ 1) = 7 / 16 := by
    rw [measureReal_def, μ, Measure.restrict_apply measurableSet_Icc,
      show Icc b₀ 1 ∩ Icc (0 : ℝ) 1 = Icc b₀ 1 from
        inter_eq_left.2 (Icc_subset_Icc (by norm_num [b₀]) le_rfl), Real.volume_Icc]
    rw [ENNReal.toReal_ofReal (by norm_num [b₀])]
    norm_num [b₀]
  rw [hvol] at key
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have : (fun x ↦ inner ℝ (g x) (g x)) = fun x ↦ g x * g x := by
    ext x; rw [real_inner_eq_re_inner, RCLike.inner_apply]; simp
  rw [this]
  refine key.trans (le_of_eq ?_)
  norm_num [M₀]

/-- Disjoint intervals in `(b₀, 1)`. -/
noncomputable def I (n : ℕ) : Set ℝ := Ioo (1 - 1 / 2 ^ (n + 2)) (1 - 1 / 2 ^ (n + 3))

theorem measurableSet_I (n : ℕ) : MeasurableSet (I n) := measurableSet_Ioo

theorem I_subset (n : ℕ) : I n ⊆ Ioo b₀ 1 := by
  intro x hx
  simp only [I, mem_Ioo] at hx
  show b₀ < x ∧ x < 1
  have h1 : (1 : ℝ) / 2 ^ (n + 2) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ 2 ^ (n + 2) := by
      rw [pow_add]; norm_num
      exact one_le_pow₀ (by norm_num)
    linarith
  have h2 : (0 : ℝ) < 1 / 2 ^ (n + 3) := by positivity
  exact ⟨by norm_num [b₀]; linarith [hx.1], by linarith [hx.2]⟩

theorem disjoint_I {m n : ℕ} (h : m < n) : Disjoint (I m) (I n) := by
  rw [Set.disjoint_left]
  intro x hm hn
  have : (1 : ℝ) / 2 ^ (n + 2) ≤ 1 / 2 ^ (m + 3) :=
    one_div_pow_le_one_div_pow_of_le (by norm_num) (by omega)
  linarith [hm.2, hn.1]

theorem volume_I (n : ℕ) : μ.real (I n) = 1 / 2 ^ (n + 3) := by
  rw [measureReal_def, μ, Measure.restrict_apply (measurableSet_I n),
    inter_eq_left.2 ((I_subset n).trans (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc (by norm_num [b₀]) le_rfl))), I, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by
      have : (1 : ℝ) / 2 ^ (n + 3) ≤ 1 / 2 ^ (n + 2) :=
        one_div_pow_le_one_div_pow_of_le (by norm_num) (by omega)
      linarith)]
  rw [pow_succ]; ring

/-- The indicator of `I n` in `L²`. -/
noncomputable def u (n : ℕ) : Lp ℝ 2 μ :=
  indicatorConstLp 2 (measurableSet_I n) (measure_ne_top μ (I n)) (1 : ℝ)

theorem inner_u (n : ℕ) (f : Lp ℝ 2 μ) : inner ℝ (u n) f = ∫ x in I n, f x ∂μ :=
  L2.inner_indicatorConstLp_one _ _ f

theorem inner_u_φ₀ (n m : ℕ) : inner ℝ (u n) (φ₀ m) = 0 := by
  rw [inner_u]
  have : (fun x ↦ φ₀ m x) =ᵐ[μ.restrict (I n)] fun _ ↦ 0 := by
    have h1 : ∀ᵐ x ∂μ, φ₀ m x = F m x := (memLp_F m).coeFn_toLp
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem (measurableSet_I n)] with x hx hxI
    rw [hx, F, indicator_of_notMem]
    exact fun h ↦ absurd (I_subset n hxI).1 (not_lt.2 h.2.le)
  rw [integral_congr_ae this, integral_zero]

theorem inner_u_u (m n : ℕ) : inner ℝ (u m) (u n) = if m = n then 1 / 2 ^ (n + 3) else 0 := by
  rw [inner_u]
  have : (fun x ↦ u n x) =ᵐ[μ.restrict (I m)] (I n).indicator fun _ ↦ (1 : ℝ) :=
    ae_restrict_of_ae (indicatorConstLp_coeFn)
  rw [integral_congr_ae this, integral_indicator_const _ (measurableSet_I n), smul_eq_mul, mul_one,
    measureReal_def, Measure.restrict_apply (measurableSet_I n)]
  split_ifs with h
  · subst h; rw [inter_self, ← measureReal_def, volume_I]
  · rcases lt_or_gt_of_ne h with h | h
    · rw [(disjoint_I h).symm.inter_eq]; simp
    · rw [(disjoint_I h).inter_eq]; simp

theorem u_mem (n : ℕ) : u n ∈ (Submodule.span ℝ (range φ₀))ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨m, rfl⟩ := hx; exact inner_u_φ₀ n m
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]

theorem not_finiteDimensional :
    ¬ FiniteDimensional ℝ (Submodule.span ℝ (range φ₀))ᗮ := by
  intro hfin
  set K := (Submodule.span ℝ (range φ₀))ᗮ
  let v : ℕ → K := fun n ↦ ⟨u n, u_mem n⟩
  have hli : LinearIndependent ℝ v := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun n hn ↦ ?_) (fun m n hmn ↦ ?_)
    · have := inner_u_u n n
      rw [if_pos rfl] at this
      have h0 : u n = 0 := congrArg Subtype.val hn
      rw [h0, inner_zero_left] at this
      exact absurd this.symm (by positivity)
    · show inner ℝ (u m) (u n) = 0
      rw [inner_u_u, if_neg hmn]
  exact Module.Finite.not_linearIndependent_of_infinite v hli

/-- **Scottish Book Problem 86**, literal reading: the answer is negative. -/
theorem scottish_book_86 :
    ¬ ∀ (φ : ℕ → Lp ℝ 2 μ) (M : ℝ), Orthonormal ℝ φ → (∀ n, BoundedBy M (φ n)) →
      ¬ FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ))ᗮ →
      ∃ (ι : Type) (ψ : ι → Lp ℝ 2 μ), (∀ i, BoundedBy M (ψ i)) ∧
        Orthonormal ℝ (Sum.elim φ ψ) ∧
        (Submodule.span ℝ (Set.range (Sum.elim φ ψ))).topologicalClosure = ⊤ := by
  intro H
  obtain ⟨ι, ψ, hψ, hon, htop⟩ :=
    H φ₀ M₀ orthonormal_φ₀ boundedBy_φ₀ not_finiteDimensional
  -- the completion is not empty: `u 0` is orthogonal to the system and non-zero
  obtain ⟨i, -⟩ : ∃ i, inner ℝ (ψ i) (u 0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hmem : u 0 ∈ (Submodule.span ℝ (Set.range (Sum.elim φ₀ ψ)))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨s, rfl⟩ := hx
        rcases s with n | j
        · rw [Sum.elim_inl, real_inner_comm]; exact inner_u_φ₀ 0 n
        · rw [Sum.elim_inr]; exact hcon j
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
    rw [Submodule.topologicalClosure_eq_top_iff] at htop
    rw [htop, Submodule.mem_bot] at hmem
    have := inner_u_u 0 0
    rw [if_pos rfl, hmem, inner_zero_left] at this
    exact absurd this.symm (by positivity)
  -- a unit vector orthogonal to the system and bounded by `M₀` cannot exist
  have horth : ∀ n, inner ℝ (φ₀ n) (ψ i) = 0 := fun n ↦
    hon.2 (i := Sum.inl n) (j := Sum.inr i) Sum.inl_ne_inr
  have hnorm : ‖ψ i‖ = 1 := hon.1 (Sum.inr i)
  have := norm_sq_le (ψ i) horth (hψ i)
  rw [hnorm] at this
  norm_num at this

example : type_of% scottish_book_86 = type_of% _root_.ScottishBook86.scottish_book_86 := rfl

end Funktor.ScottishBook86
