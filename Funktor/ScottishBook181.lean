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
import FormalConjectures.ScottishBook.«181»

/-!
# Scottish Book Problem 181: a positive analytic partition of unity by translates

Proof of `ScottishBook181.scottish_book_181` with `f(x) = φ(x) - φ(x + 1)`, `φ(x) = 1/(1 + eˣ)`.
`φ` decreases from `1` to `0`, so `f > 0`, and `Σ_{n ∈ ℤ} f(x + n)` telescopes: the sum over `n ≥ 0`
is `φ(x)` and the sum over `n < 0` is `1 - φ(x)`. The variant `gaussian` is proved numerically:
`1 + 2e⁻¹ + 2e⁻⁴ + 2e⁻⁹ > 1.7725 > √π`. The variant `not_unique`: `f(· + 1/2)` is another
solution (otherwise `f` would be constant on `ℤ/2`, but `f → 0`). The variant `mazur`: the periodic
sum `F(x) = Σₙ g(x + n)` is continuous on `[-1, 1]` by the Weierstrass M-test (majorant
`u n + u (n - 1)`) and `1`-periodic, hence continuous; then `Σₙ (g / F)(x + n) = F(x) / F(x) = 1`.
-/

namespace Funktor.ScottishBook181

open Filter Topology Real

/-- `φ(x) = 1/(1 + eˣ)`. -/
noncomputable def φ (x : ℝ) : ℝ := 1 / (1 + exp x)

lemma φ_strictAnti : StrictAnti φ := by
  intro a b hab
  unfold φ
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith [exp_lt_exp.2 hab]

lemma tendsto_φ_atTop : Tendsto φ atTop (𝓝 0) := by
  have : Tendsto (fun x ↦ 1 + exp x) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_exp_atTop
  refine this.inv_tendsto_atTop.congr fun x ↦ ?_
  simp [φ]

lemma tendsto_φ_atBot : Tendsto φ atBot (𝓝 1) := by
  unfold φ; simpa using (tendsto_exp_atBot.const_add 1).inv₀ (by norm_num)

/-- The example. -/
noncomputable def f (x : ℝ) : ℝ := φ x - φ (x + 1)

lemma f_pos (x : ℝ) : 0 < f x := sub_pos.2 (φ_strictAnti (by linarith))

lemma f_analytic : AnalyticOnNhd ℝ f Set.univ := by
  intro x _
  unfold f φ
  fun_prop (disch := positivity)

lemma sum_nat (x : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, f (x + i) = φ x - φ (x + N) := by
  have h := Finset.sum_range_sub' (fun i : ℕ ↦ φ (x + i)) N
  simp only [Nat.cast_zero, add_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [f, Nat.cast_succ, add_assoc]

lemma sum_neg (x : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, f (x - (i + 1)) = φ (x - N) - φ x := by
  have h := Finset.sum_range_sub (fun i : ℕ ↦ φ (x - i)) N
  simp only [Nat.cast_zero, sub_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [f, Nat.cast_succ]
  congr 2
  ring

lemma hasSum_nat (x : ℝ) : HasSum (fun n : ℕ ↦ f (x + n)) (φ x) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ (f_pos _).le)]
  have h : Tendsto (fun N : ℕ ↦ φ (x + N)) atTop (𝓝 0) :=
    tendsto_φ_atTop.comp (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop)
  have h2 := (tendsto_const_nhds (x := φ x)).sub h
  rw [sub_zero] at h2
  exact h2.congr fun N ↦ (sum_nat x N).symm

lemma hasSum_neg (x : ℝ) : HasSum (fun n : ℕ ↦ f (x - (n + 1))) (1 - φ x) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ (f_pos _).le)]
  have hdiv : Tendsto (fun N : ℕ ↦ x - (N : ℝ)) atTop atBot :=
    tendsto_atBot_add_const_left _ x (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      |>.congr fun N ↦ by simp [sub_eq_add_neg]
  exact ((tendsto_φ_atBot.comp hdiv).sub tendsto_const_nhds).congr fun N ↦ (sum_neg x N).symm

lemma cast_neg_succ (x : ℝ) (n : ℕ) : x + (((-((n : ℤ) + 1)) : ℤ) : ℝ) = x - (n + 1) := by
  push_cast; ring

lemma hasSum_f (x : ℝ) : HasSum (fun n : ℤ ↦ f (x + n)) 1 := by
  have h1 : HasSum (fun n : ℕ ↦ (fun n : ℤ ↦ f (x + n)) n) (φ x) := by
    simpa only [Int.cast_natCast] using hasSum_nat x
  have h2 : HasSum (fun n : ℕ ↦ (fun n : ℤ ↦ f (x + n)) (-(n + 1))) (1 - φ x) := by
    have e : (fun n : ℕ ↦ (fun n : ℤ ↦ f (x + n)) (-(n + 1))) = fun n : ℕ ↦ f (x - (n + 1)) :=
      funext fun n ↦ congrArg f (cast_neg_succ x n)
    rw [e]
    exact hasSum_neg x
  have h3 : HasSum (fun n : ℤ ↦ f (x + n)) (φ x + (1 - φ x)) :=
    HasSum.of_nat_of_neg_add_one h1 h2
  rwa [add_sub_cancel] at h3

/-- Scottish Book Problem 181 (Steinhaus): a positive analytic solution. -/
theorem scottish_book_181 :
    ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f Set.univ ∧ (∀ x, 0 < f x) ∧
      ∀ x, HasSum (fun n : ℤ ↦ f (x + n)) 1 :=
  ⟨f, f_analytic, f_pos, hasSum_f⟩

lemma sqrt_pi_lt : Real.sqrt π < 1.7725 := by
  rw [Real.sqrt_lt' (by norm_num)]
  have := Real.pi_lt_d4
  norm_num at this ⊢
  linarith

lemma exp_neg_nat (k : ℕ) : Real.exp (-(k : ℝ)) = (Real.exp 1 ^ k)⁻¹ := by
  rw [Real.exp_one_pow, Real.exp_neg]

lemma sum_lower : (1.7725 : ℝ) < 1 + 2 * Real.exp (-1) + 2 * Real.exp (-4) + 2 * Real.exp (-9) := by
  have h1 := exp_neg_nat 1
  have h4 := exp_neg_nat 4
  have h9 := exp_neg_nat 9
  push_cast at h1 h4 h9
  rw [h1, h4, h9]
  set a := Real.exp 1
  have ha : a < 2.7182818286 := Real.exp_one_lt_d9
  have ha0 : 0 < a := Real.exp_pos 1
  have i1 : (2.7182818286 : ℝ)⁻¹ < (a ^ 1)⁻¹ := by
    rw [pow_one]; exact inv_strictAnti₀ ha0 ha
  have i4 : ((2.7182818286 : ℝ) ^ 4)⁻¹ < (a ^ 4)⁻¹ :=
    inv_strictAnti₀ (by positivity) (pow_lt_pow_left₀ ha ha0.le (by norm_num))
  have i9 : ((2.7182818286 : ℝ) ^ 9)⁻¹ < (a ^ 9)⁻¹ :=
    inv_strictAnti₀ (by positivity) (pow_lt_pow_left₀ ha ha0.le (by norm_num))
  have hnum : (1.7725 : ℝ) < 1 + 2 * (2.7182818286 : ℝ)⁻¹ + 2 * ((2.7182818286 : ℝ) ^ 4)⁻¹ +
      2 * ((2.7182818286 : ℝ) ^ 9)⁻¹ := by norm_num
  linarith

/-- Scottish Book Problem 181, Steinhaus's addendum: the Gaussian `(1/√π) e^{-x²}` does not work
(at `x = 0` the terms with `|n| ≤ 3` already sum to more than `1`). -/
theorem scottish_book_181.variants.gaussian :
    ¬ ∀ x : ℝ, HasSum (fun n : ℤ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-(x + n) ^ 2)) 1 := by
  intro H
  have h0 := H 0
  have hle := sum_le_hasSum ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ)
    (fun n _ ↦ by positivity) h0
  have hsum : ∑ n ∈ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ),
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-(0 + (n : ℝ)) ^ 2) =
      (Real.sqrt Real.pi)⁻¹ * (1 + 2 * Real.exp (-1) + 2 * Real.exp (-4) + 2 * Real.exp (-9)) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    push_cast
    norm_num
    ring
  rw [hsum] at hle
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have := sqrt_pi_lt
  have := sum_lower
  rw [inv_mul_le_iff₀ hs, mul_one] at hle
  linarith

lemma tendsto_f : Tendsto f atTop (𝓝 0) := by
  have h :=
    tendsto_φ_atTop.sub (tendsto_φ_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))
  unfold f; simpa using h

/-- Scottish Book Problem 181: the solutions are not unique. -/
theorem scottish_book_181.variants.not_unique :
    ∃ f₁ f₂ : ℝ → ℝ, f₁ ≠ f₂ ∧ (AnalyticOnNhd ℝ f₁ Set.univ ∧ (∀ x, 0 < f₁ x) ∧
      ∀ x, HasSum (fun n : ℤ ↦ f₁ (x + n)) 1) ∧ (AnalyticOnNhd ℝ f₂ Set.univ ∧
      (∀ x, 0 < f₂ x) ∧ ∀ x, HasSum (fun n : ℤ ↦ f₂ (x + n)) 1) := by
  refine ⟨f, fun x ↦ f (x + 1 / 2), fun h ↦ ?_, ⟨f_analytic, f_pos, hasSum_f⟩,
    fun x _ ↦ (f_analytic _ trivial).comp_of_eq (by fun_prop) rfl, fun x ↦ f_pos _,
    fun x ↦ by simpa [add_right_comm] using hasSum_f (x + 1 / 2)⟩
  have hper : ∀ x, f (x + 1 / 2) = f x := fun x ↦ (congrFun h x).symm
  have hn : ∀ n : ℕ, f (n / 2) = f 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [← ih, ← hper (n / 2)]; congr 1; push_cast; ring
  have ht : Tendsto (fun n : ℕ ↦ f (n / 2)) atTop (𝓝 0) :=
    tendsto_f.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  simp only [hn] at ht
  exact (f_pos 0).ne' (tendsto_nhds_unique tendsto_const_nhds ht)

/- ### Mazur's construction -/

lemma tsum_add_int (g : ℝ → ℝ) (x : ℝ) (k : ℤ) :
    ∑' m : ℤ, g (x + k + m) = ∑' m : ℤ, g (x + m) := by
  rw [← (Equiv.addLeft k).tsum_eq (fun m : ℤ ↦ g (x + m))]
  congr 1; ext m; simp only [Equiv.coe_addLeft]; push_cast; ring_nf

lemma summable_of_dom {g : ℝ → ℝ} (hpos : ∀ x, 0 < g x) {u : ℤ → ℝ} (hu : Summable u)
    (hgu : ∀ n : ℤ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g (x + n) ≤ u n) (x : ℝ) :
    Summable fun n : ℤ ↦ g (x + n) := by
  have hs : Summable fun n : ℤ ↦ u (⌊x⌋ + n) := (Equiv.addLeft ⌊x⌋).summable_iff.2 hu
  refine hs.of_nonneg_of_le (fun n ↦ (hpos _).le) fun n ↦ ?_
  have h := hgu (⌊x⌋ + n) (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  rw [Int.fract] at h; push_cast at h; ring_nf at h ⊢; exact h

/-- Scottish Book Problem 181, Mazur's addendum with a summable majorant on `[0, 1]`. -/
theorem scottish_book_181.variants.mazur (g : ℝ → ℝ) (hg : Continuous g) (hpos : ∀ x, 0 < g x)
    (hdom : ∃ u : ℤ → ℝ, Summable u ∧ ∀ n : ℤ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g (x + n) ≤ u n) :
    Continuous (fun x ↦ g x / ∑' m : ℤ, g (x + m)) ∧ (∀ x, 0 < g x / ∑' m : ℤ, g (x + m)) ∧
      ∀ x, HasSum (fun n : ℤ ↦ g (x + n) / ∑' m : ℤ, g (x + n + m)) 1 := by
  obtain ⟨u, hu, hgu⟩ := hdom
  set F : ℝ → ℝ := fun x ↦ ∑' m : ℤ, g (x + m) with hF
  have hsum := summable_of_dom hpos hu hgu
  have hFpos : ∀ x, 0 < F x := fun x ↦ by
    have := (hsum x).le_tsum 0 (fun j _ ↦ (hpos _).le)
    simp only [Int.cast_zero, add_zero] at this
    exact (hpos x).trans_le this
  -- continuity on `[-1, 1]` by the M-test with majorant `u n + u (n - 1)`
  have hon : ContinuousOn F (Set.Icc (-1) 1) := by
    refine continuousOn_tsum (u := fun n ↦ u n + u (n - 1)) (fun n ↦ by fun_prop)
      (hu.add ((Equiv.subRight (1 : ℤ)).summable_iff.2 hu)) fun n x hx ↦ ?_
    have h0 : ∀ m, 0 ≤ u m := fun m ↦ (hpos _).le.trans (hgu m 0 ⟨le_rfl, zero_le_one⟩)
    rw [Real.norm_eq_abs, abs_of_pos (hpos _)]
    rcases le_total 0 x with h | h
    · linarith [hgu n x ⟨h, hx.2⟩, h0 (n - 1)]
    · have := hgu (n - 1) (x + 1) ⟨by linarith [hx.1], by linarith⟩
      push_cast at this
      have e : x + 1 + ((n : ℝ) - 1) = x + n := by ring
      rw [e] at this
      linarith [h0 n]
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    have hper : F = fun y ↦ F (y - ⌊x⌋) := by
      ext y; simp only [hF]; rw [← tsum_add_int g (y - ⌊x⌋) ⌊x⌋]; ring_nf
    rw [hper]
    have hx : x - ⌊x⌋ ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [Int.fract_nonneg x, Int.self_sub_floor x], by
        linarith [Int.fract_lt_one x, Int.self_sub_floor x]⟩
    exact ContinuousAt.comp (g := F) (f := fun y : ℝ ↦ y - ⌊x⌋) (x := x)
      (hon.continuousAt (Icc_mem_nhds hx.1 hx.2)) (by fun_prop)
  refine ⟨hg.div hcont fun x ↦ (hFpos x).ne', fun x ↦ div_pos (hpos x) (hFpos x), fun x ↦ ?_⟩
  have e : ∀ n : ℤ, ∑' m : ℤ, g (x + n + m) = F x := fun n ↦ tsum_add_int g x n
  simp only [e]
  have := (hsum x).hasSum.div_const (F x)
  rwa [div_self (hFpos x).ne'] at this

end Funktor.ScottishBook181
