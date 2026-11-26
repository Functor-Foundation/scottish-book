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
import FormalConjectures.ScottishBook.«89»

/-!
# Scottish Book Problem 89: weak convergence to a boundary point of a strictly convex body

Proof of `ScottishBook89.scottish_book_89` with our own counterexample in `ℓ²` (not Plichko's
construction, nor Kwapień's example from the 2015 commentary, both cited in the statement file). Let
`P x = x - (x 0) e₀`, `D` the diagonal operator `(D x)ₖ = xₖ / (k + 1)` and
`N x = max (|x 0|, ‖P x‖) + ‖D x‖`, an equivalent norm. Then `W = {N ≤ 2}` is a convex body; its
boundary lies in `{N = 2}` and contains no segment: if `N` equals `2` at the endpoints and the
midpoint of a segment, the triangle inequality for the Hilbert norm `‖D ·‖` is an equality at the
endpoints, so `D a` and `D b` lie on one ray; since `D` is injective, `b = r a` with `r ≥ 0`, and
`N a = N b = 2` forces `r = 1`. The points `x_n = (2 / N (e₀ + e_{n+1})) (e₀ + e_{n+1})` satisfy
`N x_n = 2`, so they lie in `W`, and tend weakly to `e₀`, a boundary point, since
`‖D e_{n+1}‖ → 0`; but their `(n + 1)`-st coordinates stay `≥ 2 / 3`.
-/

open ScottishBook89

namespace Funktor.ScottishBook89

open Filter Topology Set

-- ### Unit vectors and the operators `P`, `D`

/-- The unit vector `e k`. -/
noncomputable def e (k : ℕ) : L2 := lp.single 2 k (1 : ℝ)

lemma e_apply (k j : ℕ) : e k j = if j = k then 1 else 0 := by
  simp [e, lp.single_apply, Pi.single_apply]

lemma norm_e (k : ℕ) : ‖e k‖ = 1 := by
  rw [e, lp.norm_single (by norm_num)]
  simp

lemma abs_apply_le (x : L2) (k : ℕ) : |x k| ≤ ‖x‖ := by
  simpa using lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x k

lemma continuous_apply_zero : Continuous fun x : L2 ↦ x 0 :=
  (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).continuous

/-- The diagonal map `(D x)ₖ = xₖ / (k + 1)`. -/
noncomputable def Dfun (x : L2) : L2 :=
  ⟨fun k ↦ x k / (k + 1), Memℓp.mono' (lp.memℓp x) fun k ↦ by
    rw [norm_div]
    refine div_le_self (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]⟩

lemma Dfun_apply (x : L2) (k : ℕ) : Dfun x k = x k / (k + 1) := rfl

/-- The diagonal operator. -/
noncomputable def D : L2 →L[ℝ] L2 :=
  LinearMap.mkContinuous
    { toFun := Dfun
      map_add' := fun x y ↦ lp.ext (funext fun k ↦ by
        simp only [Dfun_apply, lp.coeFn_add, Pi.add_apply, add_div])
      map_smul' := fun c x ↦ lp.ext (funext fun k ↦ by
        simp only [Dfun_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_div_assoc]) }
    1 fun x ↦ by
      rw [one_mul]
      refine lp.norm_mono (by norm_num) fun k ↦ ?_
      change ‖x k / (k + 1)‖ ≤ ‖x k‖
      rw [norm_div]
      refine div_le_self (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

lemma D_apply (x : L2) (k : ℕ) : D x k = x k / (k + 1) := rfl

lemma norm_D_le (x : L2) : ‖D x‖ ≤ ‖x‖ := by
  simpa using D.le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) x

lemma D_injective : Function.Injective D :=
  (injective_iff_map_eq_zero D).2 fun x h ↦ lp.ext (funext fun k ↦ by
    have := congrArg (fun y : L2 ↦ y k) h
    simp only [D_apply, lp.coeFn_zero, Pi.zero_apply, div_eq_zero_iff] at this
    rcases this with h1 | h1
    · simpa using h1
    · exact absurd h1 (by positivity))

lemma D_e (k : ℕ) : D (e k) = (1 / (k + 1) : ℝ) • e k :=
  lp.ext (funext fun j ↦ by
    simp only [D_apply, e_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · subst h; ring
    · simp)

/-- `P x = x - x₀ e₀`. -/
noncomputable def P (x : L2) : L2 := x - x 0 • e 0

lemma P_add (x y : L2) : P (x + y) = P x + P y := by
  simp only [P, lp.coeFn_add, Pi.add_apply, add_smul]
  abel

lemma P_smul (t : ℝ) (x : L2) : P (t • x) = t • P x := by
  simp only [P, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_sub, mul_smul]

lemma continuous_P : Continuous P :=
  continuous_id.sub (continuous_apply_zero.smul continuous_const)

-- ### The function `N`

/-- The gauge of the body. -/
noncomputable def N (x : L2) : ℝ := max |x 0| ‖P x‖ + ‖D x‖

lemma continuous_N : Continuous N :=
  ((continuous_abs.comp continuous_apply_zero).max (continuous_norm.comp continuous_P)).add
    (continuous_norm.comp D.continuous)

lemma N_add_le (x y : L2) : N (x + y) ≤ N x + N y := by
  unfold N
  rw [P_add, map_add, lp.coeFn_add, Pi.add_apply]
  have h1 : max |x 0 + y 0| ‖P x + P y‖ ≤ max |x 0| ‖P x‖ + max |y 0| ‖P y‖ :=
    max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  linarith [norm_add_le (D x) (D y)]

lemma N_smul (t : ℝ) (x : L2) : N (t • x) = |t| * N x := by
  unfold N
  rw [P_smul, map_smul, norm_smul, norm_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
    Real.norm_eq_abs, ← mul_max_of_nonneg _ _ (abs_nonneg t)]
  ring

lemma N_zero : N 0 = 0 := by simpa using N_smul 0 0

lemma norm_le_N (x : L2) : ‖x‖ ≤ 2 * N x := by
  have hx : x = P x + x 0 • e 0 := by simp [P]
  have h1 : ‖x‖ ≤ ‖P x‖ + |x 0| := by
    calc ‖x‖ = ‖P x + x 0 • e 0‖ := by rw [← hx]
      _ ≤ ‖P x‖ + ‖x 0 • e 0‖ := norm_add_le _ _
      _ = ‖P x‖ + |x 0| := by rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]
  unfold N
  linarith [le_max_left |x 0| ‖P x‖, le_max_right |x 0| ‖P x‖, norm_nonneg (D x)]

-- ### The body

/-- The body `{N ≤ 2}`. -/
def W : Set L2 := {x | N x ≤ 2}

lemma frontier_W {x : L2} (hx : x ∈ frontier W) : N x = 2 := by
  have h1 : N x ≤ 2 := (isClosed_le continuous_N continuous_const).frontier_subset hx
  have h2 : ¬ N x < 2 := fun h ↦ hx.2 (interior_maximal (fun y hy ↦ le_of_lt hy)
    (isOpen_lt continuous_N continuous_const) h)
  linarith [not_lt.mp h2]

lemma e0_mem_frontier : e 0 ∈ frontier W := by
  have hN : N (e 0) = 2 := by
    have hP : P (e 0) = 0 := by simp [P, e_apply]
    simp only [N, hP, norm_zero, e_apply, ↓reduceIte, abs_one, D_e, norm_smul, norm_e]
    norm_num
  refine ⟨subset_closure (show N (e 0) ≤ 2 by rw [hN]), fun hint ↦ ?_⟩
  have ht : Tendsto (fun t : ℝ ↦ t • e 0) (𝓝[>] 1) (𝓝 (e 0)) := by
    have : Tendsto (fun t : ℝ ↦ t • e 0) (𝓝 1) (𝓝 ((1 : ℝ) • e 0)) :=
      (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, htW, ht1⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.mp hint)).and
    self_mem_nhdsWithin).exists
  have ht1' : 1 < t := ht1
  have : N (t • e 0) = t * 2 := by rw [N_smul, hN, abs_of_pos (by linarith)]
  have hle : N (t • e 0) ≤ 2 := htW
  linarith

lemma isStrictlyConvexBody_W : IsStrictlyConvexBody W := by
  refine ⟨?_, isClosed_le continuous_N continuous_const, ?_, ⟨0, ?_⟩, ?_⟩
  · intro x hx y hy a b ha hb hab
    change N (a • x + b • y) ≤ 2
    calc N (a • x + b • y) ≤ N (a • x) + N (b • y) := N_add_le _ _
      _ = a * N x + b * N y := by rw [N_smul, N_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 2 + b * 2 := by
          have : N x ≤ 2 := hx
          have : N y ≤ 2 := hy
          nlinarith
      _ = 2 := by rw [← add_mul, hab, one_mul]
  · refine (Metric.isBounded_closedBall (x := (0 : L2)) (r := 4)).subset fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have : N x ≤ 2 := hx
    linarith [norm_le_N x]
  · exact interior_maximal (fun y hy ↦ le_of_lt hy) (isOpen_lt continuous_N continuous_const)
      (show N 0 < 2 by rw [N_zero]; norm_num)
  · intro a ha b hb hab hseg
    have hNa := frontier_W ha
    have hNb := frontier_W hb
    have hm : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ segment ℝ a b :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hNm := frontier_W (hseg hm)
    have hsum : N (a + b) = 4 := by
      have : a + b = (2 : ℝ) • ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by
        rw [smul_add, smul_smul, smul_smul]
        norm_num
      rw [this, N_smul, hNm]
      norm_num
    have hD : ‖D a + D b‖ = ‖D a‖ + ‖D b‖ := by
      have h1 : max |(a + b) 0| ‖P (a + b)‖ ≤ max |a 0| ‖P a‖ + max |b 0| ‖P b‖ := by
        rw [P_add, lp.coeFn_add, Pi.add_apply]
        exact max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
          ((norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
      have h2 := norm_add_le (D a) (D b)
      unfold N at hsum hNa hNb
      rw [map_add] at hsum
      linarith
    have hDa : D a ≠ 0 := fun h ↦ by
      rw [D_injective (h.trans (map_zero D).symm), N_zero] at hNa
      norm_num at hNa
    have hDb : D b ≠ 0 := fun h ↦ by
      rw [D_injective (h.trans (map_zero D).symm), N_zero] at hNb
      norm_num at hNb
    obtain ⟨r, hr, hrab⟩ := (sameRay_iff_norm_add.mpr hD).exists_pos_left hDa hDb
    have hb' : b = r • a := by
      have : D (r • a - b) = 0 := by rw [map_sub, map_smul, hrab, sub_self]
      exact (sub_eq_zero.mp (D_injective (this.trans (map_zero D).symm))).symm
    have hr1 : r = 1 := by
      have := N_smul r a
      rw [← hb', hNa, hNb, abs_of_pos hr] at this
      linarith
    exact hab (by rw [hb', hr1, one_smul])

-- ### The sequence

/-- `e₀ + e_{n+1}`. -/
noncomputable def y (n : ℕ) : L2 := e 0 + e (n + 1)

lemma N_y (n : ℕ) : N (y n) = 1 + ‖e 0 + (1 / (n + 2) : ℝ) • e (n + 1)‖ := by
  have hP : P (y n) = e (n + 1) := by
    simp [P, y, e_apply]
  have h0 : y n 0 = 1 := by simp [y, e_apply]
  have hD : D (y n) = e 0 + (1 / (n + 2) : ℝ) • e (n + 1) := by
    rw [y, map_add, D_e, D_e]
    congr 1
    · simp
    · congr 1
      push_cast
      ring
  rw [N, hP, h0, hD, norm_e, abs_one, max_self]

lemma one_le_N_y (n : ℕ) : 1 ≤ N (y n) := by
  rw [N_y]
  linarith [norm_nonneg (e 0 + (1 / (n + 2) : ℝ) • e (n + 1))]

lemma N_y_le (n : ℕ) : N (y n) ≤ 3 := by
  rw [N_y]
  have := norm_add_le (e 0) ((1 / (n + 2) : ℝ) • e (n + 1))
  rw [norm_smul, norm_e, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
  have : (1 / (n + 2) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  linarith

lemma tendsto_N_y : Tendsto (fun n ↦ N (y n)) atTop (𝓝 2) := by
  simp_rw [N_y]
  have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) this
    gcongr
    linarith
  have h2 : Tendsto (fun n : ℕ ↦ e 0 + (1 / ((n : ℝ) + 2) : ℝ) • e (n + 1)) atTop (𝓝 (e 0)) := by
    have : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2) : ℝ) • e (n + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [norm_smul, norm_e] using h1.norm
    simpa using tendsto_const_nhds.add this
  have := (h2.norm).const_add 1
  rw [norm_e] at this
  norm_num at this ⊢
  exact this

/-- The coordinates of a functional on the unit vectors tend to `0`. -/
lemma tendsto_apply_e (f : StrongDual ℝ L2) : Tendsto (fun n ↦ f (e (n + 1))) atTop (𝓝 0) := by
  obtain ⟨u, hu⟩ : ∃ u, u = (InnerProductSpace.toDual ℝ L2).symm f := ⟨_, rfl⟩
  have hfe : ∀ k, f (e k) = u k := fun k ↦ by
    rw [← InnerProductSpace.toDual_symm_apply, ← hu, e, lp.inner_single_right]
    simp
  simp_rw [hfe]
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hs := ((lp.memℓp u).summable hp).tendsto_atTop_zero
  have h1 : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hs
    simp only [Real.sqrt_zero] at this
    refine this.congr fun k ↦ ?_
    simp [Function.comp, Real.sqrt_sq_eq_abs]
  exact (tendsto_zero_iff_norm_tendsto_zero.mpr h1).comp (tendsto_add_atTop_nat 1)

theorem scottish_book_89 : type_of% ScottishBook89.scottish_book_89 := by
  intro h
  set x : ℕ → L2 := fun n ↦ (2 / N (y n)) • y n with hx
  have hpos : ∀ n, 0 < N (y n) := fun n ↦ lt_of_lt_of_le one_pos (one_le_N_y n)
  have hxW : ∀ n, x n ∈ W := fun n ↦ by
    change N ((2 / N (y n)) • y n) ≤ 2
    rw [N_smul, abs_of_pos (div_pos two_pos (hpos n)), div_mul_cancel₀ _ (hpos n).ne']
  have hweak : ∀ f : StrongDual ℝ L2, Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f (e 0))) := by
    intro f
    have hc : Tendsto (fun n ↦ 2 / N (y n)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (2 : ℝ)) (f := atTop)).div tendsto_N_y two_ne_zero
      rw [div_self two_ne_zero] at this
      exact this
    have : Tendsto (fun n ↦ 2 / N (y n) * (f (e 0) + f (e (n + 1)))) atTop
        (𝓝 (1 * (f (e 0) + 0))) := hc.mul (tendsto_const_nhds.add (tendsto_apply_e f))
    simp only [one_mul, add_zero] at this
    refine this.congr fun n ↦ ?_
    simp only [hx, y, map_add, map_smul, smul_eq_mul]
  have hlim := h W x (e 0) isStrictlyConvexBody_W hxW e0_mem_frontier hweak
  have hfar : ∀ n, 2 / 3 ≤ ‖x n - e 0‖ := by
    intro n
    have hcoord : (x n - e 0) (n + 1) = 2 / N (y n) := by
      change (2 / N (y n)) * (e 0 (n + 1) + e (n + 1) (n + 1)) - e 0 (n + 1) = 2 / N (y n)
      simp [e_apply]
    calc (2 / 3 : ℝ) ≤ 2 / N (y n) := div_le_div_of_nonneg_left (by norm_num) (hpos n) (N_y_le n)
      _ = |(x n - e 0) (n + 1)| := by rw [hcoord, abs_of_pos (div_pos two_pos (hpos n))]
      _ ≤ ‖x n - e 0‖ := abs_apply_le _ _
  have := (tendsto_iff_norm_sub_tendsto_zero.mp hlim).eventually (gt_mem_nhds (by norm_num :
    (0 : ℝ) < 2 / 3))
  obtain ⟨n, hn⟩ := this.exists
  linarith [hfar n]

end Funktor.ScottishBook89
