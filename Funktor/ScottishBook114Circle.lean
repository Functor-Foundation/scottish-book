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
import FormalConjectures.ScottishBook.«114»

/-!
# Scottish Book Problem 114: the circle case (the essential condition is not void)

The spiral `t ↦ (1 + 1 / (1 + t)) e^{it}`, `t ≥ 0`, seen in `ℝ²`, is continuous and injective
(its norm is strictly decreasing), its cluster set at infinity is the unit circle (along
`t = θ + 2π (n + 1)` it tends to `e^{iθ}`), and its central projection `t ↦ e^{it}` onto the circle
is not uniformly homotopic to a constant map.

The last point is a discrete form of path lifting. Given a uniform homotopy `H` from `t ↦ e^{it}`
to a constant `c`, choose `N` so large that steps of length `1 / N` in the time variable move every
path `s ↦ H (x, s)` by less than `1`. The quotients `q_j (x) = H (x, j / N) / H (x, (j + 1) / N)`
(points of `ℝ²` read as complex numbers; in the code `q_j (x)` is `H (x, j / N)` times the
conjugate of `H (x, (j + 1) / N)`, the same for unit vectors) then have positive real part, so
their arguments are continuous in `x`, and `φ x = ∑_{j < N} arg (q_j x)` is a continuous function
with `|φ| ≤ N π` (a deliberately crude bound: each term is less than `π / 2` in absolute value) and
`e^{iφ x} c = e^{ix}`. Hence `(x + φ 0 - φ x) / 2π` is a continuous integer valued function on the
connected half line, equal to `0` at `0`, so `x = φ x - φ 0 ≤ 2 N π` for all `x ≥ 0`, which is
false. The argument is ours (a standard exercise); it checks that the reading of "essential" in
`ScottishBook114.scottish_book_114` is not void.
-/

open Filter Set Topology Complex ComplexConjugate
open scoped Real

namespace Funktor.ScottishBook114Circle

open _root_.ScottishBook114

/-- The linear isometry `ℂ ≃ ℝ²`, `z ↦ (re z, im z)`. -/
noncomputable abbrev L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- The radius of the spiral. -/
noncomputable def rad (t : ℝ) : ℝ := 1 + 1 / (1 + t)

/-- The spiral `t ↦ (1 + 1 / (1 + t)) e^{it}` on the half line, in `ℝ²`. -/
noncomputable def spiral (t : Ici (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) :=
  rad t • L (exp ((t : ℝ) * I))

lemma rad_pos {t : ℝ} (ht : 0 ≤ t) : 0 < rad t := by unfold rad; positivity

lemma norm_L_exp (t : ℝ) : ‖L (exp (t * I))‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map, norm_exp_ofReal_mul_I]

lemma norm_spiral (t : Ici (0 : ℝ)) : ‖spiral t‖ = rad t := by
  rw [spiral, norm_smul, norm_L_exp, mul_one, Real.norm_of_nonneg (rad_pos t.2).le]

lemma normalize_spiral (t : Ici (0 : ℝ)) : ‖spiral t‖⁻¹ • spiral t = L (exp ((t : ℝ) * I)) := by
  rw [norm_spiral, spiral, smul_smul, inv_mul_cancel₀ (rad_pos t.2).ne', one_smul]

lemma continuous_rad : Continuous fun t : Ici (0 : ℝ) ↦ rad t := by
  unfold rad
  refine continuous_const.add (continuous_const.div (continuous_const.add continuous_subtype_val)
    fun t ↦ ?_)
  have : (0 : ℝ) ≤ t := t.2
  positivity

lemma continuous_spiral : Continuous spiral := by
  unfold spiral
  refine continuous_rad.smul ?_
  · exact L.continuous.comp (continuous_exp.comp
      ((continuous_ofReal.comp continuous_subtype_val).mul continuous_const))

lemma injective_spiral : Function.Injective spiral := by
  intro s t hst
  have h1 := congrArg norm hst
  rw [norm_spiral, norm_spiral] at h1
  unfold rad at h1
  have hs : (0 : ℝ) ≤ s := s.2
  have ht : (0 : ℝ) ≤ t := t.2
  apply Subtype.ext
  have h2 : 1 / (1 + (s : ℝ)) = 1 / (1 + t) := by linarith
  rw [div_eq_div_iff (by positivity) (by positivity)] at h2
  linarith

lemma tendsto_val_cocompact : Tendsto (fun t : Ici (0 : ℝ) ↦ (t : ℝ)) (cocompact _) atTop := by
  refine tendsto_atTop.2 fun M ↦ mem_cocompact.2 ⟨Subtype.val ⁻¹' Icc 0 M,
    isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc, fun t ht ↦ ?_⟩
  simp only [mem_compl_iff, mem_preimage, mem_Icc, not_and, not_le] at ht
  exact (ht t.2).le

lemma tendsto_cocompact_of_val {u : ℕ → Ici (0 : ℝ)}
    (hu : Tendsto (fun n ↦ (u n : ℝ)) atTop atTop) : Tendsto u atTop (cocompact _) := by
  intro s hs
  apply mem_map.2
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 hs
  obtain ⟨M, hM⟩ := (hK.image continuous_subtype_val).bddAbove
  filter_upwards [hu.eventually_gt_atTop M] with n hn
  exact hKs fun hnK ↦ absurd hn (not_lt.2 (hM (mem_image_of_mem _ hnK)))

lemma tendsto_rad : Tendsto (fun t : Ici (0 : ℝ) ↦ rad t) (cocompact _) (𝓝 1) := by
  have h : Tendsto (fun t : Ici (0 : ℝ) ↦ 1 / (1 + (t : ℝ))) (cocompact _) (𝓝 0) := by
    have h1 := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_val_cocompact)
    simpa only [one_div, Function.comp_def] using h1
  simpa [rad] using (tendsto_const_nhds (x := (1 : ℝ))).add h

lemma clusterSet_spiral :
    {y | MapClusterPt y (cocompact _) spiral} = Metric.sphere 0 1 := by
  ext y
  simp only [mem_ofPred_eq, mem_sphere_zero_iff_norm]
  constructor
  · intro hy
    by_contra hne
    have hpos : 0 < |‖y‖ - 1| := abs_pos.2 (sub_ne_zero.2 hne)
    have h1 := (mapClusterPt_iff_frequently.1 hy) _ (Metric.ball_mem_nhds y (half_pos hpos))
    have h2 := (Metric.tendsto_nhds.1 tendsto_rad) _ (half_pos hpos)
    obtain ⟨t, ht1, ht2⟩ := (h1.and_eventually h2).exists
    rw [Metric.mem_ball, dist_eq_norm] at ht1
    rw [Real.dist_eq, ← norm_spiral] at ht2
    have h3 : |‖y‖ - ‖spiral t‖| ≤ ‖spiral t - y‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
    have h4 : |‖y‖ - 1| ≤ |‖y‖ - ‖spiral t‖| + |‖spiral t‖ - 1| := abs_sub_le _ _ _
    linarith
  · intro hy
    set θ := arg (L.symm y)
    have hy' : L (exp (θ * I)) = y := by
      have h := norm_mul_exp_arg_mul_I (L.symm y)
      rw [LinearIsometryEquiv.norm_map, hy, ofReal_one, one_mul] at h
      rw [h, LinearIsometryEquiv.apply_symm_apply]
    have hθ : -π < θ := neg_pi_lt_arg _
    let u : ℕ → Ici (0 : ℝ) := fun n ↦ ⟨θ + 2 * π * ((n : ℝ) + 1), by
      have := Real.pi_pos
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      simp only [mem_Ici]
      nlinarith⟩
    have hu : Tendsto u atTop (cocompact _) := by
      refine tendsto_cocompact_of_val ?_
      exact tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop (by positivity)
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    have hfu : ∀ n, spiral (u n) = rad (u n) • y := by
      intro n
      rw [spiral, ← hy']
      congr 2
      have h : (((θ + 2 * π * ((n : ℝ) + 1) : ℝ)) : ℂ) * I
          = θ * I + ((n + 1 : ℕ) : ℂ) * (2 * π * I) := by push_cast; ring
      change exp (((θ + 2 * π * ((n : ℝ) + 1) : ℝ) : ℂ) * I) = _
      rw [h, exp_add, exp_nat_mul_two_pi_mul_I, mul_one]
    have hconv : Tendsto (fun n ↦ spiral (u n)) atTop (𝓝 y) := by
      simp_rw [hfu]
      simpa using (tendsto_rad.comp hu).smul_const y
    rw [mapClusterPt_iff_frequently]
    intro s hs
    have hev : ∀ᶠ n in atTop, spiral (u n) ∈ s := hconv hs
    exact hu.frequently hev.frequently

lemma isDiscrete_range_intCast : IsDiscrete (Set.range ((↑) : ℤ → ℝ)) := by
  rw [isDiscrete_iff_discreteTopology]
  exact (Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph).discreteTopology_iff.mp
    inferInstance

/-- The projection `t ↦ e^{it}` of the half line onto the circle is not uniformly homotopic to a
constant map (discrete path lifting, see the module docstring). -/
lemma not_uniformlyHomotopic (g : Ici (0 : ℝ) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hg : ∀ x, (g x : EuclideanSpace ℝ (Fin 2)) = L (exp ((x : ℝ) * I)))
    (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ¬ UniformlyHomotopic g fun _ ↦ c := by
  rintro ⟨H, hHc, hH0, hH1, hHe⟩
  obtain ⟨δ, hδ, hδH⟩ := Metric.uniformEquicontinuous_iff.1 hHe 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < (N : ℝ) := lt_trans (by positivity) hN
  let τ : ℕ → unitInterval := fun j ↦ projIcc 0 1 zero_le_one ((j : ℝ) / N)
  let h : Ici (0 : ℝ) → ℕ → ℂ := fun x j ↦ L.symm (H (x, τ j))
  have hnorm : ∀ x j, ‖h x j‖ = 1 := fun x j ↦ by
    simp only [h, LinearIsometryEquiv.norm_map]
    exact norm_eq_of_mem_sphere (H (x, τ j))
  have hmc : ∀ x j, h x j * conj (h x j) = 1 := fun x j ↦ by
    rw [mul_conj, normSq_eq_norm_sq, hnorm]; simp
  have hclose : ∀ x j, ‖h x j - h x (j + 1)‖ < 1 := fun x j ↦ by
    have hd : dist (τ j) (τ (j + 1)) < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      refine (abs_projIcc_sub_projIcc zero_le_one).trans_lt ?_
      rw [show (j : ℝ) / N - ((j + 1 : ℕ) : ℝ) / N = -(1 / N) by push_cast; ring, abs_neg,
        abs_of_pos (by positivity), div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hδ] at hN
      linarith
    have := hδH _ _ hd x
    rw [Subtype.dist_eq, dist_eq_norm] at this
    simp only [h]
    rwa [← map_sub, LinearIsometryEquiv.norm_map]
  let q : Ici (0 : ℝ) → ℕ → ℂ := fun x j ↦ h x j * conj (h x (j + 1))
  have hqn : ∀ x j, ‖q x j‖ = 1 := fun x j ↦ by
    simp only [q, norm_mul, Complex.norm_conj, hnorm, mul_one]
  have hq1 : ∀ x j, ‖q x j - 1‖ < 1 := fun x j ↦ by
    have h1 : q x j - 1 = (h x j - h x (j + 1)) * conj (h x (j + 1)) := by
      simp only [q]; rw [sub_mul, hmc]
    rw [h1, norm_mul, Complex.norm_conj, hnorm, mul_one]
    exact hclose x j
  have hslit : ∀ x j, q x j ∈ slitPlane := fun x j ↦ by
    rw [mem_slitPlane_iff]
    left
    have h1 := re_le_norm (1 - q x j)
    rw [norm_sub_rev] at h1
    simp only [sub_re, one_re] at h1
    linarith [hq1 x j]
  have htel : ∀ x n, (∏ j ∈ Finset.range n, q x j) * h x n = h x 0 := fun x n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      have h1 := hmc x (n + 1)
      calc (∏ j ∈ Finset.range n, q x j) * q x n * h x (n + 1)
          = (∏ j ∈ Finset.range n, q x j) * h x n * (h x (n + 1) * conj (h x (n + 1))) := by
            simp only [q]; ring
        _ = h x 0 := by rw [h1, mul_one, ih]
  let φ : Ici (0 : ℝ) → ℝ := fun x ↦ ∑ j ∈ Finset.range N, arg (q x j)
  have hexp : ∀ x, exp ((φ x : ℂ) * I) = ∏ j ∈ Finset.range N, q x j := fun x ↦ by
    simp only [φ]
    rw [ofReal_sum, Finset.sum_mul, exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 := norm_mul_exp_arg_mul_I (q x j)
    rwa [hqn, ofReal_one, one_mul] at h1
  have hbound : ∀ x, |φ x| ≤ N * π := fun x ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range N, |arg (q x j)| ≤ ∑ _j ∈ Finset.range N, π :=
          Finset.sum_le_sum fun j _ ↦ abs_arg_le_pi _
      _ = N * π := by simp
  have hτ0 : τ 0 = 0 := Subtype.ext (by simp [τ, projIcc])
  have hτN : τ N = 1 := Subtype.ext (by simp [τ, projIcc, div_self hNpos.ne'])
  have hh0 : ∀ x, h x 0 = exp ((x : ℝ) * I) := fun x ↦ by
    simp only [h, hτ0, hH0, hg, LinearIsometryEquiv.symm_apply_apply]
  have hhN : ∀ x, h x N = L.symm c := fun x ↦ by simp only [h, hτN, hH1]
  have hkey : ∀ x : Ici (0 : ℝ), exp ((x : ℝ) * I) = exp ((φ x : ℂ) * I) * L.symm c := fun x ↦ by
    rw [← hh0, ← htel x N, hexp, hhN]
  have hcont_h : ∀ j, Continuous fun x ↦ h x j := fun j ↦
    L.symm.continuous.comp (continuous_subtype_val.comp
      (hHc.comp (continuous_id.prodMk continuous_const)))
  have hcont_q : ∀ j, Continuous fun x ↦ q x j := fun j ↦
    (hcont_h j).mul (Complex.continuous_conj.comp (hcont_h (j + 1)))
  have hφc : Continuous φ := continuous_finsetSum _ fun j _ ↦
    continuous_iff_continuousAt.2 fun x ↦
      ContinuousAt.comp (g := arg) (f := fun x ↦ q x j) (continuousAt_arg (hslit x j))
        (hcont_q j).continuousAt
  let x₀ : Ici (0 : ℝ) := ⟨0, mem_Ici.2 le_rfl⟩
  let D : Ici (0 : ℝ) → ℝ := fun x ↦ ((x : ℝ) + φ x₀ - φ x) / (2 * π)
  have hDint : MapsTo D univ (Set.range ((↑) : ℤ → ℝ)) := fun x _ ↦ by
    have h0 := hkey x₀
    have h1 := hkey x
    have hx0 : (((x₀ : ℝ) : ℂ)) * I = 0 := by simp [x₀]
    rw [hx0, exp_zero] at h0
    have h2 : exp (((x : ℝ) + φ x₀ : ℝ) * I) = exp ((φ x : ℂ) * I) := by
      rw [ofReal_add, add_mul, exp_add, h1]
      linear_combination (-(exp ((φ x : ℂ) * I))) * h0
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2
    have h3 := congrArg im hn
    simp at h3
    refine ⟨n, ?_⟩
    simp only [D]
    rw [eq_div_iff (by positivity)]
    linarith
  have hDc : Continuous D :=
    ((continuous_subtype_val.add continuous_const).sub hφc).div_const _
  have : PreconnectedSpace (Ici (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ici
  have hD : ∀ x, D x = D x₀ := fun x ↦ isPreconnected_univ.constant_of_mapsTo
    isDiscrete_range_intCast hDc.continuousOn hDint (mem_univ _) (mem_univ _)
  let x₁ : Ici (0 : ℝ) := ⟨2 * N * π + 1, mem_Ici.2 (by positivity)⟩
  have h1 := hD x₁
  have h2 : (x₁ : ℝ) + φ x₀ - φ x₁ = 0 := by
    have hx0 : (x₀ : ℝ) = 0 := rfl
    simp only [D, hx0, zero_add, sub_self, zero_div] at h1
    rcases div_eq_zero_iff.1 h1 with h | h
    · exact h
    · have := Real.pi_pos
      linarith
  have hx1 : (x₁ : ℝ) = 2 * N * π + 1 := rfl
  have h3 := abs_le.1 (hbound x₀)
  have h4 := abs_le.1 (hbound x₁)
  linarith

/-- The circle case of Problem 114 in our reading: the spiral is a continuous injective image of
the half line with the unit circle as cluster set at infinity, and its central projection onto the
circle is not uniformly homotopic to a constant map. -/
theorem scottish_book_114.variants.circle :
    type_of% _root_.ScottishBook114.scottish_book_114.variants.circle :=
  ⟨spiral, continuous_spiral, injective_spiral, clusterSet_spiral,
    fun x ↦ ⟨L (exp ((x : ℝ) * I)), mem_sphere_zero_iff_norm.2 (norm_L_exp _)⟩,
    fun x ↦ (normalize_spiral x).symm, fun c ↦ not_uniformlyHomotopic _ (fun _ ↦ rfl) c⟩

example : type_of% scottish_book_114.variants.circle =
    type_of% _root_.ScottishBook114.scottish_book_114.variants.circle := rfl

end Funktor.ScottishBook114Circle
