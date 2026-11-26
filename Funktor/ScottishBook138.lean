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
import FormalConjectures.ScottishBook.«138»
import FormalConjecturesForMathlib.Analysis.InnerProductSpace.ConvexProjection

/-!
# Scottish Book Problem 138 (a): compact convex sets are absolute retracts

Proof of `ScottishBook138.scottish_book_138.variants.metric` (retract of every metric space, the
setting of the commentary), and of `ScottishBook138.scottish_book_138` as its special case; details
in our words (instead of Dugundji's extension theorem, a short route for compact sets). Countably
many continuous linear functionals `fₙ` separate the points of the compact convex set `K`
(Hahn–Banach and second countability of `K × K`). Scaled to `|gₙ| ≤ 1` on `K`, they give an
injective affine map `T y = (2⁻ⁿ gₙ y)ₙ` of `K` into `ℓ²`, a homeomorphism onto the compact convex
set `T(K)`. For a closed embedding `i : K → X` into a metric space, extend `y ↦ (gₙ y)ₙ ∈ ℝ^ℕ` to
`X` by Tietze, clamp the coordinates to `[-1, 1]`, weight them into `ℓ²` (continuous: uniform limit
of finite truncations), project onto `T(K)` by the nearest-point map and pull back by `T⁻¹`.
-/

open ScottishBook138

namespace Funktor.ScottishBook138

open Topology Set Filter

/-- The Hilbert space `ℓ²`. -/
abbrev L2 := lp (fun _ : ℕ ↦ ℝ) 2

/-- Clamping to `[-1, 1]`. -/
def cl (t : ℝ) : ℝ := max (-1) (min 1 t)

lemma abs_cl_le (t : ℝ) : |cl t| ≤ 1 := by
  unfold cl
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma cl_of_abs_le {t : ℝ} (h : |t| ≤ 1) : cl t = t := by
  unfold cl
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

lemma continuous_cl : Continuous cl := by
  unfold cl
  fun_prop

/-- Weighted clamped coordinates. -/
noncomputable def jf (q : ℕ → ℝ) (n : ℕ) : ℝ := (1 / 2) ^ n * cl (q n)

lemma norm_jf_le (q : ℕ → ℝ) (n : ℕ) : ‖jf q n‖ ≤ (1 / 2) ^ n := by
  rw [jf, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity), Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (abs_cl_le _)

lemma sq_le_half_pow {a : ℝ} {n : ℕ} (ha : ‖a‖ ≤ (1 / 2) ^ n) : ‖a‖ ^ (2 : ℝ) ≤ (1 / 2) ^ n := by
  rw [Real.rpow_two]
  have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc ‖a‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
    _ ≤ (1 / 2) ^ n := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

lemma two_toReal : (2 : ENNReal).toReal = 2 := by norm_num

lemma memℓp_of_le {f : ℕ → ℝ} (hf : ∀ n, ‖f n‖ ≤ (1 / 2) ^ n) : Memℓp f 2 := by
  refine memℓp_gen ?_
  rw [two_toReal]
  exact summable_geometric_two.of_nonneg_of_le (fun _ ↦ by positivity)
    fun n ↦ sq_le_half_pow (hf n)

/-- The weighted embedding of sequences (clamped to `[-1, 1]`) into `ℓ²`. -/
noncomputable def J (q : ℕ → ℝ) : L2 := ⟨jf q, memℓp_of_le (norm_jf_le q)⟩

lemma J_apply (q : ℕ → ℝ) (n : ℕ) : J q n = jf q n := rfl

/-- Finite truncations of `J`. -/
noncomputable def JN (N : ℕ) (q : ℕ → ℝ) : L2 :=
  ∑ n ∈ Finset.range N, jf q n • lp.single 2 n (1 : ℝ)

lemma JN_apply (N : ℕ) (q : ℕ → ℝ) (k : ℕ) :
    JN N q k = if k < N then jf q k else 0 := by
  rw [JN, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

lemma continuous_JN (N : ℕ) : Continuous (JN N) := by
  unfold JN jf
  refine continuous_finsetSum _ fun n _ ↦ ?_
  exact ((continuous_const.mul (continuous_cl.comp (continuous_apply n))).smul continuous_const)

lemma dist_J_JN (N : ℕ) (q : ℕ → ℝ) : dist (J q) (JN N q) ≤ Real.sqrt (2 * (1 / 2) ^ N) := by
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_sum_le (by rw [two_toReal]; norm_num) (Real.sqrt_nonneg _)
    fun s ↦ ?_
  rw [two_toReal, Real.rpow_two, Real.sq_sqrt (by positivity)]
  have hterm : ∀ k ∈ s, ‖(J q - JN N q) k‖ ^ (2 : ℝ) ≤ (1 / 2) ^ N * (1 / 2) ^ k := by
    intro k _
    rw [lp.coeFn_sub, Pi.sub_apply, J_apply, JN_apply]
    split_ifs with hk
    · rw [sub_self, norm_zero, Real.zero_rpow (by norm_num)]
      positivity
    · rw [sub_zero, Real.rpow_two]
      have h1 := norm_jf_le q k
      have h2 : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      calc ‖jf q k‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (1 / 2) ^ k * (1 / 2) ^ k := sq _
        _ ≤ (1 / 2) ^ N * (1 / 2) ^ k :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  rw [mul_comm (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N)
  exact (summable_geometric_two.sum_le_tsum s fun i _ ↦ pow_nonneg (by norm_num) i).trans_eq
    tsum_geometric_two

lemma continuous_J : Continuous J := by
  refine TendstoUniformly.continuous (F := JN) (p := atTop) ?_
    (Frequently.of_forall continuous_JN)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦ Real.sqrt (2 * (1 / 2) ^ N)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2).sqrt
    simpa using this
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with N hN q
  exact (dist_J_JN N q).trans_lt hN

section

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [TopologicalSpace.MetrizableSpace E]

/-- Countably many continuous linear functionals separate the points of a compact set. -/
lemma exists_separating_seq {K : Set E} (hK : IsCompact K) :
    ∃ f : ℕ → StrongDual ℝ E, ∀ x ∈ K, ∀ y ∈ K, (∀ n, f n x = f n y) → x = y := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let _ : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  set U : StrongDual ℝ E → Set (K × K) := fun f ↦ {p | f p.1 ≠ f p.2} with hU
  have hUo : ∀ f, IsOpen (U f) := fun f ↦
    isOpen_ne_fun (f.continuous.comp (continuous_subtype_val.comp continuous_fst))
      (f.continuous.comp (continuous_subtype_val.comp continuous_snd))
  obtain ⟨S, hS, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  obtain ⟨f, hf⟩ := (hS.insert 0).exists_eq_range (insert_nonempty _ _)
  refine ⟨f, fun x hx y hy hxy ↦ ?_⟩
  by_contra hne
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (sub_ne_zero.2 hne)
  have hmem : ((⟨x, hx⟩, ⟨y, hy⟩) : K × K) ∈ ⋃ i, U i :=
    mem_iUnion.2 ⟨φ, by simpa [hU, map_sub, sub_eq_zero] using hφ⟩
  rw [← hSU] at hmem
  obtain ⟨ψ, hψS, hψ⟩ := mem_iUnion₂.1 hmem
  obtain ⟨n, rfl⟩ : ψ ∈ range f := hf ▸ mem_insert_of_mem _ hψS
  exact hψ (hxy n)

theorem scottish_book_138_variants_metric :
    type_of% ScottishBook138.scottish_book_138.variants.metric := by
  intro E _ _ _ _ _ _ _ K hK hc hne X _ i hi
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨f, hf⟩ := exists_separating_seq hK
  have hb : ∀ n, ∃ b : ℝ, 0 ≤ b ∧ ∀ y ∈ K, |f n y| ≤ b := by
    intro n
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f n).continuous.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun y hy ↦ (hC y hy).trans (le_max_left _ _)⟩
  choose b hb0 hb using hb
  set g : ℕ → StrongDual ℝ E := fun n ↦ (1 + b n)⁻¹ • f n
  have hg1 : ∀ n, ∀ y ∈ K, |g n y| ≤ 1 := by
    intro n y hy
    have h1 : 0 < 1 + b n := by linarith [hb0 n]
    change |(1 + b n)⁻¹ * f n y| ≤ 1
    rw [abs_mul, abs_inv, abs_of_pos h1, inv_mul_le_iff₀ h1]
    linarith [hb n y hy]
  have hginj : ∀ x ∈ K, ∀ y ∈ K, (∀ n, g n x = g n y) → x = y := by
    intro x hx y hy hxy
    refine hf x hx y hy fun n ↦ ?_
    have h := hxy n
    have h1 : (1 + b n)⁻¹ ≠ 0 := inv_ne_zero (by linarith [hb0 n])
    change (1 + b n)⁻¹ * f n x = (1 + b n)⁻¹ * f n y at h
    exact mul_left_cancel₀ h1 h
  set T' : C(K, ℕ → ℝ) := ⟨fun y n ↦ g n y,
    continuous_pi fun n ↦ (g n).continuous.comp continuous_subtype_val⟩
  obtain ⟨G, hG⟩ := T'.exists_extension' hi
  set T : K → L2 := fun y ↦ J (T' y) with hTdef
  have hTapply : ∀ (y : K) (n : ℕ), T y n = (1 / 2) ^ n * g n y := by
    intro y n
    rw [hTdef, J_apply, jf]
    change (1 / 2) ^ n * cl (g n y) = _
    rw [cl_of_abs_le (hg1 n y y.2)]
  have hTcont : Continuous T := continuous_J.comp T'.continuous
  have hTinj : Function.Injective T := by
    intro y₁ y₂ h
    refine Subtype.ext (hginj y₁ y₁.2 y₂ y₂.2 fun n ↦ ?_)
    have h' := congrArg (fun z : L2 ↦ z n) h
    simp only [hTapply] at h'
    exact mul_left_cancel₀ (pow_ne_zero n (by norm_num)) h'
  have hCconv : Convex ℝ (range T) := by
    rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ a c ha hc' hac
    refine ⟨⟨a • (y₁ : E) + c • (y₂ : E), hc y₁.2 y₂.2 ha hc' hac⟩, ?_⟩
    ext n
    rw [hTapply, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, hTapply, hTapply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    ring
  have hCcomp : IsCompact (range T) := isCompact_range hTcont
  have : Nonempty K := hne.to_subtype
  obtain ⟨P, hPlip, hP⟩ :=
    exists_lipschitzWith_nearestPoint (range_nonempty T) hCcomp.isComplete hCconv
  have hPfix : ∀ z ∈ range T, P z = z := by
    intro z hz
    have h := (hP z).2
    have hle : ‖z - P z‖ ≤ 0 := by
      rw [h]
      refine (ciInf_le ⟨0, ?_⟩ (⟨z, hz⟩ : range T)).trans_eq (by simp)
      rintro _ ⟨w, rfl⟩
      exact norm_nonneg _
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 hle)).symm
  set e : K ≃ range T := Equiv.ofInjective T hTinj
  have hecont : Continuous e := hTcont.subtype_mk _
  set h := hecont.homeoOfEquivCompactToT2
  refine ⟨fun x ↦ h.symm ⟨P (J (G x)), (hP _).1⟩,
    h.symm.continuous.comp ((hPlip.continuous.comp (continuous_J.comp G.continuous)).subtype_mk _),
    fun y ↦ ?_⟩
  have hGy : G (i y) = T' y := congrFun hG y
  have hval : P (J (G (i y))) = T y := by
    rw [hGy]
    exact hPfix _ ⟨y, rfl⟩
  exact h.symm_apply_eq.2 (Subtype.ext hval)

end

theorem scottish_book_138 : type_of% ScottishBook138.scottish_book_138 :=
  fun E _ _ _ _ _ _ _ K hK hc hne X _ _ i hi ↦
    scottish_book_138_variants_metric E K hK hc hne X i hi

end Funktor.ScottishBook138
