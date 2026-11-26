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
import FormalConjectures.ScottishBook.«123»
import FormalConjecturesForMathlib.Topology.Homotopy.SphereLift
import FormalConjecturesForMathlib.MeasureTheory.Measure.HamSandwich

/-!
# Scottish Book Problem 123: the ham sandwich theorem in `ℝ³`

Proof of `ScottishBook123.scottish_book_123.variants.three` (the first question of the problem).

* **Borsuk–Ulam for `S² → ℝ²`** (`SphereLift.exists_eq_zero_of_odd` in the library): an odd map
  from the unit sphere of a space of rank at least `3` to `ℂ` has a zero.
* For a direction `v` and a level `c` let `Δ_A(v, c) = |A ∩ {⟪v, x⟫ < c}| - |A ∩ {⟪-v, x⟫ < -c}|`
  (`MeasureTheory.bisectionDefect` in the library). It is continuous where `v ≠ 0` (dominated
  convergence; hyperplanes are null), nondecreasing in `c`, and odd: `Δ_A(-v, -c) = -Δ_A(v, c)`.
* The third set is bisected by a level `c(v)`. To make it unique and continuous we add `ε` times a
  ball `B` of radius `R`, chosen so that at most half of the third set lies outside `B`: then
  `Δ_{A₂} + ε Δ_B` is negative at `-R`, positive at `R` and strictly increasing on `[-R, R]`.
  Borsuk–Ulam applied to `v ↦ Δ_{A₀}(v, c(v)) + i Δ_{A₁}(v, c(v))` gives `(v_ε, c_ε)`, and a limit
  point as `ε → 0` in the compact `S² × [-R, R]` bisects all three sets.

The library also has the theorem in every dimension, `MeasureTheory.exists_bisecting_hyperplane`
(from the Borsuk–Ulam theorem for the cube; used for the main statement in
`Funktor.ScottishBook123General`); this file keeps the independent proof of the case `n = 3`
through the sphere `S²`.
-/

open ScottishBook123 MeasureTheory Set Metric Filter Topology SphereLift

namespace Funktor.ScottishBook123

section Bisect

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- The perturbed bisection function for the third set: `Δ_A + ε Δ_B` with `B` the ball of
radius `R`. -/
noncomputable def D (A : Set V) (R ε : ℝ) (v : V) (c : ℝ) : ℝ :=
  bisectionDefect μ A v c + ε * bisectionDefect μ (ball 0 R) v c

omit [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure] in
lemma D_neg (A : Set V) (R ε : ℝ) (v : V) (c : ℝ) : D μ A R ε (-v) (-c) = -D μ A R ε v c := by
  unfold D
  rw [bisectionDefect_neg, bisectionDefect_neg]
  ring

omit [BorelSpace V] in
lemma D_neg_R_lt {A : Set V} (hfin : μ A ≠ ⊤) {R : ℝ} (hR0 : 0 < R)
    (hR : μ.real (A \ ball 0 R) ≤ μ.real (A ∩ ball 0 R)) {ε : ℝ} (hε : 0 < ε) {v : V}
    (hv : ‖v‖ = 1) : D μ A R ε v (-R) < 0 := by
  have h1 : halfSpaceMeasure μ A v (-R) ≤ μ.real (A \ ball 0 R) := by
    refine measureReal_mono (fun x hx ↦ ⟨hx.1, fun hxb ↦ ?_⟩)
      (measure_ne_top_of_subset sdiff_subset hfin)
    have h := abs_real_inner_le_norm v x
    rw [hv, one_mul] at h
    rw [mem_ball_zero_iff] at hxb
    have hx2 : ⟪v, x⟫ < -R := hx.2
    linarith [neg_abs_le ⟪v, x⟫]
  have h2 : μ.real (A ∩ ball 0 R) ≤ halfSpaceMeasure μ A (-v) (-(-R)) := by
    refine measureReal_mono (fun x hx ↦ ⟨hx.1, ?_⟩)
      (measure_ne_top_of_subset inter_subset_left hfin)
    show ⟪-v, x⟫ < -(-R)
    have h := abs_real_inner_le_norm (-v) x
    rw [norm_neg, hv, one_mul] at h
    have hxb := hx.2
    rw [mem_ball_zero_iff] at hxb
    rw [neg_neg]
    linarith [le_abs_self ⟪-v, x⟫]
  have h3 := bisectionDefect_ball_neg μ hv (R := R)
  have h4 : 0 < μ.real (ball (0 : V) R) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 hR0).ne' measure_ball_lt_top.ne
  have h5 : bisectionDefect μ A v (-R) ≤ 0 := by
    unfold bisectionDefect
    linarith
  unfold D
  rw [h3]
  nlinarith [mul_pos hε h4]

omit [BorelSpace V] in
lemma D_R_pos {A : Set V} (hfin : μ A ≠ ⊤) {R : ℝ} (hR0 : 0 < R)
    (hR : μ.real (A \ ball 0 R) ≤ μ.real (A ∩ ball 0 R)) {ε : ℝ} (hε : 0 < ε) {v : V}
    (hv : ‖v‖ = 1) : 0 < D μ A R ε v R := by
  have h := D_neg_R_lt μ hfin hR0 hR hε (v := -v) (by rwa [norm_neg])
  rw [D_neg] at h
  linarith

omit [BorelSpace V] in
lemma D_mono {A : Set V} (hfin : μ A ≠ ⊤) {R ε : ℝ} (hε : 0 < ε) (v : V) {c c' : ℝ}
    (h : c ≤ c') : D μ A R ε v c ≤ D μ A R ε v c' := by
  unfold D
  have h1 := bisectionDefect_mono μ hfin v h
  have h2 := bisectionDefect_mono μ (A := ball (0 : V) R) measure_ball_lt_top.ne v h
  nlinarith

lemma D_strict {A : Set V} (hfin : μ A ≠ ⊤) {R ε : ℝ} (hε : 0 < ε) {v : V} (hv : ‖v‖ = 1)
    {c c' : ℝ} (hc : -R ≤ c) (hcc : c < c') (hc' : c' ≤ R) :
    D μ A R ε v c < D μ A R ε v c' := by
  unfold D
  have h1 := bisectionDefect_mono μ hfin v hcc.le
  have h2 := bisectionDefect_ball_lt μ hv hc hcc hc'
  nlinarith

lemma continuousAt_D {A : Set V} (hA : MeasurableSet A) (hfin : μ A ≠ ⊤) (R ε : ℝ) {v : V}
    (hv : v ≠ 0) (c : ℝ) : ContinuousAt (fun p : V × ℝ ↦ D μ A R ε p.1 p.2) (v, c) :=
  (continuousAt_bisectionDefect_of_ne_zero μ hA hfin hv c).add (continuousAt_const.mul
    (continuousAt_bisectionDefect_of_ne_zero μ measurableSet_ball measure_ball_lt_top.ne hv c))

lemma continuousAt_D_sph {A : Set V} (hA : MeasurableSet A) (hfin : μ A ≠ ⊤) (R ε : ℝ)
    (x : Sph V) (c : ℝ) : ContinuousAt (fun w : Sph V ↦ D μ A R ε w c) x := by
  have h := continuousAt_D μ hA hfin R ε (Sph.ne_zero x) c
  have hf : ContinuousAt (fun w : Sph V ↦ ((w : V), c)) x :=
    (continuous_subtype_val.prodMk continuous_const).continuousAt
  exact h.comp (f := fun w : Sph V ↦ ((w : V), c)) hf

/-- For `ε > 0` the perturbed function of `A` has a zero `cf x ∈ [-R, R]` on each unit vector
(unique, by strict monotonicity), and `cf` is continuous and odd. -/
lemma exists_root_fun {A : Set V} (hA : MeasurableSet A) (hfin : μ A ≠ ⊤) {R : ℝ} (hR0 : 0 < R)
    (hR : μ.real (A \ ball 0 R) ≤ μ.real (A ∩ ball 0 R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ cf : Sph V → ℝ, Continuous cf ∧ (∀ x, cf (anti x) = -cf x) ∧ (∀ x, cf x ∈ Icc (-R) R) ∧
      ∀ x : Sph V, D μ A R ε x (cf x) = 0 := by
  have hn : ∀ x : Sph V, ‖(x : V)‖ = 1 := fun x ↦ mem_sphere_zero_iff_norm.1 x.2
  have hroot : ∀ x : Sph V, ∃ c ∈ Icc (-R) R, D μ A R ε x c = 0 := by
    intro x
    have hcont : ContinuousOn (fun c ↦ D μ A R ε x c) (Icc (-R) R) := fun c _ ↦
      ((continuousAt_D μ hA hfin R ε (Sph.ne_zero x) c).comp_of_eq
        (continuous_const.prodMk continuous_id).continuousAt rfl).continuousWithinAt
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont
      ⟨(D_neg_R_lt μ hfin hR0 hR hε (hn x)).le, (D_R_pos μ hfin hR0 hR hε (hn x)).le⟩
    exact ⟨c, hc, hc0⟩
  choose cf hcf hcf0 using hroot
  have huniq : ∀ x : Sph V, ∀ c ∈ Icc (-R) R, D μ A R ε x c = 0 → c = cf x := by
    intro x c hc h0
    rcases lt_trichotomy c (cf x) with h | h | h
    · have := D_strict μ hfin hε (hn x) hc.1 h (hcf x).2
      linarith [hcf0 x]
    · exact h
    · have := D_strict μ hfin hε (hn x) (hcf x).1 h hc.2
      linarith [hcf0 x]
  have hodd : ∀ x, cf (anti x) = -cf x := by
    intro x
    symm
    refine huniq (anti x) (-cf x) ⟨by linarith [(hcf x).2], by linarith [(hcf x).1]⟩ ?_
    show D μ A R ε (-(x : V)) (-cf x) = 0
    rw [D_neg, hcf0 x, neg_zero]
  have hint : ∀ x, cf x ∈ Ioo (-R) R := by
    intro x
    refine ⟨lt_of_le_of_ne (hcf x).1 fun h ↦ ?_, lt_of_le_of_ne (hcf x).2 fun h ↦ ?_⟩
    · have := D_neg_R_lt μ hfin hR0 hR hε (hn x)
      rw [h, hcf0 x] at this
      exact lt_irrefl _ this
    · have := D_R_pos μ hfin hR0 hR hε (hn x)
      have h' : D μ A R ε x R = 0 := by
        calc D μ A R ε x R = D μ A R ε x (cf x) := by rw [h]
          _ = 0 := hcf0 x
      rw [h'] at this
      exact lt_irrefl _ this
  have hcont : Continuous cf := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro η hη
    obtain ⟨lo, hlo_def⟩ : ∃ lo, lo = max (cf x - η) (-R) := ⟨_, rfl⟩
    obtain ⟨hi, hhi_def⟩ : ∃ hi, hi = min (cf x + η) R := ⟨_, rfl⟩
    have hlo : D μ A R ε x lo < 0 := by
      have h1 : lo < cf x := hlo_def ▸ max_lt (by linarith) (hint x).1
      have h2 : -R ≤ lo := hlo_def ▸ le_max_right _ _
      linarith [D_strict μ hfin hε (hn x) h2 h1 (hcf x).2, hcf0 x]
    have hhi : 0 < D μ A R ε x hi := by
      have h1 : cf x < hi := hhi_def ▸ lt_min (by linarith) (hint x).2
      have h2 : hi ≤ R := hhi_def ▸ min_le_right _ _
      linarith [D_strict μ hfin hε (hn x) (hcf x).1 h1 h2, hcf0 x]
    have hc_lo := continuousAt_D_sph μ hA hfin R ε x lo
    have hc_hi := continuousAt_D_sph μ hA hfin R ε x hi
    filter_upwards [hc_lo.eventually (gt_mem_nhds hlo), hc_hi.eventually (lt_mem_nhds hhi)]
      with w hw1 hw2
    have h1 : lo < cf w := by
      by_contra h
      have := D_mono μ hfin (R := R) hε (w : V) (not_lt.1 h)
      linarith [hcf0 w]
    have h2 : cf w < hi := by
      by_contra h
      have := D_mono μ hfin (R := R) hε (w : V) (not_lt.1 h)
      linarith [hcf0 w]
    have h3 : cf x - η ≤ lo := hlo_def ▸ le_max_left _ _
    have h4 : hi ≤ cf x + η := hhi_def ▸ min_le_left _ _
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact ⟨cf, hcont, hodd, hcf, hcf0⟩

lemma continuous_Δ_comp {B : Set V} (hB : MeasurableSet B) (fB : μ B ≠ ⊤) {cf : Sph V → ℝ}
    (hcf : Continuous cf) : Continuous fun x : Sph V ↦ bisectionDefect μ B x (cf x) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have h := continuousAt_bisectionDefect_of_ne_zero μ hB fB (Sph.ne_zero x) (cf x)
  have hf : ContinuousAt (fun w : Sph V ↦ ((w : V), cf w)) x :=
    (continuous_subtype_val.prodMk hcf).continuousAt
  exact h.comp (f := fun w : Sph V ↦ ((w : V), cf w)) hf

/-- For `ε > 0` there are a unit vector and a level bisecting `A₀` and `A₁` and making the
perturbed function of `A` vanish. -/
lemma exists_bisect (hE : 3 ≤ Module.rank ℝ V) {A₀ A₁ A : Set V} (h₀ : MeasurableSet A₀)
    (f₀ : μ A₀ ≠ ⊤) (h₁ : MeasurableSet A₁) (f₁ : μ A₁ ≠ ⊤) (hA : MeasurableSet A)
    (hfin : μ A ≠ ⊤) {R : ℝ} (hR0 : 0 < R) (hR : μ.real (A \ ball 0 R) ≤ μ.real (A ∩ ball 0 R))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : V, ‖v‖ = 1 ∧ ∃ c ∈ Icc (-R) R,
      bisectionDefect μ A₀ v c = 0 ∧ bisectionDefect μ A₁ v c = 0 ∧ D μ A R ε v c = 0 := by
  have hn : ∀ x : Sph V, ‖(x : V)‖ = 1 := fun x ↦ mem_sphere_zero_iff_norm.1 x.2
  obtain ⟨cf, hcont, hodd, hcf, hcf0⟩ := exists_root_fun μ hA hfin hR0 hR hε
  have hcΔ : ∀ {B : Set V}, MeasurableSet B → μ B ≠ ⊤ →
      Continuous fun x : Sph V ↦ bisectionDefect μ B x (cf x) := fun hB fB ↦
    continuous_Δ_comp μ hB fB hcont
  set g : Sph V → ℂ := fun x ↦
    (bisectionDefect μ A₀ x (cf x) : ℂ) + (bisectionDefect μ A₁ x (cf x) : ℂ) * Complex.I
  have hg : Continuous g :=
    (Complex.continuous_ofReal.comp (hcΔ h₀ f₀)).add
      ((Complex.continuous_ofReal.comp (hcΔ h₁ f₁)).mul continuous_const)
  have hgodd : ∀ x, g (anti x) = -g x := by
    intro x
    simp only [g]
    rw [show ((anti x : Sph V) : V) = -(x : V) from rfl, hodd x, bisectionDefect_neg,
      bisectionDefect_neg]
    push_cast
    ring
  obtain ⟨x, hx⟩ := exists_eq_zero_of_odd hE g hg hgodd
  have hre := congrArg Complex.re hx
  have him := congrArg Complex.im hx
  simp only [g, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero, Complex.zero_re] at hre
  simp only [g, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero, Complex.zero_im] at him
  exact ⟨x, hn x, cf x, hcf x, hre, him, hcf0 x⟩

/-- **Ham sandwich theorem** for three sets in a space of dimension at least `3` (used for `ℝ³`). -/
theorem ham_sandwich (hE : 3 ≤ Module.rank ℝ V) (A : Fin 3 → Set V)
    (hA : ∀ i, MeasurableSet (A i)) (hfin : ∀ i, μ (A i) ≠ ⊤) :
    ∃ (v : V) (c : ℝ), v ≠ 0 ∧ ∀ i, μ (A i ∩ {x | ⟪v, x⟫ < c}) = μ (A i ∩ {x | c < ⟪v, x⟫}) := by
  obtain ⟨R, hR0, hR⟩ : ∃ R > 0, μ.real (A 2 \ ball 0 R) ≤ μ.real (A 2 ∩ ball 0 R) := by
    by_cases h0 : μ.real (A 2) = 0
    · refine ⟨1, one_pos, ?_⟩
      have : μ.real (A 2 \ ball 0 1) ≤ μ.real (A 2) := measureReal_mono sdiff_subset (hfin 2)
      linarith [measureReal_nonneg (μ := μ) (s := A 2 ∩ ball 0 1)]
    have hpos : 0 < μ.real (A 2) := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    have hmono : Monotone (fun k : ℕ ↦ A 2 ∩ ball (0 : V) ((k : ℝ) + 1)) := fun a b hab ↦
      inter_subset_inter_right _ (ball_subset_ball (by
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        linarith))
    have hU : (⋃ k : ℕ, A 2 ∩ ball (0 : V) ((k : ℝ) + 1)) = A 2 := by
      rw [← inter_iUnion, inter_eq_left]
      intro x _
      refine mem_iUnion.2 ⟨⌈‖x‖⌉₊, mem_ball_zero_iff.2 ?_⟩
      linarith [Nat.le_ceil ‖x‖]
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hU] at ht
    have ht' : Tendsto (fun k : ℕ ↦ μ.real (A 2 ∩ ball (0 : V) ((k : ℝ) + 1))) atTop
        (𝓝 (μ.real (A 2))) := (ENNReal.tendsto_toReal (hfin 2)).comp ht
    obtain ⟨k, hk⟩ :=
      (ht'.eventually (lt_mem_nhds (by linarith : μ.real (A 2) / 2 < μ.real (A 2)))).exists
    refine ⟨(k : ℝ) + 1, by positivity, ?_⟩
    have := measureReal_inter_add_sdiff (μ := μ) (s := A 2) (t := ball (0 : V) ((k : ℝ) + 1))
      measurableSet_ball (hfin 2)
    linarith
  have hk : ∀ k : ℕ, ∃ p : V × ℝ, p ∈ sphere (0 : V) 1 ×ˢ Icc (-R) R ∧
      bisectionDefect μ (A 0) p.1 p.2 = 0 ∧ bisectionDefect μ (A 1) p.1 p.2 = 0 ∧
      D μ (A 2) R (1 / ((k : ℝ) + 1)) p.1 p.2 = 0 := by
    intro k
    obtain ⟨v, hv, c, hc, h0, h1, h2⟩ := exists_bisect μ hE (hA 0) (hfin 0) (hA 1) (hfin 1)
      (hA 2) (hfin 2) hR0 hR (ε := 1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨(v, c), ⟨mem_sphere_zero_iff_norm.2 hv, hc⟩, h0, h1, h2⟩
  choose p hpK hp0 hp1 hp2 using hk
  obtain ⟨q, hqK, φ, hφ, hlim⟩ :=
    ((isCompact_sphere (0 : V) 1).prod isCompact_Icc).tendsto_subseq hpK
  have hq0 : q.1 ≠ 0 := by
    intro h
    have h1 := hqK.1
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at h1
    exact zero_ne_one h1
  have hlimΔ : ∀ i, Tendsto (fun k ↦ bisectionDefect μ (A i) (p (φ k)).1 (p (φ k)).2) atTop
      (𝓝 (bisectionDefect μ (A i) q.1 q.2)) := fun i ↦
    (continuousAt_bisectionDefect_of_ne_zero μ (hA i) (hfin i) hq0 q.2).tendsto.comp hlim
  have e0 : bisectionDefect μ (A 0) q.1 q.2 = 0 :=
    tendsto_nhds_unique (hlimΔ 0) (tendsto_const_nhds.congr fun k ↦ (hp0 (φ k)).symm)
  have e1 : bisectionDefect μ (A 1) q.1 q.2 = 0 :=
    tendsto_nhds_unique (hlimΔ 1) (tendsto_const_nhds.congr fun k ↦ (hp1 (φ k)).symm)
  have e2 : bisectionDefect μ (A 2) q.1 q.2 = 0 := by
    refine tendsto_nhds_unique (hlimΔ 2) (squeeze_zero_norm (a := fun k ↦
      1 / ((φ k : ℝ) + 1) * μ.real (ball (0 : V) R)) (fun k ↦ ?_) ?_)
    · have h2 := hp2 (φ k)
      unfold D at h2
      have hb := abs_bisectionDefect_le μ (A := ball (0 : V) R) measure_ball_lt_top.ne
        (p (φ k)).1 (p (φ k)).2
      have hε : 0 < 1 / ((φ k : ℝ) + 1) := by positivity
      rw [Real.norm_eq_abs, show bisectionDefect μ (A 2) (p (φ k)).1 (p (φ k)).2 =
        -(1 / ((φ k : ℝ) + 1) * bisectionDefect μ (ball 0 R) (p (φ k)).1 (p (φ k)).2) by linarith,
        abs_neg, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left hb hε.le
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).mul_const
        (μ.real (ball (0 : V) R))
      simpa using this
  have e : ∀ i : Fin 3, bisectionDefect μ (A i) q.1 q.2 = 0 := by
    intro i
    fin_cases i
    exacts [e0, e1, e2]
  refine ⟨q.1, q.2, hq0, fun i ↦ ?_⟩
  have hi := e i
  unfold bisectionDefect halfSpaceMeasure at hi
  rw [setOf_neg_inner_lt_neg] at hi
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top_of_subset inter_subset_left (hfin i))
    (measure_ne_top_of_subset inter_subset_left (hfin i))).1 (sub_eq_zero.1 hi)

/-- The ham sandwich theorem for three sets without measurability: apply `ham_sandwich` to
measurable hulls. -/
theorem ham_sandwich_of_ne_top (hE : 3 ≤ Module.rank ℝ V) (A : Fin 3 → Set V)
    (hfin : ∀ i, μ (A i) ≠ ⊤) :
    ∃ (v : V) (c : ℝ), v ≠ 0 ∧ ∀ i, μ (A i ∩ {x | ⟪v, x⟫ < c}) = μ (A i ∩ {x | c < ⟪v, x⟫}) := by
  obtain ⟨v, c, hv, h⟩ := ham_sandwich μ hE (fun i ↦ toMeasurable μ (A i))
    (fun i ↦ measurableSet_toMeasurable _ _) (fun i ↦ by rw [measure_toMeasurable]; exact hfin i)
  refine ⟨v, c, hv, fun i ↦ ?_⟩
  rw [← Measure.measure_toMeasurable_inter (measurableSet_setOf_inner_lt v c) (hfin i),
    ← Measure.measure_toMeasurable_inter (s := {x | c < ⟪v, x⟫}) (isOpen_lt continuous_const
      (continuous_const.inner continuous_id)).measurableSet (hfin i)]
  exact h i

end Bisect

/-- Scottish Book Problem 123, the first question: three sets in `ℝ³`. -/
theorem scottish_book_123.variants.three :
    type_of% ScottishBook123.scottish_book_123.variants.three := by
  intro A hfin
  have hE : 3 ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  exact ham_sandwich_of_ne_top volume hE A hfin

end Funktor.ScottishBook123
