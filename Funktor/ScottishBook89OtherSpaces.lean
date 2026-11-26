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
import FormalConjecturesForMathlib.Analysis.Normed.Lp.SeparableToL2

/-!
# Scottish Book Problem 89, second question: separable spaces

Proof of `ScottishBook89.scottish_book_89.variants.other_spaces`, by generalising the `ℓ²`
counterexample of `Funktor.ScottishBook89`. Let `E` be a separable real normed space with a weakly
convergent sequence that does not converge in norm.

1. Separability gives functionals `g k` of norm `≤ 1` separating points, so
   `T x = ((1/2)ᵏ g k x)ₖ` is an injective bounded operator `E → ℓ²`; it sends bounded weakly null
   sequences to norm null ones (dominated convergence for series). This step is the library module
   `FormalConjecturesForMathlib.Analysis.Normed.Lp.SeparableToL2` (`exists_injective_toLp2`).
2. From the given sequence we extract a weakly null sequence `w n` of unit vectors.
3. Fix `z` with `‖z‖ = 1` and `φ` with `‖φ‖ ≤ 1`, `φ z = 1`; let `P x = x - φ x • z` and
   `M x = max (|φ x|, ‖P x‖) + ‖T x‖`, an equivalent norm. The body `W = {M ≤ M z}` has no segment
   in its boundary, because `ℓ²` is strictly convex and `T` is injective.
4. With `u n = (1/2) P (w n)` (weakly null, `φ (u n) = 0`, `‖u n‖ ≤ 1`, `liminf ‖u n‖ ≥ 1/2`)
   and `y n = z + u n` we get `M (y n) = 1 + ‖T z + T (u n)‖ → M z`; the points
   `x n = (M z / M (y n)) • y n` lie in `W` and tend weakly to the boundary point `z`, but not in
   norm, since `P (x n)` is a multiple of `u n` close to `u n`.
-/

open ScottishBook89

namespace Funktor.ScottishBook89.OtherSpaces

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- ### The body (`T` is now any injective operator into `ℓ²`)

section Body

variable (φ : StrongDual ℝ E) (z : E) (T : E →L[ℝ] L2)

/-- `P x = x - φ x • z`. -/
def P (x : E) : E := x - φ x • z

/-- The equivalent norm `M x = max (|φ x|, ‖P x‖) + ‖T x‖`. -/
noncomputable def M (x : E) : ℝ := max |φ x| ‖P φ z x‖ + ‖T x‖

lemma P_add (x y : E) : P φ z (x + y) = P φ z x + P φ z y := by
  simp only [P, map_add, add_smul]
  abel

lemma P_smul (t : ℝ) (x : E) : P φ z (t • x) = t • P φ z x := by
  simp only [P, map_smul, smul_eq_mul, smul_sub, mul_smul]

lemma continuous_P : Continuous (P φ z) :=
  continuous_id.sub (φ.continuous.smul continuous_const)

lemma continuous_M : Continuous (M φ z T) :=
  ((continuous_abs.comp φ.continuous).max (continuous_norm.comp (continuous_P φ z))).add
    (continuous_norm.comp T.continuous)

lemma max_add_le (x y : E) : max |φ (x + y)| ‖P φ z (x + y)‖ ≤
    max |φ x| ‖P φ z x‖ + max |φ y| ‖P φ z y‖ := by
  rw [P_add, map_add]
  exact max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

lemma M_add_le (x y : E) : M φ z T (x + y) ≤ M φ z T x + M φ z T y := by
  unfold M
  rw [map_add T]
  linarith [norm_add_le (T x) (T y), max_add_le φ z x y]

lemma M_smul (t : ℝ) (x : E) : M φ z T (t • x) = |t| * M φ z T x := by
  unfold M
  rw [P_smul, map_smul, map_smul, smul_eq_mul, abs_mul, norm_smul, norm_smul,
    Real.norm_eq_abs, ← mul_max_of_nonneg _ _ (abs_nonneg t), mul_add]

lemma M_zero : M φ z T 0 = 0 := by simpa using M_smul φ z T 0 0

variable {φ z}

lemma norm_le_norm_P_add (hz : ‖z‖ = 1) (x : E) : ‖x‖ ≤ ‖P φ z x‖ + |φ x| := by
  have hx : x = P φ z x + φ x • z := by simp [P]
  conv_lhs => rw [hx]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hz, mul_one, Real.norm_eq_abs]

lemma norm_le_M (hz : ‖z‖ = 1) (x : E) : ‖x‖ ≤ 2 * M φ z T x := by
  have := norm_le_norm_P_add (φ := φ) hz x
  unfold M
  linarith [le_max_left |φ x| ‖P φ z x‖, le_max_right |φ x| ‖P φ z x‖, norm_nonneg (T x)]

/-- The body `{M ≤ c}`. -/
def W (c : ℝ) : Set E := {x | M φ z T x ≤ c}

lemma frontier_W {c : ℝ} {x : E} (hx : x ∈ frontier (W T c (φ := φ) (z := z))) :
    M φ z T x = c :=
  frontier_le_subset_eq (continuous_M φ z T) continuous_const hx

lemma mem_frontier_W {c : ℝ} (hc : 0 < c) {x : E} (hx : M φ z T x = c) :
    x ∈ frontier (W T c (φ := φ) (z := z)) := by
  refine ⟨subset_closure (show M φ z T x ≤ c by rw [hx]), fun hint ↦ ?_⟩
  have ht : Tendsto (fun t : ℝ ↦ t • x) (𝓝[>] 1) (𝓝 x) := by
    have : Tendsto (fun t : ℝ ↦ t • x) (𝓝 1) (𝓝 ((1 : ℝ) • x)) :=
      (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, htW, ht1⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.mp hint)).and
    self_mem_nhdsWithin).exists
  have ht1' : 1 < t := ht1
  have : M φ z T (t • x) = t * c := by rw [M_smul, hx, abs_of_pos (by linarith)]
  have hle : M φ z T (t • x) ≤ c := htW
  nlinarith

lemma isStrictlyConvexBody_W (hz : ‖z‖ = 1) (hT : Function.Injective T) {c : ℝ} (hc : 0 < c) :
    IsStrictlyConvexBody (W T c (φ := φ) (z := z)) := by
  refine ⟨?_, isClosed_le (continuous_M φ z T) continuous_const, ?_, ⟨0, ?_⟩, ?_⟩
  · intro x hx y hy a b ha hb hab
    change M φ z T (a • x + b • y) ≤ c
    calc M φ z T (a • x + b • y) ≤ M φ z T (a • x) + M φ z T (b • y) := M_add_le _ _ _ _ _
      _ = a * M φ z T x + b * M φ z T y := by
          rw [M_smul, M_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * c + b * c := by
          have : M φ z T x ≤ c := hx
          have : M φ z T y ≤ c := hy
          nlinarith
      _ = c := by rw [← add_mul, hab, one_mul]
  · refine (Metric.isBounded_closedBall (x := (0 : E)) (r := 2 * c)).subset fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have : M φ z T x ≤ c := hx
    linarith [norm_le_M (φ := φ) T hz x]
  · exact interior_maximal (fun y hy ↦ le_of_lt hy)
      (isOpen_lt (continuous_M φ z T) continuous_const)
      (show M φ z T 0 < c by rw [M_zero]; exact hc)
  · intro a ha b hb hab hseg
    have hNa := frontier_W T ha
    have hNb := frontier_W T hb
    have hm : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ segment ℝ a b :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hNm := frontier_W T (hseg hm)
    have hsum : M φ z T (a + b) = 2 * c := by
      have : a + b = (2 : ℝ) • ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by
        rw [smul_add, smul_smul, smul_smul]
        norm_num
      rw [this, M_smul, hNm]
      norm_num
    have hD : ‖T a + T b‖ = ‖T a‖ + ‖T b‖ := by
      have h1 := max_add_le φ z a b
      have h2 := norm_add_le (T a) (T b)
      unfold M at hsum hNa hNb
      rw [map_add T] at hsum
      linarith
    have hTa : T a ≠ 0 := fun h ↦ by
      rw [hT (h.trans (map_zero T).symm), M_zero] at hNa
      linarith
    have hTb : T b ≠ 0 := fun h ↦ by
      rw [hT (h.trans (map_zero T).symm), M_zero] at hNb
      linarith
    obtain ⟨r, hr, hrab⟩ := (sameRay_iff_norm_add.mpr hD).exists_pos_left hTa hTb
    have hb' : b = r • a := by
      have : T (r • a - b) = 0 := by rw [map_sub, map_smul, hrab, sub_self]
      exact (sub_eq_zero.mp (hT (this.trans (map_zero T).symm))).symm
    have hr1 : r = 1 := by
      have := M_smul φ z T r a
      rw [← hb', hNa, hNb, abs_of_pos hr] at this
      have : (r - 1) * c = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hc.ne')
    exact hab (by rw [hb', hr1, one_smul])

end Body

-- ### The counterexample

/-- From a weakly convergent sequence that does not converge in norm, a weakly null sequence of
unit vectors. -/
lemma exists_unit_weaklyNull {x : ℕ → E} {x₀ : E}
    (hw : ∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f x₀)))
    (hn : ¬ Tendsto x atTop (𝓝 x₀)) :
    ∃ w : ℕ → E, (∀ n, ‖w n‖ = 1) ∧
      ∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (w n)) atTop (𝓝 0) := by
  obtain ⟨s, hs, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hfreq' : ∃ᶠ n in atTop, ε ≤ ‖x n - x₀‖ := hfreq.mono fun n hn ↦ by
    by_contra h
    exact hn (hball (by rw [Metric.mem_ball, dist_eq_norm]; linarith))
  obtain ⟨ψ, hψ, hψε⟩ := extraction_of_frequently_atTop hfreq'
  have hpos : ∀ n, 0 < ‖x (ψ n) - x₀‖ := fun n ↦ lt_of_lt_of_le hε (hψε n)
  refine ⟨fun n ↦ ‖x (ψ n) - x₀‖⁻¹ • (x (ψ n) - x₀), fun n ↦ ?_, fun f ↦ ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos n).ne']
  · have h0 : Tendsto (fun n ↦ f (x (ψ n) - x₀)) atTop (𝓝 0) := by
      have := ((hw f).comp hψ.tendsto_atTop).sub_const (f x₀)
      rw [sub_self] at this
      exact this.congr fun n ↦ by simp [Function.comp]
    have h1 : Tendsto (fun n ↦ ε⁻¹ * ‖f (x (ψ n) - x₀)‖) atTop (𝓝 0) := by
      simpa using (h0.norm).const_mul ε⁻¹
    refine squeeze_zero_norm (fun n ↦ ?_) h1
    rw [map_smul, smul_eq_mul, norm_mul, norm_inv, norm_norm]
    gcongr
    exact hψε n

/-- The `if` direction. -/
theorem exists_counterexample [TopologicalSpace.SeparableSpace E] {x : ℕ → E} {x₀ : E}
    (hw : ∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f x₀)))
    (hn : ¬ Tendsto x atTop (𝓝 x₀)) :
    ∃ (W : Set E) (x : ℕ → E) (x₀ : E), IsStrictlyConvexBody W ∧ (∀ n, x n ∈ W) ∧
      x₀ ∈ frontier W ∧ (∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f x₀))) ∧
      ¬ Tendsto x atTop (𝓝 x₀) := by
  obtain ⟨w, hw1, hw0⟩ := exists_unit_weaklyNull hw hn
  obtain ⟨T, hT, hTw⟩ := exists_injective_toLp2 (E := E)
  set z := w 0
  have hz : ‖z‖ = 1 := hw1 0
  obtain ⟨φ, hφ, hφz⟩ := exists_dual_vector'' ℝ z
  rw [RCLike.ofReal_real_eq_id, id, hz] at hφz
  -- the sequence `u`
  set u : ℕ → E := fun n ↦ (1 / 2 : ℝ) • P φ z (w n) with hu_def
  have hφP : ∀ v, φ (P φ z v) = 0 := fun v ↦ by simp [P, hφz]
  have hφu : ∀ n, φ (u n) = 0 := fun n ↦ by simp [hu_def, hφP]
  have hPu : ∀ n, P φ z (u n) = u n := fun n ↦ by simp [P, hφu]
  have hPz : P φ z z = 0 := by simp [P, hφz]
  have hφv : ∀ v, |φ v| ≤ ‖v‖ := StrongDual.abs_apply_le_of_norm_le hφ
  have hnormP : ∀ v, ‖P φ z v‖ ≤ ‖v‖ + |φ v| := fun v ↦ by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hz, mul_one, Real.norm_eq_abs]
  have hu1 : ∀ n, ‖u n‖ ≤ 1 := fun n ↦ by
    have h1 := hnormP (w n)
    have h2 := hφv (w n)
    rw [hw1 n] at h1 h2
    rw [hu_def, norm_smul]
    norm_num
    linarith
  have hu_low : ∀ n, (1 - |φ (w n)|) / 2 ≤ ‖u n‖ := fun n ↦ by
    have h := norm_le_norm_P_add (φ := φ) hz (w n)
    rw [hw1 n] at h
    rw [hu_def, norm_smul]
    norm_num
    linarith
  have hu0 : ∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (u n)) atTop (𝓝 0) := fun f ↦ by
    have := ((hw0 f).sub ((hw0 φ).mul_const (f z))).const_mul (1 / 2 : ℝ)
    simp only [zero_mul, sub_zero, mul_zero] at this
    refine this.congr fun n ↦ ?_
    simp [hu_def, P, map_sub, map_smul]
  -- the points `y n` and the norm `M`
  set y : ℕ → E := fun n ↦ z + u n with hy_def
  have hMy : ∀ n, M φ z T (y n) = 1 + ‖T z + T (u n)‖ := fun n ↦ by
    have h1 : φ (y n) = 1 := by simp [hy_def, hφz, hφu]
    have h2 : P φ z (y n) = u n := by rw [hy_def, P_add, hPz, hPu, zero_add]
    simp only [M, h1, h2, abs_one]
    rw [max_eq_left (hu1 n), show y n = z + u n from rfl, map_add]
  have hMz : M φ z T z = 1 + ‖T z‖ := by simp [M, hφz, hPz]
  set c := M φ z T z with hc_def
  have hc : 0 < c := by rw [hMz]; positivity
  have hMy_pos : ∀ n, 0 < M φ z T (y n) := fun n ↦ by rw [hMy]; positivity
  have hMy_lim : Tendsto (fun n ↦ M φ z T (y n)) atTop (𝓝 c) := by
    simp_rw [hMy, hMz]
    have := ((tendsto_const_nhds (x := T z)).add (hTw u hu1 hu0)).norm.const_add 1
    rwa [add_zero] at this
  have hratio : Tendsto (fun n ↦ c / M φ z T (y n)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := c) (f := atTop)).div hMy_lim hc.ne'
    rwa [div_self hc.ne'] at this
  refine ⟨W T c (φ := φ) (z := z), fun n ↦ (c / M φ z T (y n)) • y n, z,
    isStrictlyConvexBody_W T hz hT hc, fun n ↦ ?_, mem_frontier_W T hc rfl, fun f ↦ ?_, ?_⟩
  · change M φ z T ((c / M φ z T (y n)) • y n) ≤ c
    rw [M_smul, abs_of_pos (div_pos hc (hMy_pos n)), div_mul_cancel₀ _ (hMy_pos n).ne']
  · have := hratio.mul (tendsto_const_nhds (x := f z)|>.add (hu0 f))
    simp only [one_mul, add_zero] at this
    refine this.congr fun n ↦ ?_
    simp [hy_def, map_add, map_smul, mul_add]
  · intro hlim
    have hP : Tendsto (fun n ↦ P φ z ((c / M φ z T (y n)) • y n)) atTop (𝓝 0) := by
      have := ((continuous_P φ z).tendsto z).comp hlim
      rwa [hPz] at this
    have hPx : ∀ n, P φ z ((c / M φ z T (y n)) • y n) = (c / M φ z T (y n)) • u n := fun n ↦ by
      rw [P_smul, hy_def, P_add, hPz, hPu, zero_add]
    simp_rw [hPx] at hP
    have hinv : Tendsto (fun n ↦ M φ z T (y n) / c) atTop (𝓝 1) := by
      have := hMy_lim.div_const c
      rwa [div_self hc.ne'] at this
    have hu_lim : Tendsto u atTop (𝓝 0) := by
      have := hinv.smul hP
      rw [smul_zero] at this
      refine this.congr fun n ↦ ?_
      rw [smul_smul, div_mul_div_comm, mul_comm (M φ z T (y n)) c,
        div_self (mul_pos hc (hMy_pos n)).ne', one_smul]
    have hlow : Tendsto (fun n ↦ (1 - |φ (w n)|) / 2) atTop (𝓝 ((1 - |0|) / 2)) :=
      (((hw0 φ).abs).const_sub 1).div_const 2
    have := le_of_tendsto_of_tendsto' hlow (tendsto_norm_zero.comp hu_lim) hu_low
    norm_num at this

/-- Proof of the second question for separable spaces. -/
theorem scottish_book_89_other_spaces :
    type_of% @ScottishBook89.scottish_book_89.variants.other_spaces := by
  intro E _ _ _
  constructor
  · rintro ⟨W, x, x₀, -, -, -, hw, hn⟩
    exact ⟨x, x₀, hw, hn⟩
  · rintro ⟨x, x₀, hw, hn⟩
    exact exists_counterexample hw hn

end Funktor.ScottishBook89.OtherSpaces
