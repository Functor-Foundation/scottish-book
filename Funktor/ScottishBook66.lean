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
import FormalConjectures.ScottishBook.«66»

/-!
# Scottish Book Problem 66: second partial derivatives without the mixed one

Proof of `ScottishBook66.scottish_book_66`, after the idea of Mykhaylyuk and Plichko (Colloq. Math.
141 (2015), arXiv:1508.06909), with our own simplifications:

* Windows `Wₙ = ball (q n) (ρₙ)` (possibly empty, `ρₙ ≥ 0`) around a dense sequence of `[0, 1]`,
  chosen greedily so that the closures of the nonempty ones are disjoint and `Σ 2ρₙ < 1`; every
  point of `B = (0, 1) \ ⋃ Wₙ` is a limit of windows with arbitrarily large indices (`accum`:
  otherwise it would lie in two disjoint closed windows).
* In window `n` two disjoint bumps `ψ₁ₙ`, `ψ₂ₙ` and
  `f(x, y) = Σₙ εₙ (sin (x/εₙ) ψ₁ₙ(y) + cos (x/εₙ) ψ₂ₙ(y))` with `εₙ = ρₙ² 2⁻ⁿ`.
* For fixed `y` at most one term is nonzero, so `f(·, y)` is smooth; for fixed `x` the series of
  first and second `y`-derivatives converge uniformly (`hasDerivAt_tsum`).
* `∂ₓf(x, ·)` vanishes on `B` but equals `cos (x/εₙ)` and `-sin (x/εₙ)` at the bump centres of the
  windows near a point of `B`; one of these has modulus at least `1/√2`, so `∂ₓf(x, ·)` is not
  continuous at any point of `B`, for every `x` (the pair `sin`, `cos` replaces the measure argument
  of the source), and `ℝ × B` has positive measure.
-/

open Metric Set Filter Topology

namespace Funktor.ScottishBook66

/-- A dense sequence in `[0, 1]`. -/
noncomputable def q (n : ℕ) : ℝ := (TopologicalSpace.denseSeq (Icc (0 : ℝ) 1) n : ℝ)

lemma q_mem (n : ℕ) : q n ∈ Icc (0 : ℝ) 1 := (TopologicalSpace.denseSeq (Icc (0 : ℝ) 1) n).2

/-- Greedy radii: window `n` avoids the closures of the earlier windows. -/
noncomputable def rho (n : ℕ) : ℝ :=
  max 0 (min ((1 / 2) ^ n / 100)
    ((if h : n = 0 then 1 else
      (Finset.range n).attach.inf' (by simp [Finset.attach_nonempty_iff]; omega)
        fun m ↦ dist (q n) (q m) - rho m) / 2))
termination_by n
decreasing_by exact Finset.mem_range.1 m.2

lemma rho_eq (n : ℕ) : rho n = max 0 (min ((1 / 2) ^ n / 100)
    ((if h : n = 0 then 1 else
      (Finset.range n).attach.inf' (by simp [Finset.attach_nonempty_iff]; omega)
        fun m ↦ dist (q n) (q m) - rho m) / 2)) := by
  rw [rho]

lemma rho_nonneg (n : ℕ) : 0 ≤ rho n := by rw [rho_eq]; exact le_max_left _ _

lemma rho_le (n : ℕ) : rho n ≤ (1 / 2) ^ n / 100 := by
  rw [rho_eq]; exact max_le (by positivity) (min_le_left _ _)

lemma sep_of_pos {m n : ℕ} (hmn : m < n) (hn : 0 < rho n) :
    rho m + 2 * rho n ≤ dist (q n) (q m) := by
  have hn0 : n ≠ 0 := by omega
  have h := rho_eq n
  rw [dif_neg hn0] at h
  set I := (Finset.range n).attach.inf' (by simp [Finset.attach_nonempty_iff]; omega)
    fun m ↦ dist (q n) (q m) - rho m with hI
  have hle : rho n ≤ I / 2 := by
    rcases le_total (min ((1 / 2 : ℝ) ^ n / 100) (I / 2)) 0 with h' | h'
    · rw [max_eq_left h'] at h; linarith
    · rw [h, max_eq_right h']; exact min_le_right _ _
  have hinf := Finset.inf'_le (fun m : {x // x ∈ Finset.range n} ↦ dist (q n) (q m) - rho m)
    (Finset.mem_attach _ ⟨m, Finset.mem_range.2 hmn⟩)
  linarith

lemma covered_of_eq_zero {n : ℕ} (hn : rho n = 0) : ∃ m < n, dist (q n) (q m) ≤ rho m := by
  have h := rho_eq n
  rw [hn] at h
  by_cases hn0 : n = 0
  · subst hn0
    simp only [dif_pos] at h
    have : (0 : ℝ) < min ((1 / 2) ^ 0 / 100) (1 / 2) := by norm_num
    linarith [le_max_right 0 (min ((1 / 2 : ℝ) ^ 0 / 100) (1 / 2))]
  rw [dif_neg hn0] at h
  set I := (Finset.range n).attach.inf' (by simp [Finset.attach_nonempty_iff]; omega)
    fun m ↦ dist (q n) (q m) - rho m with hI
  have hpos : (0 : ℝ) < (1 / 2) ^ n / 100 := by positivity
  have hI0 : I ≤ 0 := by
    by_contra hc
    have : 0 < min ((1 / 2) ^ n / 100) (I / 2) := lt_min hpos (by linarith)
    linarith [le_max_right 0 (min ((1 / 2 : ℝ) ^ n / 100) (I / 2))]
  obtain ⟨⟨m, hm⟩, -, hmI⟩ := Finset.exists_mem_eq_inf' (s := (Finset.range n).attach)
    (by simp [Finset.attach_nonempty_iff]; omega) (fun m ↦ dist (q n) (q m) - rho m)
  refine ⟨m, Finset.mem_range.1 hm, ?_⟩
  have : dist (q n) (q m) - rho m ≤ 0 := by rw [← hmI]; exact hI0
  linarith

lemma covered (n : ℕ) : ∃ m ≤ n, 0 < rho m ∧ dist (q n) (q m) ≤ rho m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (rho_nonneg n).lt_or_eq with h | h
    · exact ⟨n, le_rfl, h, by rw [dist_self]; exact h.le⟩
    obtain ⟨m, hmn, hd⟩ := covered_of_eq_zero h.symm
    rcases (rho_nonneg m).lt_or_eq with hm | hm
    · exact ⟨m, hmn.le, hm, hd⟩
    · rw [← hm] at hd
      have hq : q n = q m := dist_le_zero.1 hd
      obtain ⟨m', hm', hpos, hd'⟩ := ih m hmn
      exact ⟨m', hm'.trans hmn.le, hpos, by rw [hq]; exact hd'⟩

lemma disjoint_closedBall {m n : ℕ} (hmn : m ≠ n) (hm : 0 < rho m) (hn : 0 < rho n) :
    Disjoint (closedBall (q m) (rho m)) (closedBall (q n) (rho n)) := by
  rcases lt_or_gt_of_ne hmn with h | h
  · apply closedBall_disjoint_closedBall
    have := sep_of_pos h hn
    rw [dist_comm]; linarith
  · apply closedBall_disjoint_closedBall
    have := sep_of_pos h hm
    linarith

lemma exists_q_near {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, dist (q n) z < ε := by
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ) 1)).exists_dist_lt
    (⟨z, hz⟩ : Icc (0 : ℝ) 1) hε
  exact ⟨n, by rw [dist_comm]; exact hn⟩

/-- The finite union of the closed windows with index below `N`. -/
def closedUnion (N : ℕ) (S : Finset ℕ) : Set ℝ :=
  ⋃ m ∈ S, ⋃ (_ : m < N ∧ 0 < rho m), closedBall (q m) (rho m)

lemma isClosed_closedUnion (N : ℕ) (S : Finset ℕ) : IsClosed (closedUnion N S) :=
  isClosed_biUnion_finset fun _ _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall

/-- **Accumulation.** Every point of `(0, 1)` outside all windows is a limit of windows with
arbitrarily large indices. -/
lemma accum {y₀ : ℝ} (hy : y₀ ∈ Ioo (0 : ℝ) 1) (hB : ∀ n, y₀ ∉ ball (q n) (rho n)) {δ : ℝ}
    (hδ : 0 < δ) (N : ℕ) : ∃ n ≥ N, 0 < rho n ∧ dist (q n) y₀ < δ := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  obtain ⟨N', hN'⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 50 * δ)
    (by norm_num : (1 / 2 : ℝ) < 1)
  set M := max N N'
  have hfar : ∀ n ≥ M, 0 < rho n → ∀ z, dist z y₀ < δ / 2 → z ∉ closedBall (q n) (rho n) := by
    intro n hn hpos z hz hzb
    have h1 := hcon n (le_trans (le_max_left _ _) hn) hpos
    have h2 : rho n < δ / 2 := by
      have := rho_le n
      have h3 : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ N' :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right _ _) hn)
      linarith
    rw [mem_closedBall] at hzb
    linarith [dist_triangle (q n) z y₀, dist_comm z (q n)]
  set F := closedUnion M (Finset.range M)
  -- every point of `[0, 1]` near `y₀` is in `F`
  have hF : ∀ z ∈ Icc (0 : ℝ) 1, dist z y₀ < δ / 2 → z ∈ F := by
    intro z hz hzd
    by_contra hzF
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isClosed_closedUnion M _).isOpen_compl z hzF
    obtain ⟨n, hn⟩ := exists_q_near hz (lt_min hε (by linarith : 0 < δ / 2 - dist z y₀))
    have hnd : dist (q n) y₀ < δ / 2 := by
      linarith [dist_triangle (q n) z y₀, min_le_right ε (δ / 2 - dist z y₀)]
    obtain ⟨m, hmn, hm, hdm⟩ := covered n
    have hmM : m < M := by
      by_contra hmM
      exact hfar m (not_lt.1 hmM) hm (q n) hnd (by rw [mem_closedBall]; exact hdm)
    exact hball (lt_of_lt_of_le hn (min_le_left _ _))
      (mem_biUnion (Finset.mem_range.2 hmM) (mem_iUnion.2 ⟨⟨hmM, hm⟩, by
        rw [mem_closedBall]; exact hdm⟩))
  have hy₀ := hF y₀ (Ioo_subset_Icc_self hy) (by rw [dist_self]; linarith)
  obtain ⟨m₀, hm₀S, hm₀⟩ := mem_iUnion₂.1 hy₀
  obtain ⟨⟨hm₀N, hm₀pos⟩, hm₀b⟩ := mem_iUnion.1 hm₀
  have hedge : dist y₀ (q m₀) = rho m₀ := by
    have h1 := mem_closedBall.1 hm₀b
    have h2 : ¬ dist y₀ (q m₀) < rho m₀ := hB m₀
    linarith
  -- points just outside the window `m₀`
  set u := (y₀ - q m₀) / rho m₀
  have hu : |u| = 1 := by
    rw [abs_div, abs_of_pos hm₀pos, ← Real.dist_eq, hedge, div_self hm₀pos.ne']
  set c := min (δ / 2) (min y₀ (1 - y₀))
  have hc : 0 < c := lt_min (by linarith) (lt_min hy.1 (by linarith [hy.2]))
  set z : ℕ → ℝ := fun k ↦ y₀ + c / ((k + 2 : ℕ) : ℝ) * u
  have hzt : Tendsto z atTop (𝓝 y₀) := by
    have h0 : Tendsto (fun k : ℕ ↦ c / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 2)
    have h1 := (tendsto_const_nhds (x := y₀)).add (h0.mul_const u)
    simp only [zero_mul, add_zero] at h1
    exact h1
  set G := closedUnion M (Finset.range M \ {m₀})
  have hzG : ∀ k, z k ∈ G := by
    intro k
    set s := c / ((k + 2 : ℕ) : ℝ) with hs
    have hs0 : 0 < s := by positivity
    have hsc : s < c := by
      rw [hs, div_lt_iff₀ (by positivity)]
      have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
      nlinarith
    have hzy : dist (z k) y₀ = s := by
      rw [Real.dist_eq]
      show |y₀ + s * u - y₀| = s
      rw [add_sub_cancel_left, abs_mul, hu, mul_one, abs_of_pos hs0]
    have hcd : c ≤ δ / 2 := min_le_left _ _
    have hcy : c ≤ y₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hcy' : c ≤ 1 - y₀ := (min_le_right _ _).trans (min_le_right _ _)
    have hzI : z k ∈ Icc (0 : ℝ) 1 := by
      rw [Real.dist_eq] at hzy
      constructor <;> cases abs_cases (z k - y₀) <;> linarith
    have hzF := hF (z k) hzI (by rw [hzy]; linarith)
    obtain ⟨m, hmS, hm⟩ := mem_iUnion₂.1 hzF
    obtain ⟨⟨hmM, hmpos⟩, hmb⟩ := mem_iUnion.1 hm
    have hne : m ≠ m₀ := by
      rintro rfl
      have hd : dist (z k) (q m) = rho m + s := by
        have hru : rho m * u = y₀ - q m := by
          simp only [u]; field_simp
        have e : z k - q m = (rho m + s) * u := by
          show y₀ + s * u - q m = (rho m + s) * u
          linear_combination -hru
        rw [Real.dist_eq, e, abs_mul, hu, mul_one, abs_of_pos (by linarith)]
      rw [mem_closedBall, hd] at hmb
      linarith
    exact mem_biUnion (Finset.mem_sdiff.2 ⟨hmS, by simpa using hne⟩)
      (mem_iUnion.2 ⟨⟨hmM, hmpos⟩, hmb⟩)
  have hyG : y₀ ∈ G := (isClosed_closedUnion M _).mem_of_tendsto hzt (Eventually.of_forall hzG)
  obtain ⟨m₁, hm₁S, hm₁⟩ := mem_iUnion₂.1 hyG
  obtain ⟨⟨-, hm₁pos⟩, hm₁b⟩ := mem_iUnion.1 hm₁
  have hne : m₁ ≠ m₀ := by simpa using (Finset.mem_sdiff.1 hm₁S).2
  exact (disjoint_closedBall hne hm₁pos hm₀pos).ne_of_mem hm₁b hm₀b rfl

/- ### The bump -/

/-- A smooth bump on `ℝ`: `1` on `[-1/2, 1/2]`, `0` outside `(-1, 1)`. -/
noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The bump as a function. -/
noncomputable def β : ℝ → ℝ := bump

lemma contDiff_β : ContDiff ℝ 2 β := bump.contDiff

lemma β_zero : β 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])

lemma β_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : β u = 0 :=
  bump.zero_of_le_dist (by simpa [bump, Real.dist_eq] using hu)

lemma differentiable_β : Differentiable ℝ β := contDiff_β.differentiable (by norm_num)

lemma contDiff_deriv_β : ContDiff ℝ 1 (deriv β) :=
  (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) β from contDiff_β)).2.2

lemma differentiable_deriv_β : Differentiable ℝ (deriv β) :=
  contDiff_deriv_β.differentiable (by norm_num)

lemma continuous_deriv_deriv_β : Continuous (deriv (deriv β)) :=
  ((contDiff_succ_iff_deriv.1
    (show ContDiff ℝ (0 + 1) (deriv β) from contDiff_deriv_β)).2.2).continuous

lemma hasCompactSupport_β : HasCompactSupport β := bump.hasCompactSupport

lemma exists_bound_deriv_β : ∃ M, ∀ u, |deriv β u| ≤ M := by
  obtain ⟨C, hC⟩ := contDiff_deriv_β.continuous.bounded_above_of_compact_support
    hasCompactSupport_β.deriv
  exact ⟨C, fun u ↦ by simpa using hC u⟩

lemma exists_bound_deriv_deriv_β : ∃ M, ∀ u, |deriv (deriv β) u| ≤ M := by
  obtain ⟨C, hC⟩ := continuous_deriv_deriv_β.bounded_above_of_compact_support
    hasCompactSupport_β.deriv.deriv
  exact ⟨C, fun u ↦ by simpa using hC u⟩

/- ### The function -/

noncomputable def κ (n : ℕ) : ℝ := if 0 < rho n then 1 else 0
noncomputable def r (n : ℕ) : ℝ := if 0 < rho n then rho n / 4 else 1
noncomputable def ε (n : ℕ) : ℝ := if 0 < rho n then rho n ^ 2 * (1 / 2) ^ n else 1
noncomputable def c₁ (n : ℕ) : ℝ := q n - rho n / 2
noncomputable def c₂ (n : ℕ) : ℝ := q n + rho n / 2

noncomputable def ψ₁ (n : ℕ) (y : ℝ) : ℝ := κ n * β ((y - c₁ n) / r n)
noncomputable def ψ₂ (n : ℕ) (y : ℝ) : ℝ := κ n * β ((y - c₂ n) / r n)

noncomputable def term (n : ℕ) (x y : ℝ) : ℝ :=
  ε n * (Real.sin (x / ε n) * ψ₁ n y + Real.cos (x / ε n) * ψ₂ n y)

/-- The counterexample. -/
noncomputable def f (x y : ℝ) : ℝ := ∑' n, term n x y

lemma r_pos (n : ℕ) : 0 < r n := by
  unfold r; split_ifs with h
  · positivity
  · norm_num

lemma ε_pos (n : ℕ) : 0 < ε n := by
  unfold ε; split_ifs with h
  · positivity
  · norm_num

lemma rho_le_one (n : ℕ) : rho n ≤ 1 / 100 := by
  have := rho_le n
  have h : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma kept_of_ψ_ne {n : ℕ} {y : ℝ} (c : ℝ) (hc : |c - q n| ≤ rho n / 2)
    (h : κ n * β ((y - c) / r n) ≠ 0) : 0 < rho n ∧ y ∈ ball (q n) (rho n) := by
  have hk : 0 < rho n := by
    by_contra hk; apply h; simp [κ, hk]
  refine ⟨hk, ?_⟩
  have hβ : β ((y - c) / r n) ≠ 0 := fun h0 ↦ h (by rw [h0, mul_zero])
  have hlt : |(y - c) / r n| < 1 := by
    by_contra hge; exact hβ (β_eq_zero (not_lt.1 hge))
  have hr : r n = rho n / 4 := by simp [r, hk]
  have hr4 : 0 < rho n / 4 := by positivity
  rw [hr, abs_div, abs_of_pos hr4, div_lt_one hr4] at hlt
  rw [mem_ball, Real.dist_eq]
  calc |y - q n| ≤ |y - c| + |c - q n| := by
        rw [show y - q n = (y - c) + (c - q n) by ring]; exact abs_add_le _ _
    _ < rho n / 4 + rho n / 2 := by linarith
    _ ≤ rho n := by linarith

lemma kept_of_term_ne {n : ℕ} {x y : ℝ} (h : term n x y ≠ 0) :
    0 < rho n ∧ y ∈ ball (q n) (rho n) := by
  by_cases h1 : ψ₁ n y = 0
  · by_cases h2 : ψ₂ n y = 0
    · exact absurd (by simp [term, h1, h2]) h
    · exact kept_of_ψ_ne (c₂ n) (by
        simp only [c₂, add_sub_cancel_left]
        exact (abs_of_nonneg (by linarith [rho_nonneg n])).le) h2
  · exact kept_of_ψ_ne (c₁ n) (by
      simp only [c₁, sub_sub_cancel_left, abs_neg]
      exact (abs_of_nonneg (by linarith [rho_nonneg n])).le) h1

lemma eq_of_mem_balls {m n : ℕ} {y : ℝ} (hm : 0 < rho m ∧ y ∈ ball (q m) (rho m))
    (hn : 0 < rho n ∧ y ∈ ball (q n) (rho n)) : m = n := by
  by_contra hmn
  exact (disjoint_closedBall hmn hm.1 hn.1).ne_of_mem (ball_subset_closedBall hm.2)
    (ball_subset_closedBall hn.2) rfl

lemma f_eq_term {n : ℕ} {y : ℝ} (hn : 0 < rho n ∧ y ∈ ball (q n) (rho n)) (x : ℝ) :
    f x y = term n x y := by
  refine tsum_eq_single n fun m hmn ↦ ?_
  by_contra h
  exact hmn (eq_of_mem_balls (kept_of_term_ne h) hn)

lemma f_eq_zero {y : ℝ} (hy : ∀ n, ¬ (0 < rho n ∧ y ∈ ball (q n) (rho n))) (x : ℝ) :
    f x y = 0 := by
  have : ∀ n, term n x y = 0 := fun n ↦ by
    by_contra h; exact hy n (kept_of_term_ne h)
  simp [f, this]

/-- In `x`, `f` is a single smooth term (or zero). -/
lemma contDiff_f_x (y : ℝ) : ContDiff ℝ 2 (fun s ↦ f s y) := by
  by_cases h : ∃ n, 0 < rho n ∧ y ∈ ball (q n) (rho n)
  · obtain ⟨n, hn⟩ := h
    have : (fun s ↦ f s y) = fun s ↦ term n s y := funext fun s ↦ f_eq_term hn s
    rw [this]; unfold term; fun_prop
  · simp only [not_exists, not_and] at h
    have : (fun s ↦ f s y) = fun _ ↦ 0 := funext fun s ↦ f_eq_zero (fun n hn ↦ by
      exact absurd hn.2 (h n hn.1)) s
    rw [this]; exact contDiff_const

/- ### Derivatives in `y` -/

lemma κ_nonneg (n : ℕ) : 0 ≤ κ n := by unfold κ; split_ifs <;> norm_num

lemma κ_le_one (n : ℕ) : κ n ≤ 1 := by unfold κ; split_ifs <;> norm_num

lemma κε_div_r (n : ℕ) : κ n * ε n / r n ≤ (1 / 2) ^ n := by
  unfold κ ε r
  split_ifs with h
  · have h1 := rho_le_one n
    rw [one_mul, div_le_iff₀ (by positivity)]
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    nlinarith [mul_pos h this]
  · simp

lemma κε_div_r_sq (n : ℕ) : κ n * ε n / r n ^ 2 ≤ 16 * (1 / 2) ^ n := by
  unfold κ ε r
  split_ifs with h
  · rw [one_mul, div_le_iff₀ (by positivity)]; ring_nf; rfl
  · simp

lemma κε_le (n : ℕ) : κ n * ε n ≤ (1 / 2) ^ n := by
  unfold κ ε
  split_ifs with h
  · have h1 := rho_le_one n
    have h0 := rho_nonneg n
    rw [one_mul]
    have : rho n ^ 2 ≤ 1 := by nlinarith
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    nlinarith
  · simp

lemma abs_β_le (u : ℝ) : |β u| ≤ 1 := by
  show |bump u| ≤ 1
  rw [abs_of_nonneg bump.nonneg]; exact bump.le_one

lemma hasDerivAt_bump (c : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt (fun y ↦ κ n * β ((y - c) / r n)) (κ n * deriv β ((y - c) / r n) / r n) y := by
  have h1 : HasDerivAt (fun y ↦ (y - c) / r n) (1 / r n) y :=
    ((hasDerivAt_id y).sub_const c).div_const (r n)
  have := ((differentiable_β _).hasDerivAt.comp y h1).const_mul (κ n)
  exact this.congr_deriv (by ring)

lemma hasDerivAt_bump' (c : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt (fun y ↦ κ n * deriv β ((y - c) / r n) / r n)
      (κ n * deriv (deriv β) ((y - c) / r n) / r n ^ 2) y := by
  have h1 : HasDerivAt (fun y ↦ (y - c) / r n) (1 / r n) y :=
    ((hasDerivAt_id y).sub_const c).div_const (r n)
  have := (((differentiable_deriv_β _).hasDerivAt.comp y h1).const_mul (κ n)).div_const (r n)
  exact this.congr_deriv (by ring)

/-- The first `y`-derivative of the `n`-th term. -/
noncomputable def term' (n : ℕ) (x y : ℝ) : ℝ :=
  ε n * (Real.sin (x / ε n) * (κ n * deriv β ((y - c₁ n) / r n) / r n) +
    Real.cos (x / ε n) * (κ n * deriv β ((y - c₂ n) / r n) / r n))

/-- The second `y`-derivative of the `n`-th term. -/
noncomputable def term'' (n : ℕ) (x y : ℝ) : ℝ :=
  ε n * (Real.sin (x / ε n) * (κ n * deriv (deriv β) ((y - c₁ n) / r n) / r n ^ 2) +
    Real.cos (x / ε n) * (κ n * deriv (deriv β) ((y - c₂ n) / r n) / r n ^ 2))

lemma hasDerivAt_term (n : ℕ) (x y : ℝ) : HasDerivAt (term n x) (term' n x y) y := by
  have := (((hasDerivAt_bump (c₁ n) n y).const_mul (Real.sin (x / ε n))).add
    ((hasDerivAt_bump (c₂ n) n y).const_mul (Real.cos (x / ε n)))).const_mul (ε n)
  exact this

lemma hasDerivAt_term' (n : ℕ) (x y : ℝ) : HasDerivAt (term' n x) (term'' n x y) y := by
  have := (((hasDerivAt_bump' (c₁ n) n y).const_mul (Real.sin (x / ε n))).add
    ((hasDerivAt_bump' (c₂ n) n y).const_mul (Real.cos (x / ε n)))).const_mul (ε n)
  exact this

lemma abs_sc_le (a b u v : ℝ) (A : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hu : |u| ≤ A)
    (hv : |v| ≤ A) : |a * u + b * v| ≤ 2 * A := by
  calc |a * u + b * v| ≤ |a| * |u| + |b| * |v| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 * A + 1 * A := by
        have hA : 0 ≤ A := (abs_nonneg _).trans hu
        nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg u, abs_nonneg v]
    _ = 2 * A := by ring

lemma bound_term (n : ℕ) (x y : ℝ) : |term n x y| ≤ 2 * (1 / 2) ^ n := by
  have hε := ε_pos n
  have hκ := κ_nonneg n
  have h1 : ∀ c, |κ n * β ((y - c) / r n)| ≤ κ n := fun c ↦ by
    rw [abs_mul, abs_of_nonneg hκ]
    calc κ n * |β _| ≤ κ n * 1 := by gcongr; exact abs_β_le _
      _ = κ n := mul_one _
  unfold term
  rw [abs_mul, abs_of_pos hε]
  calc ε n * |Real.sin (x / ε n) * ψ₁ n y + Real.cos (x / ε n) * ψ₂ n y|
      ≤ ε n * (2 * κ n) := by
        gcongr
        exact abs_sc_le _ _ _ _ _ (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (h1 _) (h1 _)
    _ = 2 * (κ n * ε n) := by ring
    _ ≤ 2 * (1 / 2) ^ n := by gcongr; exact κε_le n

lemma bound_term' {M : ℝ} (hM : ∀ u, |deriv β u| ≤ M) (n : ℕ) (x y : ℝ) :
    |term' n x y| ≤ 2 * M * (1 / 2) ^ n := by
  have hε := ε_pos n
  have hκ := κ_nonneg n
  have hr := r_pos n
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h1 : ∀ c, |κ n * deriv β ((y - c) / r n) / r n| ≤ κ n * M / r n := fun c ↦ by
    rw [abs_div, abs_mul, abs_of_nonneg hκ, abs_of_pos hr]
    gcongr; exact hM _
  unfold term'
  rw [abs_mul, abs_of_pos hε]
  calc ε n * |_| ≤ ε n * (2 * (κ n * M / r n)) := by
        gcongr
        exact abs_sc_le _ _ _ _ _ (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (h1 _) (h1 _)
    _ = 2 * M * (κ n * ε n / r n) := by ring
    _ ≤ 2 * M * (1 / 2) ^ n := by gcongr; exact κε_div_r n

lemma bound_term'' {M : ℝ} (hM : ∀ u, |deriv (deriv β) u| ≤ M) (n : ℕ) (x y : ℝ) :
    |term'' n x y| ≤ 32 * M * (1 / 2) ^ n := by
  have hε := ε_pos n
  have hκ := κ_nonneg n
  have hr := r_pos n
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h1 : ∀ c, |κ n * deriv (deriv β) ((y - c) / r n) / r n ^ 2| ≤ κ n * M / r n ^ 2 :=
    fun c ↦ by
      rw [abs_div, abs_mul, abs_of_nonneg hκ, abs_of_pos (pow_pos hr 2)]
      gcongr; exact hM _
  unfold term''
  rw [abs_mul, abs_of_pos hε]
  calc ε n * |_| ≤ ε n * (2 * (κ n * M / r n ^ 2)) := by
        gcongr
        exact abs_sc_le _ _ _ _ _ (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (h1 _) (h1 _)
    _ = 2 * M * (κ n * ε n / r n ^ 2) := by ring
    _ ≤ 2 * M * (16 * (1 / 2) ^ n) := by gcongr; exact κε_div_r_sq n
    _ = 32 * M * (1 / 2) ^ n := by ring

lemma summable_geom_mul (C : ℝ) : Summable fun n : ℕ ↦ C * (1 / 2 : ℝ) ^ n :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C

lemma hasDerivAt_f_y (x y : ℝ) : HasDerivAt (fun t ↦ f x t) (∑' n, term' n x y) y := by
  obtain ⟨M, hM⟩ := exists_bound_deriv_β
  exact hasDerivAt_tsum (summable_geom_mul (2 * M)) (fun n y ↦ hasDerivAt_term n x y)
    (fun n y ↦ by rw [Real.norm_eq_abs]; exact bound_term' hM n x y)
    (Summable.of_norm_bounded (summable_geom_mul 2) fun n ↦ by
      rw [Real.norm_eq_abs]; exact bound_term n x 0) y

lemma hasDerivAt_f_y' (x y : ℝ) :
    HasDerivAt (fun t ↦ ∑' n, term' n x t) (∑' n, term'' n x y) y := by
  obtain ⟨M, hM⟩ := exists_bound_deriv_deriv_β
  obtain ⟨M', hM'⟩ := exists_bound_deriv_β
  exact hasDerivAt_tsum (summable_geom_mul (32 * M)) (fun n y ↦ hasDerivAt_term' n x y)
    (fun n y ↦ by rw [Real.norm_eq_abs]; exact bound_term'' hM n x y)
    (Summable.of_norm_bounded (summable_geom_mul (2 * M')) fun n ↦ by
      rw [Real.norm_eq_abs]; exact bound_term' hM' n x 0) y

/- ### The four partial derivatives exist -/

lemma diff_x (x y : ℝ) : DifferentiableAt ℝ (fun s ↦ f s y) x :=
  (contDiff_f_x y).differentiable (by norm_num) x

lemma diff_xx (x y : ℝ) : DifferentiableAt ℝ (fun s ↦ deriv (fun s' ↦ f s' y) s) x :=
  ((contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) (fun s ↦ f s y) from
    contDiff_f_x y)).2.2.differentiable (by norm_num)) x

lemma diff_y (x y : ℝ) : DifferentiableAt ℝ (fun t ↦ f x t) y :=
  (hasDerivAt_f_y x y).differentiableAt

lemma diff_yy (x y : ℝ) : DifferentiableAt ℝ (fun t ↦ deriv (fun t' ↦ f x t') t) y := by
  have : (fun t ↦ deriv (fun t' ↦ f x t') t) = fun t ↦ ∑' n, term' n x t :=
    funext fun t ↦ (hasDerivAt_f_y x t).deriv
  rw [this]; exact (hasDerivAt_f_y' x y).differentiableAt

/- ### The mixed derivative fails on `ℝ × B` -/

lemma deriv_at_c {n : ℕ} (hn : 0 < rho n) (x₀ : ℝ) :
    deriv (fun s ↦ f s (c₁ n)) x₀ = Real.cos (x₀ / ε n) ∧
      deriv (fun s ↦ f s (c₂ n)) x₀ = -Real.sin (x₀ / ε n) := by
  have hκ : κ n = 1 := by simp [κ, hn]
  have hr : r n = rho n / 4 := by simp [r, hn]
  have hε := ε_pos n
  have hmem1 : 0 < rho n ∧ c₁ n ∈ ball (q n) (rho n) := ⟨hn, by
    rw [mem_ball, Real.dist_eq, c₁, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
    linarith⟩
  have hmem2 : 0 < rho n ∧ c₂ n ∈ ball (q n) (rho n) := ⟨hn, by
    rw [mem_ball, Real.dist_eq, c₂, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith⟩
  have h11 : ψ₁ n (c₁ n) = 1 := by simp [ψ₁, hκ, β_zero]
  have h12 : ψ₂ n (c₁ n) = 0 := by
    rw [ψ₂, hκ, one_mul]; apply β_eq_zero
    rw [hr, c₁, c₂, show q n - rho n / 2 - (q n + rho n / 2) = -rho n by ring, neg_div,
      abs_neg, abs_of_pos (by positivity), le_div_iff₀ (by positivity)]
    linarith
  have h21 : ψ₁ n (c₂ n) = 0 := by
    rw [ψ₁, hκ, one_mul]; apply β_eq_zero
    rw [hr, c₁, c₂, show q n + rho n / 2 - (q n - rho n / 2) = rho n by ring,
      abs_of_pos (by positivity), le_div_iff₀ (by positivity)]
    linarith
  have h22 : ψ₂ n (c₂ n) = 1 := by simp [ψ₂, hκ, β_zero]
  constructor
  · have e : (fun s ↦ f s (c₁ n)) = fun s ↦ ε n * Real.sin (s / ε n) := by
      funext s; rw [f_eq_term hmem1, term, h11, h12]; ring
    rw [e]
    have : HasDerivAt (fun s ↦ ε n * Real.sin (s / ε n))
        (ε n * (Real.cos (x₀ / ε n) * (1 / ε n))) x₀ :=
      (((hasDerivAt_id' x₀).div_const (ε n)).sin).const_mul (ε n)
    rw [this.deriv]; field_simp
  · have e : (fun s ↦ f s (c₂ n)) = fun s ↦ ε n * Real.cos (s / ε n) := by
      funext s; rw [f_eq_term hmem2, term, h21, h22]; ring
    rw [e]
    have : HasDerivAt (fun s ↦ ε n * Real.cos (s / ε n))
        (ε n * (-Real.sin (x₀ / ε n) * (1 / ε n))) x₀ :=
      (((hasDerivAt_id' x₀).div_const (ε n)).cos).const_mul (ε n)
    rw [this.deriv]; field_simp

lemma not_mixed (x₀ : ℝ) {y₀ : ℝ} (hy : y₀ ∈ Ioo (0 : ℝ) 1) (hB : ∀ n, y₀ ∉ ball (q n) (rho n)) :
    ¬ DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ f s t) x₀) y₀ := by
  intro hd
  have h0 : deriv (fun s ↦ f s y₀) x₀ = 0 := by
    have : (fun s ↦ f s y₀) = fun _ ↦ 0 := funext fun s ↦ f_eq_zero (fun n hn ↦ hB n hn.2) s
    rw [this, deriv_const]
  obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.1 hd.continuousAt (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 50 * η)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨n, hnN, hn, hdist⟩ := accum hy hB (half_pos hη) N
  have hρ : rho n < η / 2 := by
    have := rho_le n
    have h3 : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hnN
    linarith
  obtain ⟨hc1, hc2⟩ := deriv_at_c hn x₀
  have d1 : dist (c₁ n) y₀ < η := by
    have : dist (c₁ n) (q n) = rho n / 2 := by
      rw [Real.dist_eq, c₁, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
    linarith [dist_triangle (c₁ n) (q n) y₀]
  have d2 : dist (c₂ n) y₀ < η := by
    have : dist (c₂ n) (q n) = rho n / 2 := by
      rw [Real.dist_eq, c₂, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith [dist_triangle (c₂ n) (q n) y₀]
  have e1 := hηc d1
  have e2 := hηc d2
  rw [hc1, h0, Real.dist_eq, sub_zero] at e1
  rw [hc2, h0, Real.dist_eq, sub_zero, abs_neg] at e2
  have := Real.sin_sq_add_cos_sq (x₀ / ε n)
  nlinarith [abs_nonneg (Real.sin (x₀ / ε n)), abs_nonneg (Real.cos (x₀ / ε n)),
    sq_abs (Real.sin (x₀ / ε n)), sq_abs (Real.cos (x₀ / ε n))]

/- ### The bad set has positive measure -/

/-- Points of `(0, 1)` outside all windows. -/
def B : Set ℝ := {y | y ∈ Ioo (0 : ℝ) 1 ∧ ∀ n, y ∉ ball (q n) (rho n)}

lemma volume_B_pos : 0 < MeasureTheory.volume B := by
  rw [pos_iff_ne_zero]
  intro h0
  have hsub : Ioo (0 : ℝ) 1 ⊆ B ∪ ⋃ n, ball (q n) (rho n) := by
    intro y hy
    by_cases h : ∀ n, y ∉ ball (q n) (rho n)
    · exact Or.inl ⟨hy, h⟩
    · simp only [not_forall, not_not] at h
      obtain ⟨n, hn⟩ := h
      exact Or.inr (mem_iUnion.2 ⟨n, hn⟩)
  have h1 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  have h2 := MeasureTheory.measure_union_le (μ := MeasureTheory.volume) B
    (⋃ n, ball (q n) (rho n))
  have h3 := MeasureTheory.measure_iUnion_le (μ := MeasureTheory.volume)
    fun n ↦ ball (q n) (rho n)
  have hs : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (1 / 50) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have h4 : ∑' n, MeasureTheory.volume (ball (q n) (rho n)) ≤
      ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ n * (1 / 50)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs]
    refine ENNReal.tsum_le_tsum fun n ↦ ?_
    rw [Real.volume_ball]
    apply ENNReal.ofReal_le_ofReal
    have := rho_le n
    linarith
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h4
  rw [Real.volume_Ioo, h0, zero_add] at *
  have : ENNReal.ofReal (1 - 0) ≤ ENNReal.ofReal ((1 - 1 / 2)⁻¹ * (1 / 50)) :=
    h1.trans (h2.trans (h3.trans h4))
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this


theorem scottish_book_66 : type_of% ScottishBook66.scottish_book_66 := by
  refine ⟨f, fun x y ↦ ⟨diff_x x y, diff_y x y, diff_xx x y, diff_yy x y⟩, ?_⟩
  rw [MeasureTheory.ae_iff]
  intro h0
  have hsub : (univ : Set ℝ) ×ˢ B ⊆ {p : ℝ × ℝ | ¬ ScottishBook66.MixedPartialExists f p.1 p.2} :=
    fun p hp ↦ not_mixed p.1 hp.2.1 hp.2.2
  have h1 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  rw [h0, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_univ,
    ENNReal.top_mul volume_B_pos.ne'] at h1
  exact absurd h1 (by simp)

end Funktor.ScottishBook66
