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
import Funktor.P53.Construction

/-!
# Scottish Book Problem 53: the graph of `F` has short arcs

Two close points high above the bottom edge are joined along the straight segment, where `F` is a
finite sum of Lipschitz terms. Two close points near the bottom edge both descend to the bottom edge:
horizontally to a vertical line `x = j / (8 · 4ᵏ)` (cheap, because the amplitude of the only active
term is small), then down that line, on which `F = 0`; then they are joined along the bottom edge,
where `F = 0` too.
-/

open Set Filter Topology ENNReal NNReal ScottishBook53

noncomputable section

namespace Funktor.ScottishBook53

/-- The point `(x, y)` of the plane. -/
def pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

@[simp] theorem pt_zero (x y : ℝ) : pt x y 0 = x := by simp [pt]
@[simp] theorem pt_one (x y : ℝ) : pt x y 1 = y := by simp [pt]

theorem eq_pt (p : EuclideanSpace ℝ (Fin 2)) : p = pt (p 0) (p 1) := by
  ext i; fin_cases i <;> simp [pt]

theorem dist_pt_pt (x y x' y' : ℝ) :
    dist (pt x y) (pt x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

theorem dist_pt_pt_same_y (x x' y : ℝ) : dist (pt x y) (pt x' y) = |x - x'| := by
  rw [dist_pt_pt]; simp [Real.sqrt_sq_eq_abs]

theorem dist_pt_pt_same_x (x y y' : ℝ) : dist (pt x y) (pt x y') = |y - y'| := by
  rw [dist_pt_pt]; simp [Real.sqrt_sq_eq_abs]

theorem pt_mem_unitSquare {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    pt x y ∈ unitSquare := by
  show (pt x y) 0 ∈ Icc (0 : ℝ) 1 ∧ (pt x y) 1 ∈ Icc (0 : ℝ) 1
  simpa using And.intro hx hy

theorem segment_coord {p q u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ segment ℝ p q) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ ∀ i, u i = a * p i + b * q i := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
  exact ⟨a, b, ha, hb, hab, fun i ↦ by simp⟩

theorem segment_subset_unitSquare {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitSquare)
    (hq : q ∈ unitSquare) : segment ℝ p q ⊆ unitSquare := by
  intro u hu
  obtain ⟨a, b, ha, hb, hab, hu⟩ := segment_coord hu
  obtain ⟨⟨hp0, hp0'⟩, hp1, hp1'⟩ := hp
  obtain ⟨⟨hq0, hq0'⟩, hq1, hq1'⟩ := hq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [hu] <;> nlinarith

theorem lipschitzOnWith_of_abs_le {α : Type*} [PseudoMetricSpace α] {f : α → ℝ} {s : Set α}
    (C : ℝ) (h : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ C * dist x y) :
    LipschitzOnWith C.toNNReal f s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [Real.dist_eq, Real.coe_toNNReal']
    exact (h x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

theorem joinIn_segment' {f : EuclideanSpace ℝ (Fin 2) → ℝ} {p q : EuclideanSpace ℝ (Fin 2)}
    (C : ℝ) (hC : 0 ≤ C) (hseg : segment ℝ p q ⊆ unitSquare)
    (h : ∀ u ∈ segment ℝ p q, ∀ v ∈ segment ℝ p q, |f u - f v| ≤ C * dist u v) :
    JoinedInLength (graphPt f '' unitSquare) (graphPt f p) (graphPt f q)
      (ENNReal.ofReal ((1 + C) * dist p q)) := by
  have := joinIn_segment hseg (lipschitzOnWith_of_abs_le C h)
  rwa [Real.coe_toNNReal C hC] at this

/- ### Where the terms vanish -/

theorem term_eq_zero_of_le {k : ℕ} {p : EuclideanSpace ℝ (Fin 2)} (h : 2 ^ (k + 1) * p 1 ≤ 1) :
    term k p = 0 := by
  simp [term, tent_eq_zero_of_le h]

theorem term_eq_zero_of_ge {k : ℕ} {p : EuclideanSpace ℝ (Fin 2)} (h : 1 ≤ 2 ^ k * p 1) :
    term k p = 0 := by
  simp [term, tent_eq_zero_of_ge h]

theorem two_pow_mul_le {i k : ℕ} (hik : i ≤ k) {y : ℝ} (hy : 0 ≤ y) :
    (2 : ℝ) ^ i * y ≤ 2 ^ k * y :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hik) hy

/-- In the strip `2⁻⁽ᵏ⁺¹⁾ < y ≤ 2⁻ᵏ` only the `k`-th term is active. -/
theorem F_eq_term {k : ℕ} {p : EuclideanSpace ℝ (Fin 2)} (h1 : 1 < 2 ^ (k + 1) * p 1)
    (h2 : 2 ^ k * p 1 ≤ 1) : F p = term k p := by
  have hp : 0 ≤ p 1 := by
    by_contra hneg; push Not at hneg
    have : (2 : ℝ) ^ (k + 1) * p 1 < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  unfold F
  refine tsum_eq_single k fun i hi ↦ ?_
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact term_eq_zero_of_le ((two_pow_mul_le (by omega) hp).trans h2)
  · exact term_eq_zero_of_ge (h1.le.trans (two_pow_mul_le (by omega) hp))

theorem F_eq_zero_of_y_eq_zero {p : EuclideanSpace ℝ (Fin 2)} (h : p 1 = 0) : F p = 0 := by
  have : (fun k ↦ term k p) = fun _ ↦ 0 := funext fun k ↦ term_eq_zero_of_le (by simp [h])
  simp [F, this]

/-- `F` vanishes on the vertical line `x = j / (8 · 4ᵏ)` below height `2⁻ᵏ`. -/
theorem F_eq_zero_vertical {k : ℕ} (j : ℤ) {p : EuclideanSpace ℝ (Fin 2)}
    (hx : p 0 = j / (8 * 4 ^ k)) (hy0 : 0 ≤ p 1) (hy : 2 ^ k * p 1 ≤ 1) : F p = 0 := by
  have : (fun i ↦ term i p) = fun _ ↦ 0 := by
    funext i
    rcases lt_or_ge i k with hlt | hge
    · exact term_eq_zero_of_le ((two_pow_mul_le (by omega) hy0).trans hy)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
      have : 8 * 4 ^ (k + d) * p 0 = ((4 ^ d * j : ℤ) : ℝ) := by
        rw [hx]; push_cast; rw [pow_add]; field_simp
      simp only [term, this, saw_intCast, mul_zero]
  simp [F, this]

/-- Above height `2⁻⁽ᴷ⁺¹⁾` the function `F` is the finite sum `G K`. -/
def G (K : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ∑ i ∈ Finset.range (K + 1), term i p

theorem F_eq_G {K : ℕ} {p : EuclideanSpace ℝ (Fin 2)} (h : 1 ≤ 2 ^ (K + 1) * p 1) :
    F p = G K p := by
  have hp : 0 ≤ p 1 := by
    by_contra hneg; push Not at hneg
    have : (2 : ℝ) ^ (K + 1) * p 1 < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  unfold F G
  refine tsum_eq_sum fun i hi ↦ term_eq_zero_of_ge (h.trans (two_pow_mul_le ?_ hp))
  simp only [Finset.mem_range, not_lt] at hi; omega

theorem abs_G_sub_le (K : ℕ) (p q : EuclideanSpace ℝ (Fin 2)) :
    |G K p - G K q| ≤ (∑ i ∈ Finset.range (K + 1), (2 + 8 * 2 ^ i : ℝ)) * dist p q := by
  unfold G
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ abs_term_sub_le i p q)


/- ### Descent to the bottom edge -/

theorem one_lt_two_pow_mul_of_half_pow_lt {n : ℕ} {y : ℝ} (h : (1 / 2 : ℝ) ^ n < y) :
    1 < 2 ^ n * y := by
  have e : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
  have := mul_lt_mul_of_pos_left h (show (0 : ℝ) < 2 ^ n by positivity)
  linarith

theorem two_pow_mul_le_one_of_le_half_pow {n : ℕ} {y : ℝ} (h : y ≤ (1 / 2 : ℝ) ^ n) :
    2 ^ n * y ≤ 1 := by
  have e : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
  have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 ^ n by positivity)
  linarith

theorem joinIn_self (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ unitSquare) (L : ℝ≥0∞) :
    JoinedInLength (graphPt F '' unitSquare) (graphPt F p) (graphPt F p) L := by
  have := joinIn_segment' (f := F) (p := p) (q := p) 0 le_rfl
    (segment_subset_unitSquare hp hp) (fun u hu v hv ↦ by
      rw [segment_same] at hu hv; rw [hu, hv]; simp)
  exact this.mono (by simp)

/-- A point of the square below height `2⁻ᴷ` is joined to a point of the bottom edge, at most `2⁻ᴷ`
away horizontally, by a curve on the graph of length at most `2 · 2⁻ᴷ`. -/
theorem descent {K : ℕ} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitSquare)
    (hy : 2 ^ K * p 1 < 1) :
    ∃ x' ∈ Icc (0 : ℝ) 1, |x' - p 0| ≤ (2 ^ K)⁻¹ ∧
      JoinedInLength (graphPt F '' unitSquare) (graphPt F p) (graphPt F (pt x' 0))
        (ENNReal.ofReal (2 * (2 ^ K)⁻¹)) := by
  obtain ⟨⟨hp0, hp0'⟩, hp1, hp1'⟩ := hp
  have hpS : p ∈ unitSquare := ⟨⟨hp0, hp0'⟩, hp1, hp1'⟩
  have hK : (0 : ℝ) < (2 ^ K)⁻¹ := by positivity
  rcases eq_or_lt_of_le hp1 with h0 | hpos
  · refine ⟨p 0, ⟨hp0, hp0'⟩, by simp [hK.le], ?_⟩
    have : pt (p 0) 0 = p := by rw [eq_pt p, h0]; simp
    rw [this]
    exact joinIn_self p hpS _
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one hpos hp1' (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hk1' := one_lt_two_pow_mul_of_half_pow_lt hk1
  have hk2' := two_pow_mul_le_one_of_le_half_pow hk2
  have hKk : K ≤ k := by
    by_contra hlt; push Not at hlt
    have := two_pow_mul_le (show k + 1 ≤ K by omega) hp1
    linarith
  set m : ℝ := 8 * 4 ^ k with hm
  have hm0 : 0 < m := by positivity
  set j : ℤ := round (m * p 0) with hj
  set x' : ℝ := j / m with hx'
  -- position of `x'`
  have hsaw : |x' - p 0| = saw (m * p 0) / m := by
    rw [saw, hx', ← hj, show (j : ℝ) / m - p 0 = -((m * p 0 - j) / m) by field_simp; ring,
      abs_neg, abs_div, abs_of_pos hm0]
  have hclose : |x' - p 0| ≤ 1 / (2 * m) := by
    rw [hsaw, div_le_div_iff₀ hm0 (by positivity)]
    nlinarith [saw_le (m * p 0)]
  have h4k : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hKk' : (2 ^ k : ℝ)⁻¹ ≤ (2 ^ K)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hKk)
  have hcost1 : (1 + 8 * 2 ^ k) * (1 / (2 * m)) ≤ (2 ^ k)⁻¹ := by
    rw [hm, h4k]
    field_simp
    nlinarith
  have hx'mem : x' ∈ Icc (0 : ℝ) 1 := by
    have hj0 : (0 : ℝ) ≤ j := by
      rw [hj, round_eq]; exact_mod_cast Int.floor_nonneg.2 (by nlinarith)
    have hjm : (j : ℝ) < m + 1 := by
      rw [hj, round_eq]
      have := Int.floor_le (m * p 0 + 1 / 2)
      nlinarith
    have hmZ : m = ((8 * 4 ^ k : ℤ) : ℝ) := by rw [hm]; push_cast; ring
    have hjm' : (j : ℝ) ≤ m := by
      rw [hmZ] at hjm ⊢
      have : j < 8 * 4 ^ k + 1 := by exact_mod_cast hjm
      exact_mod_cast (by omega : j ≤ 8 * 4 ^ k)
    exact ⟨div_nonneg hj0 hm0.le, (div_le_one hm0).2 hjm'⟩
  refine ⟨x', hx'mem, hclose.trans ?_, ?_⟩
  · calc 1 / (2 * m) ≤ (1 + 8 * 2 ^ k) * (1 / (2 * m)) :=
          le_mul_of_one_le_left (by positivity) (by linarith)
      _ ≤ _ := hcost1.trans hKk'
  set r := pt x' (p 1)
  have hr : r ∈ unitSquare := pt_mem_unitSquare hx'mem ⟨hp1, hp1'⟩
  have hs : pt x' 0 ∈ unitSquare := pt_mem_unitSquare hx'mem ⟨le_rfl, zero_le_one⟩
  -- horizontal piece
  have hseg1 : JoinedInLength (graphPt F '' unitSquare) (graphPt F p) (graphPt F r)
      (ENNReal.ofReal ((1 + 8 * 2 ^ k) * dist p r)) := by
    refine joinIn_segment' _ (by positivity) (segment_subset_unitSquare hpS hr) ?_
    have hy : ∀ u ∈ segment ℝ p r, u 1 = p 1 := by
      intro u hu
      obtain ⟨a, b, ha, hb, hab, hu⟩ := segment_coord hu
      rw [hu, pt_one]; linear_combination p 1 * hab
    intro u hu v hv
    rw [F_eq_term (k := k) (by rwa [hy u hu]) (by rwa [hy u hu]),
      F_eq_term (k := k) (by rwa [hy v hv]) (by rwa [hy v hv])]
    unfold term
    rw [hy u hu, hy v hv]
    have t0 := tent_nonneg k (p 1); have t1 := tent_le_one k (p 1)
    have h2 := abs_saw_sub_le (8 * 4 ^ k * u 0) (8 * 4 ^ k * v 0)
    rw [show 8 * 4 ^ k * u 0 - 8 * 4 ^ k * v 0 = 8 * 4 ^ k * (u 0 - v 0) by ring, abs_mul,
      abs_of_pos (show (0 : ℝ) < 8 * 4 ^ k by positivity)] at h2
    have h3 := abs_coord_sub_le u v 0
    calc |(2 ^ k)⁻¹ * tent k (p 1) * saw (8 * 4 ^ k * u 0) -
          (2 ^ k)⁻¹ * tent k (p 1) * saw (8 * 4 ^ k * v 0)|
        = (2 ^ k)⁻¹ * tent k (p 1) * |saw (8 * 4 ^ k * u 0) - saw (8 * 4 ^ k * v 0)| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (2 ^ k)⁻¹ * 1 * (8 * 4 ^ k * dist u v) := by gcongr; exact h2.trans (by gcongr)
      _ = 8 * 2 ^ k * dist u v := by rw [h4k]; field_simp
  -- vertical piece, on which `F = 0`
  have hseg2 : JoinedInLength (graphPt F '' unitSquare) (graphPt F r) (graphPt F (pt x' 0))
      (ENNReal.ofReal ((1 + 0) * dist r (pt x' 0))) := by
    refine joinIn_segment' 0 le_rfl (segment_subset_unitSquare hr hs) ?_
    have hz : ∀ u ∈ segment ℝ r (pt x' 0), F u = 0 := by
      intro u hu
      obtain ⟨a, b, ha, hb, hab, hu⟩ := segment_coord hu
      refine F_eq_zero_vertical (k := k) j ?_ ?_ ?_
      · rw [hu]; simp only [r, pt_zero]; rw [hx']; linear_combination ((j : ℝ) / m) * hab
      · rw [hu]; simp only [r, pt_one]; positivity
      · rw [hu]; simp only [r, pt_one, mul_zero, add_zero]
        have : a * p 1 ≤ p 1 := by nlinarith
        nlinarith
    intro u hu v hv
    rw [hz u hu, hz v hv]; simp
  have hd1 : dist p r = |x' - p 0| := by
    rw [eq_pt p]; simp only [r]; rw [dist_pt_pt_same_y, abs_sub_comm]; simp
  have hd2 : dist r (pt x' 0) = p 1 := by
    simp only [r]; rw [dist_pt_pt_same_x, sub_zero, abs_of_nonneg hp1]
  refine (hseg1.trans hseg2).mono ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hd1, hd2]
  have hp1K : p 1 < (2 ^ K)⁻¹ := by
    rw [← one_div, lt_div_iff₀' (by positivity)]; exact hy
  nlinarith [mul_le_mul_of_nonneg_left hclose (show (0 : ℝ) ≤ 1 + 8 * 2 ^ k by positivity)]


/- ### The short-arc property -/

/-- **The graph of `F` has Banach's short-arc property.** -/
theorem shortArcs_F : ShortArcs (graphPt F '' unitSquare) := by
  intro ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (2 ^ K : ℝ)⁻¹ < ε / 8 := by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 8)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨K, by rwa [one_div, inv_pow] at hK⟩
  set C : ℝ := ∑ i ∈ Finset.range (K + 1), (2 + 8 * 2 ^ i : ℝ) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ by positivity
  set δ : ℝ := min ((2 ^ (K + 1))⁻¹) (ε / (4 * (1 + C))) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ0, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hab
  have hpq : dist p q < δ := (dist_le_dist_graphPt F p q).trans_lt hab
  have hpq1 : dist p q < (2 ^ (K + 1))⁻¹ := hpq.trans_le (min_le_left _ _)
  have hpq2 : dist p q < ε / (4 * (1 + C)) := hpq.trans_le (min_le_right _ _)
  have hpqε : dist p q < ε / 4 := hpq2.trans_le
    (div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith))
  suffices ∃ L : ℝ, L < ε ∧
      JoinedInLength (graphPt F '' unitSquare) (graphPt F p) (graphPt F q) (ENNReal.ofReal L) by
    obtain ⟨L, hL, γ, h1, h2, h3, h4, h5⟩ := this
    exact ⟨γ, h1, h2, h3, h4, h5.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 hL)⟩
  have hd := dist_nonneg (x := p) (y := q)
  by_cases hup : 1 ≤ 2 ^ K * p 1 ∨ 1 ≤ 2 ^ K * q 1
  · -- both points are high: straight segment, on which `F = G K`
    have h1 : |p 1 - q 1| < (2 ^ (K + 1))⁻¹ := (abs_coord_sub_le p q 1).trans_lt hpq1
    have hK1 : (2 : ℝ) ^ (K + 1) * (2 ^ (K + 1))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have hpow : (2 : ℝ) ^ (K + 1) = 2 * 2 ^ K := pow_succ' 2 K
    have h1' : 2 ^ (K + 1) * |p 1 - q 1| < 1 := by
      calc 2 ^ (K + 1) * |p 1 - q 1| < 2 ^ (K + 1) * (2 ^ (K + 1))⁻¹ :=
            mul_lt_mul_of_pos_left h1 (by positivity)
        _ = 1 := hK1
    have hpq' : 1 ≤ 2 ^ (K + 1) * p 1 ∧ 1 ≤ 2 ^ (K + 1) * q 1 := by
      have a1 := le_abs_self (p 1 - q 1)
      have a2 := neg_abs_le (p 1 - q 1)
      have hK0 : (0 : ℝ) < 2 ^ K := by positivity
      rcases hup with hu | hu <;> constructor <;> rw [hpow] at h1' ⊢ <;> nlinarith
    have hseg : ∀ u ∈ segment ℝ p q, F u = G K u := by
      intro u hu
      obtain ⟨a, b, ha, hb, hab, hu⟩ := segment_coord hu
      refine F_eq_G ?_
      rw [hu 1]
      nlinarith [hpq'.1, hpq'.2]
    refine ⟨(1 + C) * dist p q, ?_, joinIn_segment' C hC0 (segment_subset_unitSquare hp hq) ?_⟩
    · have : (1 + C) * dist p q < (1 + C) * (ε / (4 * (1 + C))) :=
        mul_lt_mul_of_pos_left hpq2 (by linarith)
      rw [show (1 + C) * (ε / (4 * (1 + C))) = ε / 4 by field_simp] at this
      linarith
    · intro u hu v hv
      rw [hseg u hu, hseg v hv]
      exact abs_G_sub_le K u v
  · -- both points are low: down to the bottom edge, along it, and up again
    push Not at hup
    obtain ⟨xa, hxa, hxa', ja⟩ := descent hp hup.1
    obtain ⟨xb, hxb, hxb', jb⟩ := descent hq hup.2
    have hsa : pt xa 0 ∈ unitSquare := pt_mem_unitSquare hxa ⟨le_rfl, zero_le_one⟩
    have hsb : pt xb 0 ∈ unitSquare := pt_mem_unitSquare hxb ⟨le_rfl, zero_le_one⟩
    have hbot : JoinedInLength (graphPt F '' unitSquare) (graphPt F (pt xa 0)) (graphPt F (pt xb 0))
        (ENNReal.ofReal ((1 + 0) * dist (pt xa 0) (pt xb 0))) := by
      refine joinIn_segment' 0 le_rfl (segment_subset_unitSquare hsa hsb) ?_
      have hz : ∀ u ∈ segment ℝ (pt xa 0) (pt xb 0), F u = 0 := by
        intro u hu
        obtain ⟨a, b, ha, hb, hab, hu⟩ := segment_coord hu
        exact F_eq_zero_of_y_eq_zero (by rw [hu 1]; simp)
      intro u hu v hv
      rw [hz u hu, hz v hv]; simp
    have hdab : dist (pt xa 0) (pt xb 0) ≤ 2 * (2 ^ K)⁻¹ + dist p q := by
      rw [dist_pt_pt_same_y]
      have h0 := abs_coord_sub_le p q 0
      calc |xa - xb| = |(xa - p 0) + (p 0 - q 0) - (xb - q 0)| := by ring_nf
        _ ≤ |xa - p 0| + |p 0 - q 0| + |xb - q 0| := by
          refine (abs_sub _ _).trans ?_; gcongr; exact abs_add_le _ _
        _ ≤ _ := by linarith
    refine ⟨2 * (2 ^ K)⁻¹ + (1 + 0) * dist (pt xa 0) (pt xb 0) + 2 * (2 ^ K)⁻¹, ?_,
      ?_⟩
    · linarith
    · have := (ja.trans hbot).trans jb.symm
      refine this.mono ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]

end Funktor.ScottishBook53
