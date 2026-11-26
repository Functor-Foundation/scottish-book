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
import FormalConjectures.ScottishBook.«185»
import FormalConjecturesForMathlib.MeasureTheory.Measure.Lebesgue.CantorSet
import FormalConjecturesForMathlib.Probability.CantorDistribution

/-!
# Scottish Book Problem 185: Young's counterexample to Saks's two-increment formula

Proof of `ScottishBook185.scottish_book_185.variants.two_increments` (L. C. Young, Duke Math. J. 11
(1944); Mauldin 2015, pp. 273–274). The argument is a reconstruction in our own words; Young's paper
was not consulted.

Let `G` be the Cantor function extended to the line by `G (t + 1) = G t + 1` (here the distribution
function of the image of the coin-tossing measure under the coding of the Cantor set), and
`F(x, y) = G(x + y)`. Write `D h t = (G (t + h) - G t) / h`.

* Every `D h (· + c)` has integral `1` over `[0, 1]`, because `G (t + 1) = G t + 1`.
* The averages `φ_h(p) = (1/h) ∫ G` over `[p₀ + p₁, p₀ + p₁ + h]` are Lipschitz, converge uniformly
  to `F` on the square and have `‖∇φ_h‖ ≤ √2 D h`, so the Lebesgue area of `F` is at most
  `∫∫ (1 + √2 D h) = 1 + √2`.
* `D h t ≠ 0` only for `t` within `h` of the integer translates of the Cantor set, a compact null
  set; so these "bad sets" have measure tending to `0`. Pointwise
  `√(1 + a² + b²) ≥ 1 + a + b − 𝟙_{bad α} − 𝟙_{bad β} − α⁻¹ 𝟙_{bad β}` for `a = D α`, `b = D β`.
  Choosing `β` so small that `α⁻¹ · |bad β| → 0`, Saks's integrals along `(α, β)` are at least
  `3 − o(1)`, while the area is at most `1 + √2 < 3`.
-/

open MeasureTheory Filter Topology Set ScottishBook185 ProbabilityTheory
open scoped ENNReal

namespace Funktor.ScottishBook185

/- ### The function `G` -/

/-- Young's function: the Cantor function extended by `G (t + 1) = G t + 1`. -/
noncomputable def G (t : ℝ) : ℝ := ⌊t⌋ + cantorStaircase (Int.fract t)

theorem G_eq (t : ℝ) : G t = t + (cantorStaircase (Int.fract t) - Int.fract t) := by
  simp only [G]; linarith [Int.floor_add_fract t]

theorem continuous_G : Continuous G := by
  have hQ : Continuous ((fun u ↦ cantorStaircase u - u) ∘ Int.fract) :=
    ContinuousOn.comp_fract'' (continuous_cantorStaircase.sub continuous_id).continuousOn
      (by simp [cantorStaircase_zero, cantorStaircase_one])
  have : G = fun t ↦ t + ((fun u ↦ cantorStaircase u - u) ∘ Int.fract) t := funext G_eq
  rw [this]; exact continuous_id.add hQ

theorem G_add_one (t : ℝ) : G (t + 1) = G t + 1 := by
  simp only [G, Int.floor_add_one, Int.fract_add_one, Int.cast_add, Int.cast_one]; ring

theorem monotone_G : Monotone G := by
  intro s t hst
  rcases (Int.floor_mono hst).lt_or_eq with h | h
  · have h1 : (⌊s⌋ : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast h
    simp only [G]
    linarith [cantorStaircase_le_one (Int.fract s), cantorStaircase_nonneg (Int.fract t)]
  · have hf : Int.fract s ≤ Int.fract t := by rw [Int.fract, Int.fract, h]; linarith
    simp only [G, h]
    linarith [monotone_cantorStaircase hf]

theorem G_le_add_one {s h : ℝ} (hh : h ≤ 1) : G (s + h) ≤ G s + 1 := by
  rw [← G_add_one]; exact monotone_G (by linarith)

/-- `G` is constant on every interval avoiding the integer translates of the Cantor set. -/
theorem G_eq_of_avoid {s t : ℝ} (hst : s ≤ t)
    (hav : ∀ u ∈ Icc s t, ∀ k : ℤ, u - k ∉ cantorSet) : G t = G s := by
  have hfl : ⌊s⌋ = ⌊t⌋ := by
    by_contra hne
    have h : ⌊s⌋ < ⌊t⌋ := lt_of_le_of_ne (Int.floor_mono hst) hne
    have h1 : (⌊s⌋ : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast h
    refine hav (⌊t⌋ : ℝ) ⟨by linarith [Int.lt_floor_add_one s], Int.floor_le t⟩ ⌊t⌋ ?_
    simpa using zero_mem_cantorSet
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊s⌋ := ⟨_, rfl⟩
  have hfs : Int.fract s = s - k := by rw [Int.fract, hk]
  have hft : Int.fract t = t - k := by rw [Int.fract, ← hfl, hk]
  have h : cantorStaircase (t - k) = cantorStaircase (s - k) :=
    cantorStaircase_eq_of_forall_notMem (by linarith)
      fun u hu hc ↦ hav (u + k) ⟨by linarith [hu.1], by linarith [hu.2]⟩ k (by simpa using hc)
  simp only [G]
  rw [hft, hfs, ← hfl, ← hk, h]

/- ### The integral identity -/

theorem intervalIntegrable_G (a b : ℝ) : IntervalIntegrable G volume a b :=
  continuous_G.intervalIntegrable a b

/-- `∫₀¹ (G (x + c + α) - G (x + c)) dx = α`, from `G (t + 1) = G t + 1`. -/
theorem integral_G_shift (c α : ℝ) :
    ∫ x in (0 : ℝ)..1, (G (x + c + α) - G (x + c)) = α := by
  have c1 : Continuous fun x ↦ G (x + c + α) := continuous_G.comp (by fun_prop)
  have c2 : Continuous fun x ↦ G (x + c) := continuous_G.comp (by fun_prop)
  rw [intervalIntegral.integral_sub (c1.intervalIntegrable 0 1) (c2.intervalIntegrable 0 1)]
  have e1 : ∫ x in (0 : ℝ)..1, G (x + c + α) = ∫ x in c + α..c + α + 1, G x := by
    simp_rw [add_assoc]; rw [intervalIntegral.integral_comp_add_right]; simp [add_comm]
    ring_nf
  have e2 : ∫ x in (0 : ℝ)..1, G (x + c) = ∫ x in c..c + 1, G x := by
    rw [intervalIntegral.integral_comp_add_right]; simp [add_comm]
  have e3 : ∫ x in c + 1..c + 1 + α, G x = (∫ x in c..c + α, G x) + α := by
    have : ∫ x in c + 1..c + 1 + α, G x = ∫ x in c..c + α, G (x + 1) := by
      rw [intervalIntegral.integral_comp_add_right]; ring_nf
    rw [this]
    simp_rw [G_add_one]
    rw [intervalIntegral.integral_add (intervalIntegrable_G _ _) intervalIntegrable_const]
    simp
  have a1 := intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_G c (c + 1))
    (intervalIntegrable_G (c + 1) (c + α + 1))
  have a2 := intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_G c (c + α))
    (intervalIntegrable_G (c + α) (c + α + 1))
  rw [show c + 1 + α = c + α + 1 by ring] at e3
  rw [e1, e2]; linarith

/-- The difference quotient of `G`. -/
noncomputable def D (h t : ℝ) : ℝ := (G (t + h) - G t) / h

theorem D_nonneg {h : ℝ} (hh : 0 < h) (t : ℝ) : 0 ≤ D h t :=
  div_nonneg (sub_nonneg.mpr (monotone_G (by linarith))) hh.le

theorem D_le {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (t : ℝ) : D h t ≤ h⁻¹ := by
  rw [D, div_eq_mul_inv]
  have := G_le_add_one (s := t) h1
  have h0 : 0 ≤ h⁻¹ := inv_nonneg.mpr hh.le
  nlinarith

theorem continuous_D (h : ℝ) : Continuous (D h) := by
  unfold D; exact ((continuous_G.comp (by fun_prop)).sub continuous_G).div_const _

theorem integral_D {h : ℝ} (hh : 0 < h) (c : ℝ) : ∫ x in (0 : ℝ)..1, D h (x + c) = 1 := by
  simp only [D]
  rw [intervalIntegral.integral_div, integral_G_shift, div_self hh.ne']

theorem lintegral_D {h : ℝ} (hh : 0 < h) (c : ℝ) :
    ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (D h (x + c)) = 1 := by
  have hc : Continuous fun x ↦ D h (x + c) := (continuous_D h).comp (by fun_prop)
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc)
    (ae_of_all _ fun x ↦ D_nonneg hh _), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_D hh, ENNReal.ofReal_one]


/- ### The bad set -/

/-- The integer translates of the Cantor set that meet `[-1, 4]`. -/
noncomputable def Kc : Set ℝ := ⋃ k ∈ Finset.Icc (-1 : ℤ) 3, (fun c ↦ c + (k : ℝ)) '' cantorSet

theorem isCompact_Kc : IsCompact Kc :=
  Finset.isCompact_biUnion _ fun _ _ ↦ isCompact_cantorSet.image (by fun_prop)

theorem volume_Kc : volume Kc = 0 := by
  refine le_antisymm ((measure_biUnion_finset_le _ _).trans
    (le_of_eq (Finset.sum_eq_zero fun k _ ↦ ?_))) bot_le
  rw [Set.image_add_right, measure_preimage_add_right, Real.volume_cantorSet]

/-- Where the difference quotient with increment `h` does not vanish, the point is `h`-close to
the Cantor set. -/
theorem mem_cthickening_of_ne {s h : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hne : G (s + h) ≠ G s) : s ∈ Metric.cthickening h Kc := by
  by_contra hc
  apply hne
  refine G_eq_of_avoid (by linarith) fun u hu k hk ↦ hc ?_
  have hk01 := cantorSet_subset_unitInterval hk
  have hu' : u ∈ Kc := by
    refine mem_iUnion₂.mpr ⟨k, ?_, u - k, hk, by ring⟩
    rw [Finset.mem_Icc]
    constructor
    · have : (-1 : ℝ) ≤ k := by linarith [hk01.2, hu.1, hs.1]
      exact_mod_cast this
    · have : (k : ℝ) ≤ 3 := by linarith [hk01.1, hu.2, hs.2]
      exact_mod_cast this
  exact Metric.mem_cthickening_of_dist_le s u h Kc hu'
    (by rw [Real.dist_eq, abs_le]; constructor <;> linarith [hu.1, hu.2])

/-- The `h`-neighbourhood of the bad set. -/
noncomputable def C (h : ℝ) : Set ℝ := Metric.cthickening h Kc

theorem measurableSet_C (h : ℝ) : MeasurableSet (C h) := Metric.isClosed_cthickening.measurableSet

theorem D_eq_zero_of_not_mem {s h : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hn : s ∉ C h) : D h s = 0 := by
  have : G (s + h) = G s := by
    by_contra hne; exact hn (mem_cthickening_of_ne hs hh0 hh1 hne)
  simp [D, this]

/-- The pointwise inequality behind Young's example: off the bad sets both quotients vanish, on
the bad set of `α` only the first may be nonzero, and on the bad set of `β` the first is at most
`α⁻¹`. -/
theorem key_ineq {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) :
    ENNReal.ofReal (1 + D α t + D β t) ≤
      ENNReal.ofReal √((D α t) ^ 2 + (D β t) ^ 2 + 1) + (C α).indicator 1 t
        + (C β).indicator 1 t + (C β).indicator (fun _ ↦ ENNReal.ofReal α⁻¹) t := by
  have ha := D_nonneg hα t
  have hb := D_nonneg hβ t
  by_cases hCβ : t ∈ C β
  · simp only [indicator_of_mem hCβ, Pi.one_apply]
    have h1 : D β t ≤ √((D α t) ^ 2 + (D β t) ^ 2 + 1) :=
      (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
    calc ENNReal.ofReal (1 + D α t + D β t)
        ≤ ENNReal.ofReal (√((D α t) ^ 2 + (D β t) ^ 2 + 1) + (1 + α⁻¹)) :=
          ENNReal.ofReal_le_ofReal (by linarith [D_le hα hα1 t])
      _ = ENNReal.ofReal √((D α t) ^ 2 + (D β t) ^ 2 + 1) + 1 + ENNReal.ofReal α⁻¹ := by
          rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity),
            ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ← add_assoc]
      _ ≤ _ := by gcongr; exact le_self_add
  · have hb0 := D_eq_zero_of_not_mem ht hβ hβ1 hCβ
    have hβi : (C β).indicator (1 : ℝ → ℝ≥0∞) t = 0 := indicator_of_notMem hCβ _
    have hβi' : (C β).indicator (fun _ ↦ ENNReal.ofReal α⁻¹) t = 0 := indicator_of_notMem hCβ _
    rw [hβi, hβi', add_zero, add_zero, hb0]
    by_cases hCα : t ∈ C α
    · rw [indicator_of_mem hCα, Pi.one_apply]
      have h1 : D α t ≤ √((D α t) ^ 2 + 0 ^ 2 + 1) :=
        (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
      calc ENNReal.ofReal (1 + D α t + 0) ≤ ENNReal.ofReal (√((D α t) ^ 2 + 0 ^ 2 + 1) + 1) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = _ := by rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) zero_le_one, ENNReal.ofReal_one]
    · have ha0 := D_eq_zero_of_not_mem ht hα hα1 hCα
      simp [indicator_of_notMem hCα, ha0]

/- ### Integrating the pointwise inequality -/

theorem lintegral_indicator_C_le (h y : ℝ) (r : ℝ≥0∞) :
    ∫⁻ x in Icc (0 : ℝ) 1, (C h).indicator (fun _ ↦ r) (x + y) ≤ r * volume (C h) :=
  calc _ ≤ ∫⁻ x, (C h).indicator (fun _ ↦ r) (x + y) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, (C h).indicator (fun _ ↦ r) x :=
        lintegral_add_right_eq_self (fun x ↦ (C h).indicator (fun _ ↦ r) x) y
    _ = r * volume (C h) := lintegral_indicator_const (measurableSet_C h) r

/-- The error term. -/
noncomputable def err (α β : ℝ) : ℝ≥0∞ :=
  volume (C α) + volume (C β) + ENNReal.ofReal α⁻¹ * volume (C β)

theorem three_le_inner {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) :
    3 ≤ (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal √((D α (x + y)) ^ 2 + (D β (x + y)) ^ 2 + 1))
      + err α β := by
  have hm : ∀ h, Measurable fun x ↦ ENNReal.ofReal (D h (x + y)) := fun h ↦
    ((continuous_D h).comp (by fun_prop)).measurable.ennreal_ofReal
  have hy' : Measurable fun x : ℝ ↦ x + y := by fun_prop
  have hi : ∀ h (r : ℝ≥0∞), Measurable fun x ↦ (C h).indicator (fun _ ↦ r) (x + y) := fun h r ↦
    (measurable_const.indicator (measurableSet_C h)).comp hy'
  have e3 : ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (1 + D α (x + y) + D β (x + y)) = 3 := by
    have : ∀ x, ENNReal.ofReal (1 + D α (x + y) + D β (x + y)) =
        1 + ENNReal.ofReal (D α (x + y)) + ENNReal.ofReal (D β (x + y)) := fun x ↦ by
      rw [ENNReal.ofReal_add (by linarith [D_nonneg hα (x + y)]) (D_nonneg hβ _),
        ENNReal.ofReal_add zero_le_one (D_nonneg hα _), ENNReal.ofReal_one]
    simp_rw [this]
    rw [lintegral_add_right _ (hm β), lintegral_add_right _ (hm α), lintegral_D hα,
      lintegral_D hβ, setLIntegral_const, Real.volume_Icc]
    norm_num
  have hx : ∀ x ∈ Icc (0 : ℝ) 1, x + y ∈ Icc (0 : ℝ) 2 := fun x hx ↦
    ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have one_eq : ∀ h, (C h).indicator (1 : ℝ → ℝ≥0∞) = (C h).indicator (fun _ ↦ 1) := fun _ ↦ rfl
  rw [← e3]
  calc _ ≤ ∫⁻ x in Icc (0 : ℝ) 1, (ENNReal.ofReal √((D α (x + y)) ^ 2 + (D β (x + y)) ^ 2 + 1)
          + (C α).indicator (fun _ ↦ 1) (x + y) + (C β).indicator (fun _ ↦ 1) (x + y)
          + (C β).indicator (fun _ ↦ ENNReal.ofReal α⁻¹) (x + y)) :=
        setLIntegral_mono' measurableSet_Icc fun x hx' ↦ by
          have := key_ineq hα hα1 hβ hβ1 (hx x hx')
          rwa [one_eq, one_eq] at this
    _ = (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal √((D α (x + y)) ^ 2 + (D β (x + y)) ^ 2 + 1))
          + (∫⁻ x in Icc (0 : ℝ) 1, (C α).indicator (fun _ ↦ 1) (x + y))
          + (∫⁻ x in Icc (0 : ℝ) 1, (C β).indicator (fun _ ↦ 1) (x + y))
          + (∫⁻ x in Icc (0 : ℝ) 1, (C β).indicator (fun _ ↦ ENNReal.ofReal α⁻¹) (x + y)) := by
        rw [lintegral_add_right _ (hi β _), lintegral_add_right _ (hi β _),
          lintegral_add_right _ (hi α _)]
    _ ≤ (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal √((D α (x + y)) ^ 2 + (D β (x + y)) ^ 2 + 1))
          + 1 * volume (C α) + 1 * volume (C β) + ENNReal.ofReal α⁻¹ * volume (C β) := by
        gcongr <;> exact lintegral_indicator_C_le _ _ _
    _ = _ := by rw [err, one_mul, one_mul]; ring

/-- Young's surface `z = G(x + y)`. -/
noncomputable def F185 : ℝ → ℝ → ℝ := fun x y ↦ G (x + y)

theorem sak_eq (α β : ℝ) : sakIntegral₂ F185 α β = ∫⁻ y in Icc (0 : ℝ) 1, ∫⁻ x in Icc (0 : ℝ) 1,
    ENNReal.ofReal √((D α (x + y)) ^ 2 + (D β (x + y)) ^ 2 + 1) := by
  simp only [sakIntegral₂, F185, D]
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
  rw [show x + α + y = x + y + α by ring, show x + (y + β) = x + y + β by ring]

theorem three_le_sak {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    3 ≤ sakIntegral₂ F185 α β + err α β := by
  rw [sak_eq]
  calc (3 : ℝ≥0∞) = ∫⁻ y in Icc (0 : ℝ) 1, 3 := by
        rw [setLIntegral_const, Real.volume_Icc]; norm_num
    _ ≤ ∫⁻ y in Icc (0 : ℝ) 1, ((∫⁻ x in Icc (0 : ℝ) 1,
          ENNReal.ofReal √((D α (x + y)) ^ 2 + (D β (x + y)) ^ 2 + 1)) + err α β) :=
        setLIntegral_mono' measurableSet_Icc fun y hy ↦ three_le_inner hα hα1 hβ hβ1 hy
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc]
        norm_num

/- ### The area is at most `1 + √2` -/

/-- A primitive of `G`. -/
noncomputable def Γ (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, G x

/-- The average of `G` over `[t, t + h]`. -/
noncomputable def ψ (h t : ℝ) : ℝ := (Γ (t + h) - Γ t) / h

theorem hasDerivAt_ψ (h t : ℝ) : HasDerivAt (ψ h) (D h t) t := by
  have hΓ : ∀ u, HasDerivAt Γ (G u) u := fun u ↦
    (continuous_G.integral_hasStrictDerivAt 0 u).hasDerivAt
  have := (((hΓ (t + h)).comp t ((hasDerivAt_id t).add_const h)).sub (hΓ t)).div_const h
  convert this using 1
  all_goals first | rfl | simp [D]

theorem ψ_bounds {h : ℝ} (hh : 0 < h) (t : ℝ) : G t ≤ ψ h t ∧ ψ h t ≤ G (t + h) := by
  have hsub : Γ (t + h) - Γ t = ∫ x in t..t + h, G x :=
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_G _ _) (intervalIntegrable_G _ _)
  have hle : t ≤ t + h := by linarith
  have h1 : ∫ x in t..t + h, G t ≤ ∫ x in t..t + h, G x :=
    intervalIntegral.integral_mono_on hle intervalIntegrable_const (intervalIntegrable_G _ _)
      fun x hx ↦ monotone_G hx.1
  have h2 : ∫ x in t..t + h, G x ≤ ∫ x in t..t + h, G (t + h) :=
    intervalIntegral.integral_mono_on hle (intervalIntegrable_G _ _) intervalIntegrable_const
      fun x hx ↦ monotone_G hx.2
  simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1 h2
  rw [ψ, hsub]
  constructor
  · rw [le_div_iff₀ hh]; linarith
  · rw [div_le_iff₀ hh]; linarith

/-- `p ↦ p 0 + p 1`. -/
noncomputable def L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2)

theorem L_apply (p : EuclideanSpace ℝ (Fin 2)) : L p = p 0 + p 1 := rfl

theorem norm_L_apply_le (v : EuclideanSpace ℝ (Fin 2)) : ‖L v‖ ≤ √2 * ‖v‖ := by
  rw [L_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, ← Real.sqrt_mul zero_le_two]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (v 0 - v 1)])

/-- The approximating Lipschitz surfaces. -/
noncomputable def φ (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ψ h (L p)

theorem hasFDerivAt_φ (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (φ h) ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (D h (L p))).comp L) p :=
  (hasDerivAt_ψ h (L p)).hasFDerivAt.comp p L.hasFDerivAt

theorem norm_gradient_φ_le {h : ℝ} (hh : 0 < h) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient (φ h) p‖ ≤ √2 * D h (L p) := by
  rw [gradient, LinearIsometryEquiv.norm_map, (hasFDerivAt_φ h p).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := D_nonneg hh (L p); positivity)
    fun v ↦ ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, norm_mul,
    Real.norm_eq_abs, abs_of_nonneg (D_nonneg hh (L p))]
  have := norm_L_apply_le v
  rw [Real.norm_eq_abs] at this
  calc |L v| * D h (L p) ≤ (√2 * ‖v‖) * D h (L p) := by gcongr; exact D_nonneg hh _
    _ = √2 * D h (L p) * ‖v‖ := by ring

theorem lipschitz_φ {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) : ∃ K, LipschitzWith K (φ h) := by
  have hψ : LipschitzWith (Real.toNNReal h⁻¹) (ψ h) := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (hasDerivAt_ψ h t).differentiableAt)
      fun t ↦ ?_
    rw [(hasDerivAt_ψ h t).deriv, ← NNReal.coe_le_coe, coe_nnnorm,
      Real.coe_toNNReal _ (inv_nonneg.mpr hh.le), Real.norm_eq_abs, abs_of_nonneg (D_nonneg hh t)]
    exact D_le hh h1 t
  exact ⟨_, hψ.comp L.lipschitz⟩

/-- Integrals over the unit square as iterated integrals. -/
theorem lintegral_unitSquare (g : ℝ → ℝ → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) :
    ∫⁻ p in unitSquare, g (p 0) (p 1) = ∫⁻ y in Icc (0 : ℝ) 1, ∫⁻ x in Icc (0 : ℝ) 1, g x y := by
  let Φ : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hΦ : MeasurePreserving Φ volume volume :=
    (MeasurePreserving.symm _ (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))).comp
      (MeasurePreserving.symm _ (volume_preserving_finTwoArrow ℝ))
  have hΦ0 : ∀ z : ℝ × ℝ, Φ z 0 = z.1 := fun z ↦ by simp [Φ]
  have hΦ1 : ∀ z : ℝ × ℝ, Φ z 1 = z.2 := fun z ↦ by simp [Φ]
  have hpre : Φ ⁻¹' unitSquare = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext z; simp [hΦ0, hΦ1, unitSquare, Prod.le_def]; tauto
  rw [← hΦ.setLIntegral_comp_preimage_emb Φ.measurableEmbedding, hpre, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod_symm]
  · simp only [hΦ0, hΦ1]
  · have : (fun z : ℝ × ℝ ↦ g (Φ z 0) (Φ z 1)) = Function.uncurry g :=
      funext fun z ↦ by simp only [hΦ0, hΦ1]; rfl
    rw [this]; exact hg.aemeasurable

theorem graphArea_φ_le {h : ℝ} (hh : 0 < h) :
    graphArea unitSquare (φ h) ≤ ENNReal.ofReal (1 + √2) := by
  have hpt : ∀ p, ENNReal.ofReal √(1 + ‖gradient (φ h) p‖ ^ 2) ≤
      ENNReal.ofReal (1 + √2 * D h (p 0 + p 1)) := fun p ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hg := norm_gradient_φ_le hh p
    have hn := norm_nonneg (gradient (φ h) p)
    calc √(1 + ‖gradient (φ h) p‖ ^ 2) ≤ √((1 + ‖gradient (φ h) p‖) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + ‖gradient (φ h) p‖ := Real.sqrt_sq (by positivity)
      _ ≤ _ := by rw [← L_apply]; linarith
  have hmeas : Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (1 + √2 * D h (x + y))) :=
    (continuous_const.add (continuous_const.mul ((continuous_D h).comp
      (continuous_fst.add continuous_snd)))).measurable.ennreal_ofReal
  calc graphArea unitSquare (φ h) volume
        ≤ ∫⁻ p in unitSquare, ENNReal.ofReal (1 + √2 * D h (p 0 + p 1)) := by
          rw [graphArea]; exact lintegral_mono hpt
    _ = ∫⁻ y in Icc (0 : ℝ) 1, ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (1 + √2 * D h (x + y)) :=
        lintegral_unitSquare (fun x y ↦ ENNReal.ofReal (1 + √2 * D h (x + y))) hmeas
    _ = ∫⁻ y in Icc (0 : ℝ) 1, ENNReal.ofReal (1 + √2) := by
        refine lintegral_congr fun y ↦ ?_
        have hm : Measurable fun x ↦ ENNReal.ofReal (D h (x + y)) :=
          ((continuous_D h).comp (by fun_prop)).measurable.ennreal_ofReal
        have : ∀ x, ENNReal.ofReal (1 + √2 * D h (x + y)) =
            1 + ENNReal.ofReal √2 * ENNReal.ofReal (D h (x + y)) := fun x ↦ by
          rw [ENNReal.ofReal_add zero_le_one (by have := D_nonneg hh (x + y); positivity),
            ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_one]
        simp_rw [this]
        rw [lintegral_add_left measurable_const, lintegral_const_mul _ hm, lintegral_D hh,
          setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg _)]
        norm_num
    _ = ENNReal.ofReal (1 + √2) := by rw [setLIntegral_const, Real.volume_Icc]; norm_num

theorem one_div_succ_le_one (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem tendstoUniformlyOn_φ :
    TendstoUniformlyOn (fun n : ℕ ↦ φ (1 / ((n : ℝ) + 1))) (fun p ↦ F185 (p 0) (p 1)) atTop
      unitSquare := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous continuous_G.continuousOn :
      UniformContinuousOn G (Icc (0 : ℝ) 3)) ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)]
    with n hn p hp
  have hh : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hL : L p ∈ Icc (0 : ℝ) 2 := by
    rw [L_apply]; exact ⟨by linarith [hp.1.1, hp.2.1], by linarith [hp.1.2, hp.2.2]⟩
  obtain ⟨b1, b2⟩ := ψ_bounds hh (L p)
  have hd := hU (L p + 1 / ((n : ℝ) + 1)) ⟨by linarith [hL.1], by linarith [hL.2, one_div_succ_le_one n]⟩
    (L p) ⟨hL.1, by linarith [hL.2]⟩
    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at hd
  show dist (G (p 0 + p 1)) (ψ (1 / ((n : ℝ) + 1)) (L p)) < ε
  rw [← L_apply, Real.dist_eq, abs_lt]
  constructor <;> linarith [hd.1, hd.2]

theorem area_le :
    lebesgueGraphArea unitSquare (fun p ↦ F185 (p 0) (p 1)) ≤ ENNReal.ofReal (1 + √2) := by
  rw [lebesgueGraphArea]
  refine iInf_le_of_le (fun n : ℕ ↦ φ (1 / ((n : ℝ) + 1)))
    (iInf_le_of_le (fun n ↦ lipschitz_φ (by positivity) (one_div_succ_le_one n))
      (iInf_le_of_le tendstoUniformlyOn_φ ?_))
  exact liminf_le_of_frequently_le'
    (Frequently.of_forall fun n ↦ graphArea_φ_le (by positivity))

/- ### Young's counterexample -/

theorem tendsto_volume_C : Tendsto (fun r ↦ volume (C r)) (𝓝 0) (𝓝 0) := by
  have := tendsto_measure_cthickening_of_isCompact (μ := volume) isCompact_Kc
  rwa [volume_Kc] at this

/-- **Scottish Book 185, Saks's version with two increments, is false** (Young 1944). -/
theorem scottish_book_185_two_increments :
    ¬ ∀ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) →
      Tendsto (fun αβ : ℝ × ℝ ↦ sakIntegral₂ f αβ.1 αβ.2) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0)
        (𝓝 (lebesgueGraphArea unitSquare (fun p ↦ f (p 0) (p 1)))) := by
  intro H
  have hT := H F185 (continuous_G.comp (continuous_fst.add continuous_snd))
  let α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hα0 : ∀ n, 0 < α n := fun n ↦ by positivity
  have hα1 : ∀ n, α n ≤ 1 := one_div_succ_le_one
  have hαt : Tendsto α atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hβex : ∀ n, ∃ β : ℝ, 0 < β ∧ β ≤ α n ∧
      volume (C β) ≤ ENNReal.ofReal (α n / ((n : ℝ) + 1)) := by
    intro n
    have hpos : 0 < α n / ((n : ℝ) + 1) := by have := hα0 n; positivity
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), volume (C r) < ENNReal.ofReal (α n / ((n : ℝ) + 1)) :=
      nhdsWithin_le_nhds (tendsto_volume_C.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hpos)))
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 (α n) := Ioc_mem_nhdsGT (hα0 n)
    obtain ⟨r, hr1, hr2⟩ := (h1.and h2).exists
    exact ⟨r, hr2.1, hr2.2, hr1.le⟩
  choose β hβ0 hβα hβC using hβex
  have hβt : Tendsto β atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hβ0 n).le) hβα hαt
  have hne : ∀ {u : ℕ → ℝ}, Tendsto u atTop (𝓝 0) → (∀ n, 0 < u n) →
      Tendsto u atTop (𝓝[≠] 0) := fun hu hpos ↦
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall fun n ↦ (hpos n).ne'⟩
  have hseq := hT.comp ((hne hαt hα0).prodMk (hne hβt hβ0))
  -- the error terms tend to zero
  have e1 : Tendsto (fun n ↦ volume (C (α n))) atTop (𝓝 0) := tendsto_volume_C.comp hαt
  have e2 : Tendsto (fun n ↦ volume (C (β n))) atTop (𝓝 0) := tendsto_volume_C.comp hβt
  have e3 : Tendsto (fun n ↦ ENNReal.ofReal (α n)⁻¹ * volume (C (β n))) atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun n ↦ bot_le)
      fun n ↦ ?_
    calc ENNReal.ofReal (α n)⁻¹ * volume (C (β n))
        ≤ ENNReal.ofReal (α n)⁻¹ * ENNReal.ofReal (α n / ((n : ℝ) + 1)) := by gcongr; exact hβC n
      _ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hα0 n).le)]
          congr 1
          field_simp [(hα0 n).ne']
  have herr : Tendsto (fun n ↦ err (α n) (β n)) atTop (𝓝 0) := by
    simpa [err] using (e1.add e2).add e3
  have hlim := hseq.add herr
  have h3 : 3 ≤ lebesgueGraphArea unitSquare (fun p ↦ F185 (p 0) (p 1)) + 0 :=
    ge_of_tendsto' hlim fun n ↦ three_le_sak (hα0 n) (hα1 n) (hβ0 n) ((hβα n).trans (hα1 n))
  rw [add_zero] at h3
  have h4 := h3.trans area_le
  have hs : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have : ENNReal.ofReal (1 + √2) < 3 := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
  exact absurd h4 (not_le.mpr this)

end Funktor.ScottishBook185
