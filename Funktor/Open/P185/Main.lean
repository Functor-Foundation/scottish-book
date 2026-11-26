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
import Funktor.ScottishBook185
import FormalConjecturesForMathlib.Probability.CantorDistribution.SelfSimilar

/-!
# Scottish Book Problem 185 (Saks): the entry's version with one increment is false

The entry asks whether, for every continuous surface `z = f(x, y)` over the unit square, the
integrals
`S(h) = ∫₀¹ ∫₀¹ √(((f(x + h, y) - f(x, y)) / h)² + ((f(x, y + h) - f(x, y)) / h)² + 1) dx dy`
tend to the area of the surface as `h → 0`. We prove that they do not for `f(x, y) = G(x - y)`,
where `G` is the Cantor function extended by `G (t + 1) = G t + 1`. This is Young's surface
`G(x + y)` (the counterexample to the version with two independent increments) reflected in `y`.
For Young's surface itself the one-increment integrals converge to `1 + √2`, the upper bound for
its area used below; that this number is the area of Young's surface is expected but not proved
here.

**Literature status: not checked against the necessary source.** L. C. Young, Duke Math. J. 11
(1944), 43–57, has not been read; the example is a reflection of his, so he may have noted it.

Notation: `D h t = (G (t + h) - G t) / h ≥ 0`, of period `1` in `t` and of integral `1` over a
period.

* For `f(x, y) = G(x - y)` the two difference quotients are `D h (x - y)` and `-D h (x - y - h)`, so
  `S(h) = ∫₀¹ √(D h t ² + D h (t - h) ² + 1) dt` (`sak_eq`).
* The Lebesgue area is at most `1 + √2` (`area_le`), as for Young's surface.
* Pointwise, with `a = D h t` and `b = D h (t - h)` (`key_ineq`):
  `√(a² + b² + 1) ≥ 1 + (a + b) / √2 + (1 - 1 / √2) a 𝟙_S - 𝟙_N`, where `N` is a set outside of
  which `a = b = 0` and `S` is any set on which `b = 0`. The measure of `N` tends to `0` with `h`,
  because `G` is constant off the integer translates of the Cantor set.
* For `h = 2 / 3 ^ n` the set `E n` of the points `s ∈ [h, 1 - h]` with `G (s - h) = G s` and
  `G (s + h) - G s ≥ 2⁻ⁿ` has measure at least `(1 / 4) (2 / 3) ^ n` (`volume_E_ge`): `E 2` contains
  `[5 / 9, 6 / 9]`, and `E (n + 1)` contains the two disjoint scaled copies `E n / 3` and
  `(E n + 2) / 3`, by the self-similarity of the Cantor function. On `E n` we have
  `a ≥ 2⁻ⁿ / h`, so `∫ a 𝟙_{E n} ≥ 1 / 8`.
* Hence `S(2 / 3 ^ n) ≥ 1 + √2 + (1 - 1 / √2) / 8 - |N|`, and the limit, if it existed and were the
  area, would be at least `1 + √2 + (1 - 1 / √2) / 8 > 1 + √2`.
-/

open MeasureTheory Filter Topology Set ScottishBook185 ProbabilityTheory
open scoped ENNReal
open Funktor.ScottishBook185

namespace Funktor.Open.P185

/- ### The surface and its integrals -/

theorem D_add_one (h t : ℝ) : D h (t + 1) = D h t := by
  simp only [D]
  rw [show t + 1 + h = t + h + 1 by ring, G_add_one, G_add_one]
  ring

/-- The integrand of the one-increment integral, as a function of `t = x - y`. -/
noncomputable def P (h t : ℝ) : ℝ := √((D h t) ^ 2 + (D h (t - h)) ^ 2 + 1)

theorem continuous_P (h : ℝ) : Continuous (P h) :=
  Real.continuous_sqrt.comp ((((continuous_D h).pow 2).add
    (((continuous_D h).comp (continuous_id.sub continuous_const)).pow 2)).add continuous_const)

theorem P_periodic (h : ℝ) : Function.Periodic (P h) 1 := fun t ↦ by
  simp only [P]
  rw [show t + 1 - h = t - h + 1 by ring, D_add_one, D_add_one]

theorem P_nonneg (h t : ℝ) : 0 ≤ P h t := Real.sqrt_nonneg _

/-- The surface `z = G(x - y)`. -/
noncomputable def F : ℝ → ℝ → ℝ := fun x y ↦ G (x - y)

theorem continuous_F : Continuous (Function.uncurry F) :=
  continuous_G.comp (continuous_fst.sub continuous_snd)

/-- The one-increment integral of `G(x - y)` is a one-dimensional integral over a period. -/
theorem sak_eq (h : ℝ) : sakIntegral F h = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (P h t) := by
  have inner : ∀ y : ℝ, ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (P h (x - y)) =
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (P h t) := by
    intro y
    have hc : Continuous fun x ↦ P h (x - y) := (continuous_P h).comp (by fun_prop)
    rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
        (ae_of_all _ fun x ↦ P_nonneg h _),
      ← ofReal_integral_eq_lintegral_ofReal (continuous_P h).integrableOn_Icc
        (ae_of_all _ fun x ↦ P_nonneg h _),
      integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_right (fun t ↦ P h t) y,
      show (1 : ℝ) - y = (0 - y) + 1 by ring, (P_periodic h).intervalIntegral_add_eq (0 - y) 0,
      zero_add]
  have e : ∀ x y : ℝ, √(((F (x + h) y - F x y) / h) ^ 2 + ((F x (y + h) - F x y) / h) ^ 2 + 1) =
      P h (x - y) := by
    intro x y
    simp only [F, P, D]
    rw [show x + h - y = x - y + h by ring, show x - (y + h) = x - y - h by ring,
      show x - y - h + h = x - y by ring]
    congr 1
    have hneg : (G (x - y - h) - G (x - y)) / h = -((G (x - y) - G (x - y - h)) / h) := by ring
    rw [hneg, neg_sq]
  unfold sakIntegral sakIntegral₂
  simp_rw [e, inner]
  rw [setLIntegral_const, Real.volume_Icc]
  norm_num

/- ### The bad set -/

/-- A set outside of which both difference quotients vanish (for `t ∈ [0, 1]`). -/
noncomputable def N (h : ℝ) : Set ℝ := C h ∪ (fun t ↦ t + (1 - h)) ⁻¹' C h

theorem measurableSet_N (h : ℝ) : MeasurableSet (N h) :=
  (measurableSet_C h).union ((measurable_id.add_const _) (measurableSet_C h))

theorem volume_N_le (h : ℝ) : volume (N h) ≤ 2 * volume (C h) :=
  calc volume (N h) ≤ volume (C h) + volume ((fun t ↦ t + (1 - h)) ⁻¹' C h) := measure_union_le _ _
    _ = 2 * volume (C h) := by rw [measure_preimage_add_right, two_mul]

theorem D_eq_zero_of_notMem {t h : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hn : t ∉ N h) : D h t = 0 ∧ D h (t - h) = 0 := by
  constructor
  · exact D_eq_zero_of_not_mem ⟨ht.1, by linarith [ht.2]⟩ hh0 hh1 fun hc ↦ hn (Or.inl hc)
  · rw [← D_add_one]
    refine D_eq_zero_of_not_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩ hh0 hh1
      fun hc ↦ hn (Or.inr ?_)
    show t + (1 - h) ∈ C h
    rwa [show t + (1 - h) = t - h + 1 by ring]

/- ### The pointwise inequality -/

theorem sqrt_two_le_two : √2 ≤ 2 := by
  rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem sqrt_two_lt_two : √2 < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem kappa_nonneg : (0 : ℝ) ≤ 1 - √2 / 2 := by linarith [sqrt_two_le_two]

theorem key_ineq {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) {S : Set ℝ}
    (hS : ∀ t ∈ S, D h (t - h) = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 + √2 / 2 * (D h t + D h (t - h)))
        + S.indicator (fun t ↦ ENNReal.ofReal ((1 - √2 / 2) * D h t)) t
      ≤ ENNReal.ofReal (P h t) + (N h).indicator 1 t := by
  have ha := D_nonneg hh0 t
  have hb := D_nonneg hh0 (t - h)
  have hκ := kappa_nonneg
  have hr : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hP : √2 / 2 * (D h t + D h (t - h)) ≤ P h t := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [mul_pow, hr]
    nlinarith [sq_nonneg (D h t - D h (t - h))]
  have hP' : D h t ≤ P h t :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (D h (t - h))]))
  by_cases hN : t ∈ N h
  · rw [indicator_of_mem hN, Pi.one_apply, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (P_nonneg h t) zero_le_one]
    by_cases hS' : t ∈ S
    · rw [indicator_of_mem hS', ← ENNReal.ofReal_add (by positivity) (mul_nonneg hκ ha)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hS t hS']
      linarith
    · rw [indicator_of_notMem hS', add_zero]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  · obtain ⟨ha0, hb0⟩ := D_eq_zero_of_notMem ht hh0 hh1 hN
    rw [indicator_of_notMem hN, add_zero]
    by_cases hS' : t ∈ S
    · rw [indicator_of_mem hS']; simp [P, ha0, hb0]
    · rw [indicator_of_notMem hS']; simp [P, ha0, hb0]

/- ### The set where one quotient vanishes and the other is large -/

/-- The increments `2 / 3 ^ n`. -/
noncomputable def η (n : ℕ) : ℝ := 2 / 3 ^ n

theorem η_pos (n : ℕ) : 0 < η n := by unfold η; positivity

theorem η_succ (n : ℕ) : η (n + 1) = η n / 3 := by
  unfold η; rw [pow_succ]; field_simp

theorem η_le_one (n : ℕ) : η (n + 2) ≤ 1 := by
  unfold η
  rw [div_le_one (by positivity)]
  have : (3 : ℝ) ^ 2 ≤ 3 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem tendsto_η : Tendsto (fun n : ℕ ↦ η (n + 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ 2 * (1 / 3 : ℝ) ^ n) atTop (𝓝 (2 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2
  rw [mul_zero] at h
  have h' : (fun n : ℕ ↦ η n) = fun n : ℕ ↦ 2 * (1 / 3 : ℝ) ^ n := funext fun n ↦ by
    unfold η; rw [one_div, inv_pow]; ring
  have := h' ▸ h
  exact this.comp (tendsto_add_atTop_nat 2)

/-- The points `s ∈ [h, 1 - h]`, `h = 2 / 3 ^ n`, at which the Cantor function does not grow on
`[s - h, s]` and grows by at least `2⁻ⁿ` on `[s, s + h]`. -/
noncomputable def E (n : ℕ) : Set ℝ :=
  Icc (η n) (1 - η n) ∩ ({s | cantorStaircase (s - η n) = cantorStaircase s} ∩
    {s | (1 / 2 : ℝ) ^ n ≤ cantorStaircase (s + η n) - cantorStaircase s})

theorem measurableSet_E (n : ℕ) : MeasurableSet (E n) := by
  have c := continuous_cantorStaircase
  have h1 : IsClosed {s : ℝ | cantorStaircase (s - η n) = cantorStaircase s} :=
    isClosed_eq (c.comp (by fun_prop)) c
  have h2 : IsClosed {s : ℝ | (1 / 2 : ℝ) ^ n ≤ cantorStaircase (s + η n) - cantorStaircase s} :=
    isClosed_le continuous_const ((c.comp (by fun_prop)).sub c)
  exact (isClosed_Icc.inter (h1.inter h2)).measurableSet

theorem E_subset (n : ℕ) : E n ⊆ Icc 0 1 := fun t ht ↦
  ⟨by linarith [ht.1.1, η_pos n], by linarith [ht.1.2, η_pos n]⟩

theorem Icc_subset_E_two : Icc (5 / 9 : ℝ) (6 / 9) ⊆ E 2 := by
  intro s hs
  have hη : η 2 = 2 / 9 := by norm_num [η]
  have hs2 : cantorStaircase s = 1 / 2 :=
    cantorStaircase_eq_half ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hη]; constructor <;> linarith [hs.1, hs.2]
  · show cantorStaircase (s - η 2) = cantorStaircase s
    rw [hη, hs2, cantorStaircase_eq_half ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  · show (1 / 2 : ℝ) ^ 2 ≤ cantorStaircase (s + η 2) - cantorStaircase s
    have h1 : cantorStaircase (s + η 2) = 3 / 4 := by
      have := cantorStaircase_add_two_div_three (t := 3 * (s + η 2) - 2)
        (by rw [hη]; linarith [hs.1])
      have hmid : cantorStaircase (3 * (s + η 2) - 2) = 1 / 2 :=
        cantorStaircase_eq_half ⟨by rw [hη]; linarith [hs.1], by rw [hη]; linarith [hs.2]⟩
      rw [show (3 * (s + η 2) - 2 + 2) / 3 = s + η 2 by ring, hmid] at this
      rw [this]; norm_num
    rw [h1, hs2]; norm_num

theorem mul_three_mem_E {n : ℕ} {s : ℝ} (hs : 3 * s ∈ E n) : s ∈ E (n + 1) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hs
  have hp := η_pos n
  have hη := η_succ n
  have h3' : cantorStaircase (3 * s - η n) = cantorStaircase (3 * s) := h3
  have h4' : (1 / 2 : ℝ) ^ n ≤ cantorStaircase (3 * s + η n) - cantorStaircase (3 * s) := h4
  have e1 : cantorStaircase (s - η (n + 1)) = cantorStaircase (3 * s - η n) / 2 := by
    rw [← cantorStaircase_div_three (by linarith), hη]; congr 1; ring
  have e2 : cantorStaircase s = cantorStaircase (3 * s) / 2 := by
    rw [← cantorStaircase_div_three (by linarith)]; congr 1; ring
  have e3 : cantorStaircase (s + η (n + 1)) = cantorStaircase (3 * s + η n) / 2 := by
    rw [← cantorStaircase_div_three (by linarith), hη]; congr 1; ring
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · show cantorStaircase (s - η (n + 1)) = cantorStaircase s
    rw [e1, e2, h3']
  · show (1 / 2 : ℝ) ^ (n + 1) ≤ cantorStaircase (s + η (n + 1)) - cantorStaircase s
    rw [e3, e2, pow_succ]; linarith

theorem mul_three_sub_two_mem_E {n : ℕ} {s : ℝ} (hs : 3 * s - 2 ∈ E n) : s ∈ E (n + 1) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hs
  have hp := η_pos n
  have hη := η_succ n
  have h3' : cantorStaircase (3 * s - 2 - η n) = cantorStaircase (3 * s - 2) := h3
  have h4' : (1 / 2 : ℝ) ^ n ≤ cantorStaircase (3 * s - 2 + η n) - cantorStaircase (3 * s - 2) := h4
  have e1 : cantorStaircase (s - η (n + 1)) = 1 / 2 + cantorStaircase (3 * s - 2 - η n) / 2 := by
    rw [← cantorStaircase_add_two_div_three (by linarith), hη]; congr 1; ring
  have e2 : cantorStaircase s = 1 / 2 + cantorStaircase (3 * s - 2) / 2 := by
    rw [← cantorStaircase_add_two_div_three (by linarith)]; congr 1; ring
  have e3 : cantorStaircase (s + η (n + 1)) = 1 / 2 + cantorStaircase (3 * s - 2 + η n) / 2 := by
    rw [← cantorStaircase_add_two_div_three (by linarith), hη]; congr 1; ring
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · show cantorStaircase (s - η (n + 1)) = cantorStaircase s
    rw [e1, e2, h3']
  · show (1 / 2 : ℝ) ^ (n + 1) ≤ cantorStaircase (s + η (n + 1)) - cantorStaircase s
    rw [e3, e2, pow_succ]; linarith

theorem volume_E_succ (n : ℕ) : ENNReal.ofReal (2 / 3) * volume (E n) ≤ volume (E (n + 1)) := by
  have v1 : volume ((fun s : ℝ ↦ 3 * s) ⁻¹' E n) = ENNReal.ofReal (1 / 3) * volume (E n) := by
    rw [Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0)]
    congr 2
    rw [abs_of_pos (by norm_num)]; norm_num
  have hm1 : MeasurableSet ((fun s : ℝ ↦ 3 * s) ⁻¹' E n) :=
    (measurable_const_mul (3 : ℝ)) (measurableSet_E n)
  have hm2 : MeasurableSet ((fun s : ℝ ↦ s + -2 / 3) ⁻¹' ((fun s : ℝ ↦ 3 * s) ⁻¹' E n)) :=
    (measurable_id.add_const _) hm1
  have v2 : volume ((fun s : ℝ ↦ s + -2 / 3) ⁻¹' ((fun s : ℝ ↦ 3 * s) ⁻¹' E n)) =
      volume ((fun s : ℝ ↦ 3 * s) ⁻¹' E n) := measure_preimage_add_right _ _ _
  have hd : Disjoint ((fun s : ℝ ↦ 3 * s) ⁻¹' E n)
      ((fun s : ℝ ↦ s + -2 / 3) ⁻¹' ((fun s : ℝ ↦ 3 * s) ⁻¹' E n)) := by
    rw [Set.disjoint_left]
    intro s h1 h2
    have a : 3 * s ≤ 1 - η n := h1.1.2
    have b : η n ≤ 3 * (s + -2 / 3) := h2.1.1
    linarith [η_pos n]
  have hsub : (fun s : ℝ ↦ 3 * s) ⁻¹' E n ∪
      (fun s : ℝ ↦ s + -2 / 3) ⁻¹' ((fun s : ℝ ↦ 3 * s) ⁻¹' E n) ⊆ E (n + 1) := by
    rintro s (h | h)
    · exact mul_three_mem_E h
    · refine mul_three_sub_two_mem_E ?_
      have h' : 3 * (s + -2 / 3) ∈ E n := h
      rwa [show 3 * (s + -2 / 3) = 3 * s - 2 by ring] at h'
  calc ENNReal.ofReal (2 / 3) * volume (E n)
      = volume ((fun s : ℝ ↦ 3 * s) ⁻¹' E n)
        + volume ((fun s : ℝ ↦ s + -2 / 3) ⁻¹' ((fun s : ℝ ↦ 3 * s) ⁻¹' E n)) := by
        rw [v2, v1, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
    _ = volume ((fun s : ℝ ↦ 3 * s) ⁻¹' E n ∪
          (fun s : ℝ ↦ s + -2 / 3) ⁻¹' ((fun s : ℝ ↦ 3 * s) ⁻¹' E n)) := (measure_union hd hm2).symm
    _ ≤ volume (E (n + 1)) := measure_mono hsub

theorem volume_E_ge (n : ℕ) : ENNReal.ofReal (1 / 9 * (2 / 3) ^ n) ≤ volume (E (n + 2)) := by
  induction n with
  | zero =>
    calc ENNReal.ofReal (1 / 9 * (2 / 3) ^ 0) = volume (Icc (5 / 9 : ℝ) (6 / 9)) := by
          rw [Real.volume_Icc]; norm_num
      _ ≤ _ := measure_mono Icc_subset_E_two
  | succ n ih =>
    calc ENNReal.ofReal (1 / 9 * (2 / 3) ^ (n + 1))
        = ENNReal.ofReal (2 / 3) * ENNReal.ofReal (1 / 9 * (2 / 3) ^ n) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ ≤ ENNReal.ofReal (2 / 3) * volume (E (n + 2)) := by gcongr
      _ ≤ volume (E (n + 2 + 1)) := volume_E_succ _

theorem G_eq_staircase {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : G t = cantorStaircase t := by
  rcases ht.2.lt_or_eq with h | rfl
  · have hf : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨ht.1, h⟩
    simp [G, hf, Int.fract]
  · simp [G, cantorStaircase_zero, cantorStaircase_one]

theorem D_eq_zero_of_mem_E {n : ℕ} {t : ℝ} (ht : t ∈ E n) : D (η n) (t - η n) = 0 := by
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := ht
  have hp := η_pos n
  have h3' : cantorStaircase (t - η n) = cantorStaircase t := h3
  rw [D, sub_add_cancel, G_eq_staircase ⟨by linarith, by linarith⟩,
    G_eq_staircase ⟨by linarith, by linarith⟩, h3', sub_self, zero_div]

theorem le_D_of_mem_E {n : ℕ} {t : ℝ} (ht : t ∈ E n) : (1 / 2) ^ n / η n ≤ D (η n) t := by
  obtain ⟨⟨h1, h2⟩, -, h4⟩ := ht
  have hp := η_pos n
  have h4' : (1 / 2 : ℝ) ^ n ≤ cantorStaircase (t + η n) - cantorStaircase t := h4
  rw [D, G_eq_staircase ⟨by linarith, by linarith⟩, G_eq_staircase ⟨by linarith, by linarith⟩]
  exact div_le_div_of_nonneg_right h4' hp.le

/- ### Integrating the pointwise inequality -/

theorem lintegral_main {h : ℝ} (hh : 0 < h) :
    ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (1 + √2 / 2 * (D h t + D h (t - h))) =
      ENNReal.ofReal (1 + √2) := by
  have hm1 : Measurable fun t ↦ ENNReal.ofReal (D h t) :=
    (continuous_D h).measurable.ennreal_ofReal
  have hm2 : Measurable fun t ↦ ENNReal.ofReal (D h (t - h)) :=
    ((continuous_D h).comp (by fun_prop)).measurable.ennreal_ofReal
  have e : ∀ t, ENNReal.ofReal (1 + √2 / 2 * (D h t + D h (t - h))) =
      1 + ENNReal.ofReal (√2 / 2) * (ENNReal.ofReal (D h t) + ENNReal.ofReal (D h (t - h))) :=
    fun t ↦ by
      have ha := D_nonneg hh t
      have hb := D_nonneg hh (t - h)
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add ha hb, ENNReal.ofReal_one]
  have i1 : ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (D h t) = 1 := by
    simpa using lintegral_D hh 0
  have i2 : ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (D h (t - h)) = 1 := by
    simpa [sub_eq_add_neg] using lintegral_D hh (-h)
  simp_rw [e]
  rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left hm1, i1, i2, setLIntegral_const, Real.volume_Icc,
    ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg _), one_add_one_eq_two,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
  norm_num

theorem lintegral_E_ge (n : ℕ) :
    ENNReal.ofReal ((1 - √2 / 2) * ((1 / 2) ^ n / η n)) * volume (E n) ≤
      ∫⁻ t in Icc (0 : ℝ) 1,
        (E n).indicator (fun t ↦ ENNReal.ofReal ((1 - √2 / 2) * D (η n) t)) t := by
  calc ENNReal.ofReal ((1 - √2 / 2) * ((1 / 2) ^ n / η n)) * volume (E n)
      = ∫⁻ t in Icc (0 : ℝ) 1, (E n).indicator
          (fun _ ↦ ENNReal.ofReal ((1 - √2 / 2) * ((1 / 2) ^ n / η n))) t := by
        rw [lintegral_indicator_const (measurableSet_E n), Measure.restrict_apply (measurableSet_E n),
          inter_eq_left.mpr (E_subset n)]
    _ ≤ _ := lintegral_mono fun t ↦ by
        by_cases ht : t ∈ E n
        · rw [indicator_of_mem ht, indicator_of_mem ht]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_D_of_mem_E ht) kappa_nonneg)
        · rw [indicator_of_notMem ht, indicator_of_notMem ht]

/-- The lower bound for the one-increment integrals along `h = 2 / 3 ^ (n + 2)`. -/
theorem bound (n : ℕ) :
    ENNReal.ofReal (1 + √2) + ENNReal.ofReal ((1 - √2 / 2) / 8) ≤
      sakIntegral F (η (n + 2)) + volume (N (η (n + 2))) := by
  have hh0 : 0 < η (n + 2) := η_pos _
  have hh1 : η (n + 2) ≤ 1 := η_le_one n
  have hκ := kappa_nonneg
  have hmS : Measurable ((E (n + 2)).indicator
      fun t ↦ ENNReal.ofReal ((1 - √2 / 2) * D (η (n + 2)) t)) :=
    (((continuous_D (η (n + 2))).measurable.const_mul _).ennreal_ofReal).indicator
      (measurableSet_E _)
  have hmN : Measurable ((N (η (n + 2))).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_N _)
  have hconst : ENNReal.ofReal ((1 - √2 / 2) / 8) =
      ENNReal.ofReal ((1 - √2 / 2) * ((1 / 2) ^ (n + 2) / η (n + 2))) *
        ENNReal.ofReal (1 / 9 * (2 / 3) ^ n) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hκ (by positivity))]
    congr 1
    unfold η
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
    simp only [div_pow, pow_add, one_pow]
    field_simp
    ring
  calc ENNReal.ofReal (1 + √2) + ENNReal.ofReal ((1 - √2 / 2) / 8)
      ≤ ENNReal.ofReal (1 + √2) +
          ENNReal.ofReal ((1 - √2 / 2) * ((1 / 2) ^ (n + 2) / η (n + 2))) * volume (E (n + 2)) := by
        rw [hconst]; gcongr; exact volume_E_ge n
    _ ≤ (∫⁻ t in Icc (0 : ℝ) 1,
            ENNReal.ofReal (1 + √2 / 2 * (D (η (n + 2)) t + D (η (n + 2)) (t - η (n + 2)))))
          + ∫⁻ t in Icc (0 : ℝ) 1, (E (n + 2)).indicator
              (fun t ↦ ENNReal.ofReal ((1 - √2 / 2) * D (η (n + 2)) t)) t := by
        rw [lintegral_main hh0]; gcongr; exact lintegral_E_ge (n + 2)
    _ = ∫⁻ t in Icc (0 : ℝ) 1,
          (ENNReal.ofReal (1 + √2 / 2 * (D (η (n + 2)) t + D (η (n + 2)) (t - η (n + 2))))
            + (E (n + 2)).indicator
              (fun t ↦ ENNReal.ofReal ((1 - √2 / 2) * D (η (n + 2)) t)) t) :=
        (lintegral_add_right _ hmS).symm
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1,
          (ENNReal.ofReal (P (η (n + 2)) t) + (N (η (n + 2))).indicator 1 t) :=
        setLIntegral_mono' measurableSet_Icc fun t ht ↦
          key_ineq hh0 hh1 (fun s hs ↦ D_eq_zero_of_mem_E hs) ht
    _ = (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (P (η (n + 2)) t))
          + ∫⁻ t in Icc (0 : ℝ) 1, (N (η (n + 2))).indicator 1 t := lintegral_add_right _ hmN
    _ ≤ sakIntegral F (η (n + 2)) + volume (N (η (n + 2))) := by
        rw [sak_eq]
        gcongr
        calc ∫⁻ t in Icc (0 : ℝ) 1, (N (η (n + 2))).indicator 1 t
            ≤ ∫⁻ t, (N (η (n + 2))).indicator 1 t := setLIntegral_le_lintegral _ _
          _ = volume (N (η (n + 2))) := lintegral_indicator_one (measurableSet_N _)

theorem tendsto_volume_N : Tendsto (fun n : ℕ ↦ volume (N (η (n + 2)))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ 2 * volume (C (η (n + 2)))) atTop (𝓝 (2 * 0)) :=
    ENNReal.Tendsto.const_mul (tendsto_volume_C.comp tendsto_η) (Or.inr (by norm_num))
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le)
    fun n ↦ volume_N_le _

/- ### The area is at most `1 + √2` -/

/-- `p ↦ p 0 - p 1`. -/
noncomputable def L' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 2) - EuclideanSpace.proj (1 : Fin 2)

theorem L'_apply (p : EuclideanSpace ℝ (Fin 2)) : L' p = p 0 - p 1 := rfl

theorem norm_L'_apply_le (v : EuclideanSpace ℝ (Fin 2)) : ‖L' v‖ ≤ √2 * ‖v‖ := by
  rw [L'_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
    ← Real.sqrt_mul zero_le_two]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (v 0 + v 1)])

/-- The approximating Lipschitz surfaces. -/
noncomputable def φ' (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ψ h (L' p)

theorem hasFDerivAt_φ' (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (φ' h) ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (D h (L' p))).comp L') p :=
  (hasDerivAt_ψ h (L' p)).hasFDerivAt.comp p L'.hasFDerivAt

theorem norm_gradient_φ'_le {h : ℝ} (hh : 0 < h) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient (φ' h) p‖ ≤ √2 * D h (L' p) := by
  rw [gradient, LinearIsometryEquiv.norm_map, (hasFDerivAt_φ' h p).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := D_nonneg hh (L' p); positivity)
    fun v ↦ ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, norm_mul,
    Real.norm_eq_abs, abs_of_nonneg (D_nonneg hh (L' p))]
  have := norm_L'_apply_le v
  rw [Real.norm_eq_abs] at this
  calc |L' v| * D h (L' p) ≤ (√2 * ‖v‖) * D h (L' p) := by gcongr; exact D_nonneg hh _
    _ = √2 * D h (L' p) * ‖v‖ := by ring

theorem lipschitz_φ' {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) : ∃ K, LipschitzWith K (φ' h) := by
  have hψ : LipschitzWith (Real.toNNReal h⁻¹) (ψ h) := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (hasDerivAt_ψ h t).differentiableAt)
      fun t ↦ ?_
    rw [(hasDerivAt_ψ h t).deriv, ← NNReal.coe_le_coe, coe_nnnorm,
      Real.coe_toNNReal _ (inv_nonneg.mpr hh.le), Real.norm_eq_abs, abs_of_nonneg (D_nonneg hh t)]
    exact D_le hh h1 t
  exact ⟨_, hψ.comp L'.lipschitz⟩

theorem graphArea_φ'_le {h : ℝ} (hh : 0 < h) :
    graphArea unitSquare (φ' h) ≤ ENNReal.ofReal (1 + √2) := by
  have hpt : ∀ p, ENNReal.ofReal √(1 + ‖gradient (φ' h) p‖ ^ 2) ≤
      ENNReal.ofReal (1 + √2 * D h (p 0 - p 1)) := fun p ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hg := norm_gradient_φ'_le hh p
    have hn := norm_nonneg (gradient (φ' h) p)
    calc √(1 + ‖gradient (φ' h) p‖ ^ 2) ≤ √((1 + ‖gradient (φ' h) p‖) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + ‖gradient (φ' h) p‖ := Real.sqrt_sq (by positivity)
      _ ≤ _ := by rw [← L'_apply]; linarith
  have hmeas : Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (1 + √2 * D h (x - y))) :=
    (continuous_const.add (continuous_const.mul ((continuous_D h).comp
      (continuous_fst.sub continuous_snd)))).measurable.ennreal_ofReal
  calc graphArea unitSquare (φ' h) volume
      ≤ ∫⁻ p in unitSquare, ENNReal.ofReal (1 + √2 * D h (p 0 - p 1)) := by
        rw [graphArea]; exact lintegral_mono hpt
    _ = ∫⁻ y in Icc (0 : ℝ) 1, ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (1 + √2 * D h (x - y)) :=
        lintegral_unitSquare (fun x y ↦ ENNReal.ofReal (1 + √2 * D h (x - y))) hmeas
    _ = ∫⁻ y in Icc (0 : ℝ) 1, ENNReal.ofReal (1 + √2) := by
        refine lintegral_congr fun y ↦ ?_
        have hm : Measurable fun x ↦ ENNReal.ofReal (D h (x + -y)) :=
          ((continuous_D h).comp (by fun_prop)).measurable.ennreal_ofReal
        have : ∀ x, ENNReal.ofReal (1 + √2 * D h (x - y)) =
            1 + ENNReal.ofReal √2 * ENNReal.ofReal (D h (x + -y)) := fun x ↦ by
          rw [ENNReal.ofReal_add zero_le_one (by have := D_nonneg hh (x - y); positivity),
            ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_one, sub_eq_add_neg]
        simp_rw [this]
        rw [lintegral_add_left measurable_const, lintegral_const_mul _ hm, lintegral_D hh,
          setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg _)]
        norm_num
    _ = ENNReal.ofReal (1 + √2) := by rw [setLIntegral_const, Real.volume_Icc]; norm_num

theorem tendstoUniformlyOn_φ' :
    TendstoUniformlyOn (fun n : ℕ ↦ φ' (1 / ((n : ℝ) + 1))) (fun p ↦ F (p 0) (p 1)) atTop
      unitSquare := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous continuous_G.continuousOn :
      UniformContinuousOn G (Icc (-1 : ℝ) 2)) ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)]
    with n hn p hp
  have hh : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hL : L' p ∈ Icc (-1 : ℝ) 1 := by
    rw [L'_apply]; exact ⟨by linarith [hp.1.1, hp.2.2], by linarith [hp.1.2, hp.2.1]⟩
  obtain ⟨b1, b2⟩ := ψ_bounds hh (L' p)
  have hd := hU (L' p + 1 / ((n : ℝ) + 1))
    ⟨by linarith [hL.1], by linarith [hL.2, one_div_succ_le_one n]⟩
    (L' p) ⟨hL.1, by linarith [hL.2]⟩
    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at hd
  show dist (G (p 0 - p 1)) (ψ (1 / ((n : ℝ) + 1)) (L' p)) < ε
  rw [← L'_apply, Real.dist_eq, abs_lt]
  constructor <;> linarith [hd.1, hd.2]

theorem area_le :
    lebesgueGraphArea unitSquare (fun p ↦ F (p 0) (p 1)) ≤ ENNReal.ofReal (1 + √2) := by
  rw [lebesgueGraphArea]
  refine iInf_le_of_le (fun n : ℕ ↦ φ' (1 / ((n : ℝ) + 1)))
    (iInf_le_of_le (fun n ↦ lipschitz_φ' (by positivity) (one_div_succ_le_one n))
      (iInf_le_of_le tendstoUniformlyOn_φ' ?_))
  exact liminf_le_of_frequently_le'
    (Frequently.of_forall fun n ↦ graphArea_φ'_le (by positivity))

/- ### The counterexample -/

/-- **Scottish Book 185 in the entry's form, with one increment, is false**: for the surface
`z = G(x - y)` the integrals along `h = 2 / 3 ^ n` stay above `1 + √2 + (1 - 1 / √2) / 8`, while
the area is at most `1 + √2`. -/
theorem one_increment_false :
    ¬ ∀ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) →
      Tendsto (sakIntegral f) (𝓝[≠] 0)
        (𝓝 (lebesgueGraphArea unitSquare (fun p ↦ f (p 0) (p 1)))) := by
  intro H
  have hT := H F continuous_F
  have hη : Tendsto (fun n : ℕ ↦ η (n + 2)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_η, Eventually.of_forall fun n ↦ (η_pos _).ne'⟩
  have hlim := (hT.comp hη).add tendsto_volume_N
  have h1 : ENNReal.ofReal (1 + √2) + ENNReal.ofReal ((1 - √2 / 2) / 8) ≤
      lebesgueGraphArea unitSquare (fun p ↦ F (p 0) (p 1)) + 0 :=
    ge_of_tendsto' hlim fun n ↦ bound n
  rw [add_zero] at h1
  have h2 := h1.trans area_le
  have hc : 0 < (1 - √2 / 2) / 8 := by linarith [sqrt_two_lt_two]
  have hs : (0 : ℝ) ≤ 1 + √2 := by positivity
  rw [← ENNReal.ofReal_add hs hc.le, ENNReal.ofReal_le_ofReal_iff hs] at h2
  linarith

/-- The statement `scottish_book_185` (the negation of the diagonal version; until 2026-11-19 that
file recorded the diagonal version itself, as an open question). -/
theorem main : type_of% scottish_book_185 := one_increment_false

end Funktor.Open.P185
