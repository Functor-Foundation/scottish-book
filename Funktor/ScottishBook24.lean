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
import FormalConjectures.ScottishBook.«24»
import FormalConjecturesForMathlib.MeasureTheory.Function.TranslationInMeasure

/-!
# Scottish Book Problem 24: proof (Mazur's "two small beers")

An additive functional `F` on a real Banach space `E` such that `t ↦ F (x t)` is Lebesgue
measurable for every continuous path `x : [0, 1] → E` is continuous. Labuda and Mauldin answered
the question affirmatively [LM84]; the argument below is independent of [LM84] (we did not have
access to that paper).

Suppose `F` is not continuous. Being additive, it is then discontinuous at `0`, so there are
`ε > 0` and vectors `u n` with `‖u n‖ ≤ 2⁻ⁿ` and `ε ≤ |F (u n)|`. Put
`x t = ∑ m, d m t • u m`, where `d m t = ramp (δ m) (fract (N m t))` is a continuous "smoothed
binary digit" at the scale `N m = 2 ^ (m + 3) ^ 2`: it is `0` on the first half of each period and
`1` on the second half, except on ramps of relative width `δ m = 2 ^ -(m + 5)`. The series
converges uniformly, so `x` is a continuous path.

Translate by half a period of the `n`-th digit, `τ n = 1 / (2 N n)`. The digits `m > n` are
unchanged (`τ n` is a multiple of their period), the digits `m < n` are unchanged outside windows
of width `2 δ m` before their ramps (`N m τ n ≤ δ m`), and the `n`-th digit flips between `0` and
`1`. Outside a set of measure at most `1/4` in `[0, 1/2]` therefore `x (t + τ n) - x t = ± u n`
exactly, and additivity gives `|F (x (t + τ n)) - F (x t)| = |F (u n)| ≥ ε`. Exactness matters:
`F` is not continuous, so no approximate version would do.

On the other hand `F ∘ x` agrees almost everywhere on `[0, 1]` with a measurable `g`, whose
translates converge to it in measure (`MeasureTheory.tendsto_volume_setOf_le_abs_sub_comp_add`;
the two null sets where `F ∘ x ≠ g` at `t` or at `t + τ` do not affect the bound): the set where
`|F (x (t + τ)) - F (x t)| ≥ ε` has measure tending to `0` as `τ → 0`. Since `τ n → 0`, this
contradicts the lower bound `1/4`.

## References

- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 24.
- [LM84] I. Labuda, R. D. Mauldin, *Problem 24 of the "Scottish Book" concerning additive
  functionals*, Colloq. Math. 48 (1984), 89–91, DOI 10.4064/cm-48-1-89-91.
-/

open MeasureTheory Set Filter Topology unitInterval

universe u

namespace Funktor.ScottishBook24

/- ### Smoothed digits -/

/-- The profile on `[0, 1]` of a `1`-periodic "smoothed digit" (composed with `Int.fract` in
`digit`): `0` on `[0, 1/2 - δ]`, `1` on `[1/2, 1 - δ]`, linear in between, with equal values `0`
at `0` and `1`. -/
noncomputable def ramp (δ r : ℝ) : ℝ :=
  min (max 0 (min 1 ((r - 1 / 2 + δ) / δ))) (max 0 (min 1 ((1 - r) / δ)))

theorem continuous_ramp (δ : ℝ) : Continuous (ramp δ) := by
  unfold ramp; fun_prop

theorem ramp_nonneg (δ r : ℝ) : 0 ≤ ramp δ r := le_min (le_max_left _ _) (le_max_left _ _)

theorem ramp_le_one (δ r : ℝ) : ramp δ r ≤ 1 :=
  (min_le_left _ _).trans (max_le zero_le_one (min_le_left _ _))

theorem ramp_eq_zero {δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ 1 / 2 - δ) : ramp δ r = 0 := by
  have h1 : (r - 1 / 2 + δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : 0 ≤ (1 - r) / δ := div_nonneg (by linarith) hδ.le
  unfold ramp
  rw [max_eq_left (min_le_of_right_le h1)]
  exact min_eq_left (le_max_left _ _)

theorem ramp_eq_one {δ r : ℝ} (hδ : 0 < δ) (hr : 1 / 2 ≤ r) (hr1 : r ≤ 1 - δ) : ramp δ r = 1 := by
  have h1 : 1 ≤ (r - 1 / 2 + δ) / δ := by rw [le_div_iff₀ hδ]; linarith
  have h2 : 1 ≤ (1 - r) / δ := by rw [le_div_iff₀ hδ]; linarith
  unfold ramp
  rw [min_eq_left h1, min_eq_left h2, max_eq_right zero_le_one, min_self]

theorem ramp_zero {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) : ramp δ 0 = 0 :=
  ramp_eq_zero hδ (by linarith)

theorem ramp_one (δ : ℝ) : ramp δ 1 = 0 := by
  unfold ramp
  simp only [sub_self, zero_div]
  rw [min_eq_right (zero_le_one), max_self]
  exact min_eq_right (le_max_left _ _)

/-- The smoothed `N`-th scale digit `t ↦ ramp δ (fract (N t))`. -/
noncomputable def digit (N : ℕ) (δ t : ℝ) : ℝ := ramp δ (Int.fract ((N : ℝ) * t))

theorem continuous_digit (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    Continuous (digit N δ) := by
  have h := ContinuousOn.comp_fract'' (continuous_ramp δ).continuousOn
    ((ramp_zero hδ hδ').trans (ramp_one δ).symm)
  exact h.comp (continuous_const.mul continuous_id)

/-- `fract (x + s) = fract x + s` when `0 ≤ s` and `fract x + s < 1`. -/
theorem fract_add_of_lt {x s : ℝ} (hs : 0 ≤ s) (h : Int.fract x + s < 1) :
    Int.fract (x + s) = Int.fract x + s := by
  rw [Int.fract_eq_iff]
  refine ⟨by linarith [Int.fract_nonneg x], h, ⌊x⌋, ?_⟩
  rw [Int.fract]; ring

/-- `fract (x + 1/2) = fract x - 1/2` when `1/2 ≤ fract x`. -/
theorem fract_add_half_of_le {x : ℝ} (h : 1 / 2 ≤ Int.fract x) :
    Int.fract (x + 1 / 2) = Int.fract x - 1 / 2 := by
  rw [Int.fract_eq_iff]
  refine ⟨by linarith, by linarith [Int.fract_lt_one x], ⌊x⌋ + 1, ?_⟩
  rw [Int.fract]; push_cast; ring


/- ### Scales and translations -/

/-- Exponents of the scales: `N m = 2 ^ (m + 3) ^ 2`. -/
def e (m : ℕ) : ℕ := (m + 3) ^ 2

/-- The scale of the `m`-th digit. -/
def N (m : ℕ) : ℕ := 2 ^ e m

/-- The width of the ramps of the `m`-th digit. -/
noncomputable def δ (m : ℕ) : ℝ := (1 / 2) ^ (m + 5)

/-- The `n`-th translation: half a period of the `n`-th digit. -/
noncomputable def τ (n : ℕ) : ℝ := 1 / (2 * N n)

theorem δ_pos (m : ℕ) : 0 < δ m := by unfold δ; positivity

theorem δ_le (m : ℕ) : δ m ≤ 1 / 32 := by
  unfold δ
  calc ((1 : ℝ) / 2) ^ (m + 5) ≤ (1 / 2) ^ 5 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 32 := by norm_num

theorem N_pos (m : ℕ) : (0 : ℝ) < N m := by unfold N; positivity

theorem τ_pos (n : ℕ) : 0 < τ n := by unfold τ; have := N_pos n; positivity

theorem τ_le (n : ℕ) : τ n ≤ 1 / 2 := by
  unfold τ
  have : (1 : ℝ) ≤ N n := by unfold N; exact_mod_cast Nat.one_le_two_pow
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

theorem shift_self (n : ℕ) : (N n : ℝ) * τ n = 1 / 2 := by
  unfold τ; field_simp [(N_pos n).ne']

theorem shift_gt {n m : ℕ} (h : n < m) :
    (N m : ℝ) * τ n = ((2 ^ (e m - e n - 1) : ℕ) : ℝ) := by
  have he : e n + 1 ≤ e m := by unfold e; nlinarith
  have hN : (N m : ℝ) = 2 * N n * 2 ^ (e m - e n - 1) := by
    unfold N; push_cast
    rw [mul_comm 2 _, mul_assoc, ← pow_succ', ← pow_add]
    congr 1; omega
  rw [hN]; unfold τ; push_cast; field_simp [(N_pos n).ne']

theorem shift_lt {m n : ℕ} (h : m < n) : (N m : ℝ) * τ n ≤ δ m := by
  have he : e m + (m + 5) ≤ e n + 1 := by unfold e; nlinarith
  unfold τ δ N
  rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  push_cast
  calc (2 : ℝ) ^ e m * 2 ^ (m + 5) = 2 ^ (e m + (m + 5)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (e n + 1) := pow_le_pow_right₀ (by norm_num) he
    _ = 2 * 2 ^ e n := by rw [pow_succ]; ring

theorem tendsto_τ : Tendsto τ atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ (τ_pos n).le) (fun n ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  unfold τ N
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
  have : n ≤ e n + 1 := by unfold e; nlinarith
  calc (2 : ℝ) ^ n ≤ 2 ^ (e n + 1) := pow_le_pow_right₀ (by norm_num) this
    _ = 2 * ((2 ^ e n : ℕ) : ℝ) := by push_cast; rw [pow_succ]; ring

/-- The bad window of the `m`-th digit: the fractional part `fract (N m t)` lies within `2 δ m`
below `1/2` or below `1`. -/
def Window (m : ℕ) (t : ℝ) : Prop :=
  Int.fract ((N m : ℝ) * t) ∈ Ioo (1 / 2 - 2 * δ m) (1 / 2) ∪ Ioo (1 - 2 * δ m) 1

theorem not_window {m : ℕ} {t : ℝ} (h : ¬ Window m t) :
    Int.fract ((N m : ℝ) * t) ≤ 1 / 2 - 2 * δ m ∨
      (1 / 2 ≤ Int.fract ((N m : ℝ) * t) ∧ Int.fract ((N m : ℝ) * t) ≤ 1 - 2 * δ m) := by
  by_contra hc
  push Not at hc
  have h1 := Int.fract_lt_one ((N m : ℝ) * t)
  refine h ?_
  by_cases h2 : Int.fract ((N m : ℝ) * t) < 1 / 2
  · exact Or.inl ⟨hc.1, h2⟩
  · exact Or.inr ⟨hc.2 (not_lt.1 h2), h1⟩

theorem digit_add_gt {n m : ℕ} (h : n < m) (t : ℝ) :
    digit (N m) (δ m) (t + τ n) = digit (N m) (δ m) t := by
  unfold digit
  rw [mul_add, shift_gt h, Int.fract_add_natCast]

theorem digit_add_lt {m n : ℕ} (h : m < n) {t : ℝ} (hw : ¬ Window m t) :
    digit (N m) (δ m) (t + τ n) = digit (N m) (δ m) t := by
  have hs := shift_lt h
  have hs0 : 0 ≤ (N m : ℝ) * τ n := mul_nonneg (N_pos m).le (τ_pos n).le
  have hδ := δ_pos m
  have hδ' := δ_le m
  unfold digit
  rw [mul_add]
  rcases not_window hw with hr | ⟨hr1, hr2⟩
  · rw [fract_add_of_lt hs0 (by linarith), ramp_eq_zero hδ (by linarith),
      ramp_eq_zero hδ (by linarith)]
  · rw [fract_add_of_lt hs0 (by linarith), ramp_eq_one hδ (by linarith) (by linarith),
      ramp_eq_one hδ hr1 (by linarith)]

theorem digit_add_self {n : ℕ} {t : ℝ} (hw : ¬ Window n t) :
    digit (N n) (δ n) (t + τ n) - digit (N n) (δ n) t = 1 ∨
      digit (N n) (δ n) (t + τ n) - digit (N n) (δ n) t = -1 := by
  have hδ := δ_pos n
  have hδ' := δ_le n
  unfold digit
  rw [mul_add, shift_self]
  rcases not_window hw with hr | ⟨hr1, hr2⟩
  · left
    have h0 := Int.fract_nonneg ((N n : ℝ) * t)
    rw [fract_add_of_lt (by norm_num) (by linarith), ramp_eq_one hδ (by linarith) (by linarith),
      ramp_eq_zero hδ (by linarith)]
    norm_num
  · right
    rw [fract_add_half_of_le hr1, ramp_eq_zero hδ (by linarith), ramp_eq_one hδ hr1 (by linarith)]
    norm_num


/- ### Measure of the windows -/

theorem volume_fract_mem_Ioo_le {M : ℕ} (hM : 0 < M) {a w : ℝ} (ha : 0 ≤ a) :
    volume {t ∈ Icc (0 : ℝ) 1 | Int.fract ((M : ℝ) * t) ∈ Ioo a (a + w)} ≤ ENNReal.ofReal w := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  calc volume {t ∈ Icc (0 : ℝ) 1 | Int.fract ((M : ℝ) * t) ∈ Ioo a (a + w)}
      ≤ volume (⋃ k ∈ Finset.range M, Icc ((k + a) / M) ((k + a + w) / M)) := by
        refine measure_mono fun t ⟨ht, hf⟩ ↦ ?_
        have hk0 : 0 ≤ ⌊(M : ℝ) * t⌋ := Int.floor_nonneg.2 (mul_nonneg hM'.le ht.1)
        have hdec := Int.floor_add_fract ((M : ℝ) * t)
        have hkM : ⌊(M : ℝ) * t⌋ < M := by
          by_contra hc
          push Not at hc
          have h1 : (M : ℝ) ≤ ⌊(M : ℝ) * t⌋ := by exact_mod_cast hc
          have h2 : (M : ℝ) * t ≤ M := by nlinarith [ht.2]
          have := Int.floor_le ((M : ℝ) * t)
          have h3 : Int.fract ((M : ℝ) * t) = 0 := by
            rw [Int.fract]; linarith
          linarith [hf.1]
        refine mem_biUnion (x := ⌊(M : ℝ) * t⌋.toNat)
          (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) ?_
        have hk : ((⌊(M : ℝ) * t⌋.toNat : ℕ) : ℝ) = ⌊(M : ℝ) * t⌋ := by
          exact_mod_cast Int.toNat_of_nonneg hk0
        rw [hk]
        constructor
        · rw [div_le_iff₀ hM']; linarith [hf.1]
        · rw [le_div_iff₀ hM']; linarith [hf.2]
    _ ≤ ∑ k ∈ Finset.range M, volume (Icc (((k : ℕ) + a) / M) ((k + a + w) / M)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ k ∈ Finset.range M, ENNReal.ofReal (w / M) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.volume_Icc]; congr 1; field_simp; ring
    _ = ENNReal.ofReal w := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul hM'.le]
        congr 1; field_simp

theorem volume_window_le (m : ℕ) :
    volume {t ∈ Icc (0 : ℝ) 1 | Window m t} ≤ ENNReal.ofReal (4 * δ m) := by
  have hδ := δ_pos m
  have hδ' := δ_le m
  have hN : 0 < N m := by unfold N; positivity
  have hsub : {t ∈ Icc (0 : ℝ) 1 | Window m t} ⊆
      {t ∈ Icc (0 : ℝ) 1 | Int.fract ((N m : ℝ) * t) ∈ Ioo (1 / 2 - 2 * δ m)
        (1 / 2 - 2 * δ m + 2 * δ m)} ∪
      {t ∈ Icc (0 : ℝ) 1 | Int.fract ((N m : ℝ) * t) ∈ Ioo (1 - 2 * δ m)
        (1 - 2 * δ m + 2 * δ m)} := by
    rintro t ⟨ht, hw | hw⟩
    · exact Or.inl ⟨ht, by simpa using hw⟩
    · exact Or.inr ⟨ht, by simpa using hw⟩
  calc volume {t ∈ Icc (0 : ℝ) 1 | Window m t}
      ≤ ENNReal.ofReal (2 * δ m) + ENNReal.ofReal (2 * δ m) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
          (volume_fract_mem_Ioo_le hN (by linarith))
          (volume_fract_mem_Ioo_le hN (by linarith))))
    _ = ENNReal.ofReal (4 * δ m) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

/-- The good set for the `n`-th translation: points of `[0, 1/2]` outside the windows of the
digits `m ≤ n`. -/
def Good (n : ℕ) : Set ℝ := {t ∈ Icc (0 : ℝ) (1 / 2) | ∀ m ≤ n, ¬ Window m t}

theorem volume_good (n : ℕ) : ENNReal.ofReal (1 / 4) ≤ volume (Good n) := by
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆
      Good n ∪ ⋃ m ∈ Finset.range (n + 1), {t ∈ Icc (0 : ℝ) 1 | Window m t} := by
    intro t ht
    by_cases h : ∀ m ≤ n, ¬ Window m t
    · exact Or.inl ⟨ht, h⟩
    · push Not at h
      obtain ⟨m, hm, hw⟩ := h
      exact Or.inr (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
        ⟨⟨ht.1, by linarith [ht.2]⟩, hw⟩)
  have hsum : ∑ m ∈ Finset.range (n + 1), 4 * δ m ≤ 1 / 4 := by
    have h1 : ∑ m ∈ Finset.range (n + 1), 4 * δ m =
        1 / 8 * ∑ m ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      unfold δ; rw [pow_add]; ring
    rw [h1]
    linarith [sum_geometric_two_le (n + 1)]
  have h := (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m _ ↦ volume_window_le m))))
  rw [Real.volume_Icc, ← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by linarith [δ_pos m]] at h
  have h2 := h.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hsum))
  have h3 : ENNReal.ofReal (1 / 2 - 0) = ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [h3] at h2
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2


/- ### The theorem -/

/-- **Scottish Book Problem 24** (Mazur; answered by Labuda and Mauldin): an additive functional
on a Banach space that is measurable along every continuous path is continuous. -/
theorem scottish_book_24 (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E →+ ℝ) (hF : ∀ x : C(I, E), AEMeasurable (fun t ↦ F (x t))) : Continuous F := by
  by_contra hc
  -- small vectors with values at least `ε`
  obtain ⟨ε, hε, hu⟩ : ∃ ε > 0, ∀ n : ℕ, ∃ u : E, ‖u‖ ≤ (1 / 2) ^ n ∧ ε ≤ |F u| := by
    by_contra h
    push Not at h
    refine hc (continuous_of_continuousAt_zero F ?_)
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := h ε hε
    refine ⟨(1 / 2) ^ n, by positivity, fun y hy ↦ ?_⟩
    rw [dist_zero_right] at hy
    simpa [map_zero] using hn y hy.le
  choose u hu1 hu2 using hu
  have hgeom : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hbound : ∀ m t, ‖digit (N m) (δ m) t • u m‖ ≤ (1 / 2) ^ m := fun m t ↦ by
    rw [norm_smul, Real.norm_eq_abs, digit, abs_of_nonneg (ramp_nonneg _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ramp_le_one _ _)).trans (hu1 m)
  have hsum : ∀ t, Summable fun m ↦ digit (N m) (δ m) t • u m := fun t ↦
    Summable.of_norm_bounded hgeom fun m ↦ hbound m t
  -- the path
  set x : ℝ → E := fun t ↦ ∑' m, digit (N m) (δ m) t • u m with hxdef
  have hx : Continuous x := continuous_tsum
    (fun m ↦ (continuous_digit _ (δ_pos m) ((δ_le m).trans (by norm_num))).smul continuous_const)
    hgeom hbound
  have key : ∀ n t, (∀ m ≤ n, ¬ Window m t) → ε ≤ |F (x (t + τ n)) - F (x t)| := by
    intro n t hw
    have hdiff : x (t + τ n) - x t =
        (digit (N n) (δ n) (t + τ n) - digit (N n) (δ n) t) • u n := by
      simp only [hxdef]
      rw [← (hsum _).tsum_sub (hsum _)]
      simp_rw [← sub_smul]
      refine tsum_eq_single n fun m hm ↦ ?_
      rcases lt_or_gt_of_ne hm with h | h
      · rw [digit_add_lt h (hw m h.le), sub_self, zero_smul]
      · rw [digit_add_gt h, sub_self, zero_smul]
    rw [← map_sub, hdiff]
    rcases digit_add_self (hw n le_rfl) with h | h
    · rw [h, one_smul]; exact hu2 n
    · rw [h, neg_one_smul, map_neg, abs_neg]; exact hu2 n
  -- measurability of `F ∘ x` on `[0, 1]`
  have hm : AEMeasurable (fun t ↦ F (x t)) (volume.restrict (Icc 0 1)) := by
    have h := hF ⟨fun t ↦ x t, hx.comp continuous_subtype_val⟩
    have h' : AEMeasurable (fun t ↦ F (x t)) (Measure.map Subtype.val (volume : Measure I)) :=
      unitInterval.measurableEmbedding_coe.aemeasurable_map_iff.2 h
    rwa [unitInterval.measurePreserving_coe.map_eq] at h'
  set g := hm.mk _ with hgdef
  have hg : Measurable g := hm.measurable_mk
  have hfg := hm.ae_eq_mk
  set N0 := {t | t ∈ Icc (0 : ℝ) 1 ∧ F (x t) ≠ g t} with hN0def
  have hN0 : volume N0 = 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hfg
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hfg] with t ht ⟨h1, h2⟩
    exact h2 (ht h1)
  have hT := (tendsto_volume_setOf_le_abs_sub_comp_add hg 0 1 hε).comp tendsto_τ
  obtain ⟨n, hn⟩ := (hT.eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.2 (by norm_num : (0 : ℝ) < 1 / 4)))).exists
  have hsub : Good n ⊆ {t ∈ Icc 0 1 | ε ≤ |g (t + τ n) - g t|} ∪ N0 ∪
      (fun t ↦ t + τ n) ⁻¹' N0 := by
    rintro t ⟨ht, hw⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have htτ : t + τ n ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [ht.1, τ_pos n], by linarith [ht.2, τ_le n]⟩
    by_cases h1 : t ∈ N0
    · exact Or.inl (Or.inr h1)
    by_cases h2 : t + τ n ∈ N0
    · exact Or.inr h2
    have e1 : F (x t) = g t := by by_contra h; exact h1 ⟨htI, h⟩
    have e2 : F (x (t + τ n)) = g (t + τ n) := by by_contra h; exact h2 ⟨htτ, h⟩
    refine Or.inl (Or.inl ⟨htI, ?_⟩)
    rw [← e1, ← e2]
    exact key n t hw
  have h := (volume_good n).trans ((measure_mono hsub).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)))
  rw [measure_preimage_add_right, hN0, add_zero, add_zero] at h
  exact absurd hn (not_lt.2 h)

example : type_of% scottish_book_24.{u} = type_of% _root_.ScottishBook24.scottish_book_24.{u} := rfl

end Funktor.ScottishBook24
