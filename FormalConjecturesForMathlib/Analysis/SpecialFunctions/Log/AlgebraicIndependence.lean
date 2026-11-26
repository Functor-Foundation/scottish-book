/-
Copyright 2026 The Formal Conjectures Authors.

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
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Algebraic independence of `log(x - a₀), …, log(x - a_{m-1})`

`LogIndependence.not_eventually_logEval_eq_zero`: for `a₀ > a₁ > ⋯ > a_{m-1}` and a nonzero real
polynomial `Φ`, the function `x ↦ Φ(log(x - a₀), …, log(x - a_{m-1}))` is not identically zero on
any neighbourhood of a point `c > a₀`. In other words, no nonzero real polynomial relation among the
functions `log(x - aᵢ)` holds on any interval to the right of all `aᵢ` (algebraic independence in
this sense; the statement is not phrased with Mathlib's `AlgebraicIndependent`).

The proof is by induction on `m`. Expand `Φ` in powers of `log(x - a₀)`; the coefficients are
polynomials in the remaining logarithms, analytic at `a₀` and not identically zero near `a₀` by
induction, so they vanish at `a₀` to finite order. If the function vanished near `c`, it would
vanish on `(a₀, ∞)` (identity theorem), but as `x → a₀⁺` the term of least order and, among those,
highest power of the logarithm dominates the others (`not_eventually_sum_eq_zero`).

The steps of the induction are separate lemmas: `logEval_eq_zero_iff_of_fin_zero` (the case
`m = 0`), `logEval_eq_sum` (the expansion in powers of `log(x - a₀)`),
`eqOn_zero_of_eventually_logEval_eq_zero` (the identity theorem on `(a₀, ∞)`) and
`not_eventually_sum_mul_log_pow_eq_zero` (domination for coefficients analytic at `a₀` and not
identically zero near `a₀`).

Domination itself (`not_eventually_sum_eq_zero`) picks the dominant index with
`Finset.exists_max_of_min_image`, rescales the sum with `sum_pow_sub_mul_mul_inv` and takes the
limit with `tendsto_sum_dominated`, whose terms are handled by `tendsto_dominated_term`: the
dominant term by `tendsto_mul_log_pow_mul_inv_self`, terms with a lower power of the logarithm by
`tendsto_mul_log_pow_mul_inv_of_lt` and terms with a positive power of `x - a` by
`tendsto_pow_mul_mul_log_pow_mul_inv`.
-/

@[expose] public section

namespace LogIndependence

open Filter Topology

lemma tendsto_sub_nhdsGT (a : ℝ) : Tendsto (fun x ↦ x - a) (𝓝[>] a) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := ((continuous_sub_right a).tendsto a).mono_left (nhdsWithin_le_nhds (s := Set.Ioi a))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.2 (Set.mem_Ioi.1 hx)

lemma tendsto_log_sub (a : ℝ) : Tendsto (fun x ↦ Real.log (x - a)) (𝓝[>] a) atBot :=
  Real.tendsto_log_nhdsGT_zero.comp (tendsto_sub_nhdsGT a)

lemma eventually_log_sub_ne (a : ℝ) : ∀ᶠ x in 𝓝[>] a, Real.log (x - a) ≠ 0 :=
  ((tendsto_log_sub a).eventually (eventually_lt_atBot 0)).mono fun _ h ↦ h.ne

lemma tendsto_inv_pow_log (a : ℝ) {p : ℕ} (hp : p ≠ 0) :
    Tendsto (fun x ↦ (Real.log (x - a) ^ p)⁻¹) (𝓝[>] a) (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop hp).comp (tendsto_abs_atBot_atTop.comp (tendsto_log_sub a)))
  refine tendsto_zero_iff_norm_tendsto_zero.2 (h.congr fun x ↦ ?_)
  simp [Function.comp_def, _root_.norm_inv, norm_pow, Real.norm_eq_abs]

lemma tendsto_inv_pow_log' (a : ℝ) (p : ℕ) :
    Tendsto (fun x ↦ (Real.log (x - a) ^ p)⁻¹) (𝓝[>] a) (𝓝 (if p = 0 then 1 else 0)) := by
  split_ifs with hp
  · subst hp; simp
  · exact tendsto_inv_pow_log a hp

lemma tendsto_pow_mul_log_pow (a : ℝ) {e : ℕ} (he : e ≠ 0) (j : ℕ) :
    Tendsto (fun x ↦ (x - a) ^ e * Real.log (x - a) ^ j) (𝓝[>] a) (𝓝 0) := by
  have hs : Tendsto (fun x ↦ -Real.log (x - a)) (𝓝[>] a) atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_log_sub a)
  have hg := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp hs
  refine squeeze_zero_norm' ?_ hg
  have h1 : ∀ᶠ x in 𝓝[>] a, x - a ≤ 1 := by
    have := (tendsto_sub_nhdsGT a).mono_right nhdsWithin_le_nhds
    exact this.eventually (eventually_le_nhds one_pos)
  filter_upwards [h1, self_mem_nhdsWithin] with x hx1 hxa
  have ht : 0 < x - a := sub_pos.2 (Set.mem_Ioi.1 hxa)
  have hlog : Real.log (x - a) ≤ 0 := Real.log_nonpos ht.le hx1
  simp only [Function.comp_apply, neg_neg, Real.exp_log ht, norm_mul, norm_pow, Real.norm_eq_abs,
    abs_of_pos ht, abs_of_nonpos hlog]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.le hx1 he) (pow_nonneg (by linarith) _)

/-- If `v → c` as `x → a⁺`, then `v(x) log(x - a)^j / log(x - a)^j → c`. -/
lemma tendsto_mul_log_pow_mul_inv_self (a : ℝ) {v : ℝ → ℝ} {c : ℝ}
    (hv : Tendsto v (𝓝[>] a) (𝓝 c)) (j : ℕ) :
    Tendsto (fun x ↦ v x * (Real.log (x - a) ^ j * (Real.log (x - a) ^ j)⁻¹)) (𝓝[>] a) (𝓝 c) := by
  refine hv.congr' ?_
  filter_upwards [eventually_log_sub_ne a] with x hx
  rw [mul_inv_cancel₀ (pow_ne_zero _ hx), mul_one]

/-- If `v → c` as `x → a⁺` and `j < js`, then `v(x) log(x - a)^j / log(x - a)^js → 0`. -/
lemma tendsto_mul_log_pow_mul_inv_of_lt (a : ℝ) {v : ℝ → ℝ} {c : ℝ}
    (hv : Tendsto v (𝓝[>] a) (𝓝 c)) {j js : ℕ} (hj : j < js) :
    Tendsto (fun x ↦ v x * (Real.log (x - a) ^ j * (Real.log (x - a) ^ js)⁻¹)) (𝓝[>] a)
      (𝓝 0) := by
  have h1 := hv.mul (tendsto_inv_pow_log a (Nat.sub_ne_zero_of_lt hj))
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_log_sub_ne a] with x hx
  have hpow : Real.log (x - a) ^ js = Real.log (x - a) ^ j * Real.log (x - a) ^ (js - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj.le]
  rw [hpow, mul_inv, ← mul_assoc (Real.log (x - a) ^ j), mul_inv_cancel₀ (pow_ne_zero _ hx),
    one_mul]

/-- If `v → c` as `x → a⁺` and `e ≠ 0`, then `(x - a)^e v(x) log(x - a)^j / log(x - a)^js → 0`:
a positive power of `x - a` beats every power of the logarithm. -/
lemma tendsto_pow_mul_mul_log_pow_mul_inv (a : ℝ) {v : ℝ → ℝ} {c : ℝ}
    (hv : Tendsto v (𝓝[>] a) (𝓝 c)) {e : ℕ} (he : e ≠ 0) (j js : ℕ) :
    Tendsto (fun x ↦ (x - a) ^ e * v x * (Real.log (x - a) ^ j * (Real.log (x - a) ^ js)⁻¹))
      (𝓝[>] a) (𝓝 0) := by
  have h1 := ((tendsto_pow_mul_log_pow a he j).mul hv).mul (tendsto_inv_pow_log' a js)
  rw [zero_mul, zero_mul] at h1
  refine h1.congr fun x ↦ ?_
  ring

/-- One term of the domination argument, divided by `log (x - a) ^ js`: as `x → a⁺`,
`(x - a)^e v(x) log(x - a)^j / log(x - a)^js` tends to `v(a)` if `j = js` (then `e = 0`), and to `0`
otherwise, provided `j ≤ js` whenever `e = 0`. -/
lemma tendsto_dominated_term (a : ℝ) {v : ℝ → ℝ} (hv : ContinuousAt v a) {e j js : ℕ}
    (hjs : j = js → e = 0) (h : e = 0 → j ≤ js) :
    Tendsto (fun x ↦ (x - a) ^ e * v x * (Real.log (x - a) ^ j * (Real.log (x - a) ^ js)⁻¹))
      (𝓝[>] a) (𝓝 (if j = js then v a else 0)) := by
  have hvw : Tendsto v (𝓝[>] a) (𝓝 (v a)) := hv.tendsto.mono_left nhdsWithin_le_nhds
  by_cases he : e = 0
  · subst he
    simp only [pow_zero, one_mul]
    rcases (h rfl).lt_or_eq with hlt | rfl
    · rw [if_neg hlt.ne]
      exact tendsto_mul_log_pow_mul_inv_of_lt a hvw hlt
    · rw [if_pos rfl]
      exact tendsto_mul_log_pow_mul_inv_self a hvw j
  · rw [if_neg fun hj ↦ he (hjs hj)]
    exact tendsto_pow_mul_mul_log_pow_mul_inv a hvw he j js

/-- A nonempty finite set has an element `js` minimising `k` that is the largest of the minimisers
of `k`. -/
lemma _root_.Finset.exists_max_of_min_image {α β : Type*} [LinearOrder α] [LinearOrder β]
    (J : Finset α) (hJ : J.Nonempty) (k : α → β) :
    ∃ js ∈ J, (∀ j ∈ J, k js ≤ k j) ∧ ∀ j ∈ J, k j = k js → j ≤ js := by
  set J' := J.filter fun j ↦ k j = J.inf' hJ k
  have hne : J'.Nonempty := by
    obtain ⟨j, hj, hjk⟩ := J.exists_mem_eq_inf' hJ k
    exact ⟨j, Finset.mem_filter.2 ⟨hj, hjk.symm⟩⟩
  obtain ⟨hjsJ, hjsk⟩ := Finset.mem_filter.1 (J'.max'_mem hne)
  refine ⟨J'.max' hne, hjsJ, fun j hj ↦ ?_, fun j hj hjk ↦
    J'.le_max' j (Finset.mem_filter.2 ⟨hj, hjk.trans hjsk⟩)⟩
  rw [hjsk]
  exact J.inf'_le k hj

/-- Factoring `t ^ k₀ * L ^ js` out of `∑ t ^ k_j * w_j * L ^ j`, for `t ≠ 0` and `k₀ ≤ k_j`. -/
lemma sum_pow_sub_mul_mul_inv {𝕜 : Type*} [Field 𝕜] {t : 𝕜} (ht : t ≠ 0) (L : 𝕜)
    {J : Finset ℕ} {k : ℕ → ℕ} {k₀ : ℕ} (hk : ∀ j ∈ J, k₀ ≤ k j) (w : ℕ → 𝕜) (js : ℕ) :
    ∑ j ∈ J, t ^ (k j - k₀) * w j * (L ^ j * (L ^ js)⁻¹) =
      (∑ j ∈ J, t ^ k j * w j * L ^ j) * ((t ^ k₀)⁻¹ * (L ^ js)⁻¹) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [pow_sub₀ _ ht (hk j hj)]
  ring

/-- The sum `∑ (x - a)^{k_j} v_j(x) log(x - a)^j` divided by `(x - a)^{k_{js}} log(x - a)^{js}`
tends to `v_{js}(a)` as `x → a⁺`, when every `v_j` is continuous at `a` and `js ∈ J` minimises `k`
on `J` and is the largest of the minimisers. -/
lemma tendsto_sum_dominated (a : ℝ) {J : Finset ℕ} {k : ℕ → ℕ} {v : ℕ → ℝ → ℝ}
    (hv : ∀ j ∈ J, ContinuousAt (v j) a) {js : ℕ} (hjs : js ∈ J) (hmin : ∀ j ∈ J, k js ≤ k j)
    (hmax : ∀ j ∈ J, k j = k js → j ≤ js) :
    Tendsto (fun x ↦ ∑ j ∈ J, (x - a) ^ (k j - k js) * v j x *
      (Real.log (x - a) ^ j * (Real.log (x - a) ^ js)⁻¹)) (𝓝[>] a) (𝓝 (v js a)) := by
  have hsum : (∑ j ∈ J, if j = js then v j a else 0) = v js a := by
    rw [Finset.sum_ite_eq', if_pos hjs]
  rw [← hsum]
  exact tendsto_finsetSum _ fun j hj ↦ tendsto_dominated_term a (hv j hj)
    (fun h ↦ by rw [h, Nat.sub_self]) fun h ↦ hmax j hj (by have := hmin j hj; omega)

/-- **Domination.** A nonempty finite sum `∑ (x - a)^{k_j} v_j(x) log(x - a)^j` with `v_j`
continuous at `a` and `v_j(a) ≠ 0` is not identically zero on any right neighbourhood of `a`: the
term with the least `k_j` and, among those, the largest `j` dominates. -/
lemma not_eventually_sum_eq_zero (a : ℝ) (J : Finset ℕ) (hJ : J.Nonempty) (k : ℕ → ℕ)
    (v : ℕ → ℝ → ℝ) (hv : ∀ j ∈ J, ContinuousAt (v j) a) (hv0 : ∀ j ∈ J, v j a ≠ 0) :
    ¬ ∀ᶠ x in 𝓝[>] a, ∑ j ∈ J, (x - a) ^ k j * v j x * Real.log (x - a) ^ j = 0 := by
  intro hev
  obtain ⟨js, hjs, hmin, hmax⟩ := J.exists_max_of_min_image hJ k
  refine hv0 js hjs (tendsto_nhds_unique (tendsto_sum_dominated a hv hjs hmin hmax)
    (tendsto_const_nhds.congr' ?_))
  filter_upwards [hev, self_mem_nhdsWithin] with x hx hxa
  rw [sum_pow_sub_mul_mul_inv (sub_pos.2 (Set.mem_Ioi.1 hxa)).ne' _ hmin (fun j ↦ v j x), hx,
    zero_mul]

/-- **Domination, analytic form.** If the functions `u_j`, `j ∈ J` (nonempty), are analytic at `a`
and none of them vanishes identically near `a`, then `∑ u_j(x) log(x - a)^j` is not identically
zero on any right neighbourhood of `a`: each `u_j` vanishes at `a` to a finite order, so
`not_eventually_sum_eq_zero` applies. -/
lemma not_eventually_sum_mul_log_pow_eq_zero (a : ℝ) (J : Finset ℕ) (hJ : J.Nonempty)
    (u : ℕ → ℝ → ℝ) (hu : ∀ j ∈ J, AnalyticAt ℝ (u j) a)
    (hu0 : ∀ j ∈ J, ¬ ∀ᶠ x in 𝓝 a, u j x = 0) :
    ¬ ∀ᶠ x in 𝓝[>] a, ∑ j ∈ J, u j x * Real.log (x - a) ^ j = 0 := by
  have hord : ∀ j ∈ J, ∃ k : ℕ, ∃ g : ℝ → ℝ, AnalyticAt ℝ g a ∧ g a ≠ 0 ∧
      ∀ᶠ x in 𝓝 a, u j x = (x - a) ^ k * g x := fun j hj ↦ by
    simpa only [smul_eq_mul] using (hu j hj).exists_eventuallyEq_pow_smul_nonzero_iff.2 (hu0 j hj)
  choose! k g hg hg0 hkg using hord
  intro hev
  refine not_eventually_sum_eq_zero a J hJ k g (fun j hj ↦ (hg j hj).continuousAt) hg0 ?_
  filter_upwards [hev, nhdsWithin_le_nhds (J.eventually_all.2 hkg)] with x hx hk
  rw [← hx]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hk j hj]

/-- `Φ(log(x - a₀), …, log(x - a_{m-1}))`. -/
noncomputable def logEval {m : ℕ} (a : Fin m → ℝ) (Φ : MvPolynomial (Fin m) ℝ) (x : ℝ) : ℝ :=
  MvPolynomial.eval (fun i ↦ Real.log (x - a i)) Φ

lemma analyticAt_logEval {m : ℕ} (a : Fin m → ℝ) (Φ : MvPolynomial (Fin m) ℝ) {x : ℝ}
    (hx : ∀ i, a i < x) : AnalyticAt ℝ (logEval a Φ) x := by
  induction Φ using MvPolynomial.induction_on with
  | C c =>
    have : logEval a (MvPolynomial.C c) = fun _ ↦ c := by funext x; simp [logEval]
    rw [this]
    exact analyticAt_const
  | add p q hp hq =>
    have : logEval a (p + q) = fun x ↦ logEval a p x + logEval a q x := by
      funext x; simp [logEval]
    rw [this]
    exact hp.add hq
  | mul_X p i hp =>
    have : logEval a (p * MvPolynomial.X i) = fun x ↦ logEval a p x * Real.log (x - a i) := by
      funext x; simp [logEval]
    rw [this]
    have h1 : AnalyticAt ℝ (fun y : ℝ ↦ y - a i) x := by fun_prop
    exact hp.mul (h1.log (sub_pos.2 (hx i)))

/-- With no variables, `logEval a Φ` is the constant `Φ`; it vanishes at a point iff `Φ = 0`. -/
lemma logEval_eq_zero_iff_of_fin_zero (a : Fin 0 → ℝ) (Φ : MvPolynomial (Fin 0) ℝ) (x : ℝ) :
    logEval a Φ x = 0 ↔ Φ = 0 := by
  rw [logEval, MvPolynomial.eq_C_of_isEmpty Φ, MvPolynomial.eval_C, MvPolynomial.C_eq_zero]

/-- **Expansion in the first logarithm.** `Φ(log(x - a₀), …)` is a polynomial in `log(x - a₀)`
whose coefficients are the `logEval (Fin.tail a)` of the coefficients of `finSuccEquiv Φ`. -/
lemma logEval_eq_sum {m : ℕ} (a : Fin (m + 1) → ℝ) (Φ : MvPolynomial (Fin (m + 1)) ℝ) (x : ℝ) :
    logEval a Φ x = ∑ j ∈ (MvPolynomial.finSuccEquiv ℝ m Φ).support,
      logEval (Fin.tail a) ((MvPolynomial.finSuccEquiv ℝ m Φ).coeff j) x *
        Real.log (x - a 0) ^ j := by
  have hcons : (fun i ↦ Real.log (x - a i)) =
      Fin.cons (Real.log (x - a 0)) (fun i : Fin m ↦ Real.log (x - Fin.tail a i)) := by
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [Fin.tail]
  rw [logEval, hcons, MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map,
    Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rfl

/-- **Identity theorem for `logEval`.** If `logEval a Φ` vanishes near a point `c > b`, where
`b ≥ aᵢ` for all `i`, then it vanishes on `(b, ∞)`. -/
lemma eqOn_zero_of_eventually_logEval_eq_zero {m : ℕ} {a : Fin m → ℝ} {Φ : MvPolynomial (Fin m) ℝ}
    {b c : ℝ} (hb : ∀ i, a i ≤ b) (hc : b < c) (hev : ∀ᶠ x in 𝓝 c, logEval a Φ x = 0) :
    Set.EqOn (logEval a Φ) 0 (Set.Ioi b) :=
  AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun _ hx ↦ analyticAt_logEval a Φ fun i ↦ (hb i).trans_lt hx) isPreconnected_Ioi hc hev

/-- **Algebraic independence of `log(x - a_i)`.** For `a₀ > a₁ > ⋯` and `Φ ≠ 0`, the function
`Φ(log(x - a₀), …)` is not identically zero near any point `c > a₀`. -/
theorem not_eventually_logEval_eq_zero (m : ℕ) :
    ∀ (a : Fin m → ℝ), StrictAnti a → ∀ Φ : MvPolynomial (Fin m) ℝ, Φ ≠ 0 →
      ∀ c, (∀ i, a i < c) → ¬ ∀ᶠ x in 𝓝 c, logEval a Φ x = 0 := by
  induction m with
  | zero =>
    exact fun a _ Φ hΦ c _ hev ↦ hΦ ((logEval_eq_zero_iff_of_fin_zero a Φ c).1 hev.self_of_nhds)
  | succ m ih =>
    intro a ha Φ hΦ c hc hev
    have ha' : ∀ i, Fin.tail a i < a 0 := fun i ↦ ha (Fin.succ_pos i)
    have hΨ0 : MvPolynomial.finSuccEquiv ℝ m Φ ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ (MvPolynomial.finSuccEquiv ℝ m).injective]
    refine not_eventually_sum_mul_log_pow_eq_zero (a 0) _ (Polynomial.support_nonempty.2 hΨ0) _
      (fun _ _ ↦ analyticAt_logEval _ _ ha')
      (fun j hj ↦ ih _ (fun i j hij ↦ ha (Fin.succ_lt_succ_iff.2 hij)) _
        (Polynomial.mem_support_iff.1 hj) _ ha') ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← logEval_eq_sum, eqOn_zero_of_eventually_logEval_eq_zero
      (fun i ↦ ha.antitone (Fin.zero_le i)) (hc 0) hev hx, Pi.zero_apply]

end LogIndependence

end
