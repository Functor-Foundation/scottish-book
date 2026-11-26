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
import Funktor.P41.Fin.Match
import Funktor.P41.Fin.Rigid

/-!
# Almost isometries of the polygons are close to `± id` (Problem 41, finite-dimensional variant)

The base determinants `d⁰ k l = det (V⁰ k, V⁰ l)` have absolute values `≥ β > 0` off the diagonal
and pairwise separated by `γ > 0` on distinct unordered pairs (both constants from finiteness).
For parameters in a ball of radius `ρ` with `ρ` small (`Good n ρ`) and `(μ - 1) * A n ≤ ρ`, the
vertex matching of `exists_match` gives an injective `τ` and signs `f`; the determinants of the
matched vertices satisfy the hypothesis of `rigid`, so `τ = id` and the sign is common
(`rigid_step`).
-/

namespace ScottishBook41.Fin

open Set Real

variable {n : ℕ}

variable (n) in
/-- The base determinants. -/
noncomputable def d₀ (k l : Fin (n + 2)) : ℝ := det2 (V₀ (n + 2) k) (V₀ (n + 2) l)

variable (n) in
theorem exists_beta : ∃ β > 0, ∀ k l : Fin (n + 2), k ≠ l → β ≤ |d₀ n k l| :=
  Finite.exists_pos_forall_le (fun p : Fin (n + 2) × Fin (n + 2) => |d₀ n p.1 p.2|)
    (fun p => p.1 ≠ p.2) (fun _ hp => abs_det2_V₀_pos hp) |>.imp
    fun _ ⟨hb, h⟩ => ⟨hb, fun k l hkl => h (k, l) hkl⟩

/-- Two ordered pairs of distinct indices that are distinct as unordered pairs. -/
def OtherPair {ι : Type*} (k l p q : ι) : Prop :=
  k ≠ l ∧ p ≠ q ∧ ¬ ((k = p ∧ l = q) ∨ (k = q ∧ l = p))

variable (n) in
theorem exists_gamma : ∃ γ > 0, ∀ k l p q : Fin (n + 2), OtherPair k l p q →
    γ ≤ |(|d₀ n k l| - |d₀ n p q|)| :=
  Finite.exists_pos_forall_le
    (fun x : (Fin (n + 2) × Fin (n + 2)) × (Fin (n + 2) × Fin (n + 2)) =>
      |(|d₀ n x.1.1 x.1.2| - |d₀ n x.2.1 x.2.2|)|)
    (fun x => OtherPair x.1.1 x.1.2 x.2.1 x.2.2)
    (fun _ ⟨h1, h2, h3⟩ => abs_pos.2 (sub_ne_zero.2 fun h => h3 (abs_det2_V₀_inj h1 h2 h))) |>.imp
    fun _ ⟨hg, h⟩ => ⟨hg, fun k l p q hx => h ((k, l), (p, q)) hx⟩

variable (n) in
/-- Lower bound for the base determinants. -/
noncomputable def β : ℝ := (exists_beta n).choose

variable (n) in
/-- Separation of the base determinants. -/
noncomputable def γ : ℝ := (exists_gamma n).choose

theorem β_pos : 0 < β n := (exists_beta n).choose_spec.1

theorem β_le {k l : Fin (n + 2)} (hkl : k ≠ l) : β n ≤ |d₀ n k l| :=
  (exists_beta n).choose_spec.2 k l hkl

theorem γ_pos : 0 < γ n := (exists_gamma n).choose_spec.1

theorem γ_le {k l p q : Fin (n + 2)} (h : OtherPair k l p q) :
    γ n ≤ |(|d₀ n k l| - |d₀ n p q|)| :=
  (exists_gamma n).choose_spec.2 k l p q h

/-- The smallness conditions on the radius `ρ`. -/
structure Good (n : ℕ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  lt_quarter : ρ < 1 / 4
  small : (4 + g₀ n / 2) * ρ < g₀ n ^ 2 / 4
  gap : 4 * ρ < g₀ n
  beta : 12 * ρ < β n
  e_beta : (16 + 132 / β n) * ρ < β n
  e_gamma : 2 * ((16 + 132 / β n) * ρ) < γ n

theorem Good.toSmall {ρ : ℝ} (h : Good n ρ) : Small n ρ :=
  ⟨h.pos.le, h.lt_quarter.le, h.small.le⟩

theorem V_eq_vert (t : Fin (n * 2) → ℝ) (k : Fin (n + 2)) : V t k = vert t (false, k) := by
  simp [vert, sg]

theorem norm_V_le {ρ : ℝ} (hρ : ρ < 1 / 4) {t : Fin (n * 2) → ℝ} (ht : ‖t‖ ≤ ρ)
    (k : Fin (n + 2)) : ‖V t k‖ ≤ 2 := by
  rw [V_eq_vert]; exact (norm_vert_le t _).trans (by linarith)

theorem abs_det2_V_sub_d₀ {ρ : ℝ} (hρ : ρ < 1 / 4) {t : Fin (n * 2) → ℝ} (ht : ‖t‖ ≤ ρ)
    (k l : Fin (n + 2)) : |det2 (V t k) (V t l) - d₀ n k l| ≤ 6 * ρ := by
  have h := abs_det2_sub_le (V t k) (V t l) (V₀ (n + 2) k) (V₀ (n + 2) l)
  have hk : ‖V t k - V₀ (n + 2) k‖ ≤ ρ := by
    simp only [V, add_sub_cancel_left]; exact (norm_δ_le t k).trans ht
  have hl : ‖V t l - V₀ (n + 2) l‖ ≤ ρ := by
    simp only [V, add_sub_cancel_left]; exact (norm_δ_le t l).trans ht
  have h2 := norm_V_le hρ ht l
  have h1 := norm_V₀_le (n + 2) k
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans ht
  refine h.trans ?_
  nlinarith [norm_nonneg (V t k - V₀ (n + 2) k), norm_nonneg (V₀ (n + 2) k),
    norm_nonneg (V t l - V₀ (n + 2) l)]

theorem exists_three (hn : 1 ≤ n) (k : Fin (n + 2)) :
    ∃ l j : Fin (n + 2), l ≠ k ∧ j ≠ k ∧ l ≠ j := by
  have h3 : 2 < n + 2 := by omega
  by_cases h0 : (k : ℕ) = 0
  · exact ⟨⟨1, by omega⟩, ⟨2, h3⟩, by simp [Fin.ext_iff, h0], by simp [Fin.ext_iff, h0],
      by simp [Fin.ext_iff]⟩
  by_cases h1 : (k : ℕ) = 1
  · exact ⟨⟨0, by omega⟩, ⟨2, h3⟩, by simp [Fin.ext_iff, h1], by simp [Fin.ext_iff, h1],
      by simp [Fin.ext_iff]⟩
  · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]; omega,
      by simp [Fin.ext_iff]; omega, by simp⟩

/-- **Rigidity step.** For small `ρ` and `μ`, an almost isometry between two polygons of the family
sends each vertex `V s k` close to `φ • V t k` with a common sign `φ = ± 1`. -/
theorem rigid_step (hn : 1 ≤ n) {ρ : ℝ} (hg : Good n ρ) {s t : Fin (n * 2) → ℝ}
    (hs : ‖s‖ ≤ ρ) (ht : ‖t‖ ≤ ρ) (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) {μ : ℝ} (hμ : 0 < μ)
    (h₁ : ∀ x, gauge (convexHull ℝ (range (vert s))) x ≤
      gauge (convexHull ℝ (range (vert t))) (T x))
    (h₂ : ∀ x, gauge (convexHull ℝ (range (vert t))) (T x) ≤
      μ * gauge (convexHull ℝ (range (vert s))) x)
    (hμη : (μ - 1) * A n ≤ ρ) :
    ∃ φ : ℝ, |φ| = 1 ∧ ∀ k, ‖T (V s k) - φ • V t k‖ ≤ (μ - 1) * A n := by
  set ε := (μ - 1) * A n with hε
  have hρ4 := hg.lt_quarter
  have hρ0 := hg.pos
  choose σ hσ using exists_match hg.toSmall ht T hμ h₁ h₂
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hσ (false, 0))
  set τ : Fin (n + 2) → Fin (n + 2) := fun k => (σ (false, k)).2 with hτdef
  set f : Fin (n + 2) → ℝ := fun k => sg (σ (false, k)).1 with hfdef
  have hf : ∀ k, |f k| = 1 := fun k => abs_sg _
  have hff : ∀ k, f k * f k = 1 := fun k => sg_mul_self _
  have hclose : ∀ k, ‖T (V s (τ k)) - f k • V t k‖ ≤ ε := by
    intro k
    have h := hσ (false, k)
    have e1 : vert s (σ (false, k)) = f k • V s (τ k) := rfl
    rw [e1, ← V_eq_vert, map_smul] at h
    have : T (V s (τ k)) - f k • V t k = f k • (f k • T (V s (τ k)) - V t k) := by
      rw [smul_sub, smul_smul, hff, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, hf, one_mul]
    exact h
  -- `τ` is injective
  have hτ : Function.Injective τ := by
    intro k l hkl
    by_contra hne
    have h1 := hclose k
    have h2 := hclose l
    rw [show τ k = τ l from hkl] at h1
    have hsep := norm_vert_sub_vert ht (i := ((σ (false, k)).1, k)) (j := ((σ (false, l)).1, l))
      (by simp [hne])
    have hv : ‖f k • V t k - f l • V t l‖ ≤ 2 * ε := by
      have : f k • V t k - f l • V t l =
          (T (V s (τ l)) - f l • V t l) - (T (V s (τ l)) - f k • V t k) := by abel
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
    have : vert t ((σ (false, k)).1, k) - vert t ((σ (false, l)).1, l) =
        f k • V t k - f l • V t l := rfl
    rw [this] at hsep
    linarith [hg.gap]
  -- norms
  have hVt : ∀ k, ‖V t k‖ ≤ 2 := norm_V_le hρ4 ht
  have hfV : ∀ k, ‖f k • V t k‖ ≤ 2 := fun k => by
    rw [norm_smul, Real.norm_eq_abs, hf, one_mul]; exact hVt k
  have hTW : ∀ k, ‖T (V s (τ k))‖ ≤ 3 := fun k => by
    have h := norm_le_norm_add_norm_sub' (T (V s (τ k))) (f k • V t k)
    linarith [hclose k, hfV k]
  -- determinants
  set a := det2 (T ![1, 0]) (T ![0, 1]) with ha
  have hdet : ∀ k l, |a * det2 (V s (τ k)) (V s (τ l)) - f k * f l * det2 (V t k) (V t l)| ≤
      10 * ε := by
    intro k l
    have h := abs_det2_sub_le (T (V s (τ k))) (T (V s (τ l))) (f k • V t k) (f l • V t l)
    rw [det2_map] at h
    have e : det2 (f k • V t k) (f l • V t l) = f k * f l * det2 (V t k) (V t l) := by
      simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
    rw [e] at h
    refine h.trans ?_
    have := hclose k
    have := hclose l
    nlinarith [hTW l, hfV k, norm_nonneg (T (V s (τ k)) - f k • V t k),
      norm_nonneg (T (V s (τ l)) - f l • V t l), norm_nonneg (f k • V t k)]
  have hdW := abs_det2_V_sub_d₀ hρ4 hs
  have hdV := abs_det2_V_sub_d₀ hρ4 ht
  have hβ := β_pos (n := n)
  -- `|a|` is bounded
  have hab : |a| ≤ 22 / β n := by
    have hne : τ (k₀ n) ≠ τ (k₁ n) := fun h => k₀_ne_k₁ n (hτ h)
    have hlow : β n / 2 ≤ |det2 (V s (τ (k₀ n))) (V s (τ (k₁ n)))| := by
      have h1 := β_le hne
      have h2 := hdW (τ (k₀ n)) (τ (k₁ n))
      have h3 := abs_sub_abs_le_abs_sub (d₀ n (τ (k₀ n)) (τ (k₁ n)))
        (det2 (V s (τ (k₀ n))) (V s (τ (k₁ n))))
      rw [abs_sub_comm] at h3
      linarith [hg.beta]
    have hup : |a| * |det2 (V s (τ (k₀ n))) (V s (τ (k₁ n)))| ≤ 11 := by
      rw [← abs_mul]
      have h1 := hdet (k₀ n) (k₁ n)
      have h2 : |f (k₀ n) * f (k₁ n) * det2 (V t (k₀ n)) (V t (k₁ n))| ≤ 8 := by
        rw [abs_mul, abs_mul, hf, hf, one_mul, one_mul]
        refine (abs_det2_le _ _).trans ?_
        nlinarith [hVt (k₀ n), hVt (k₁ n), norm_nonneg (V t (k₀ n)), norm_nonneg (V t (k₁ n))]
      have h3 := abs_sub_abs_le_abs_sub (a * det2 (V s (τ (k₀ n))) (V s (τ (k₁ n))))
        (f (k₀ n) * f (k₁ n) * det2 (V t (k₀ n)) (V t (k₁ n)))
      linarith
    rw [le_div_iff₀ hβ]
    nlinarith [abs_nonneg a]
  -- the hypothesis of `rigid`
  set e := (16 + 132 / β n) * ρ with he
  have hrel : ∀ k l, |f k * f l * a * d₀ n (τ k) (τ l) - d₀ n k l| ≤ e := by
    intro k l
    set X := f k * f l with hX
    have hX1 : |X| = 1 := by rw [hX, abs_mul, hf, hf, one_mul]
    have hXX : X * X = 1 := by
      rw [hX, show f k * f l * (f k * f l) = (f k * f k) * (f l * f l) by ring, hff, hff,
        one_mul]
    have hid : X * a * d₀ n (τ k) (τ l) - d₀ n k l =
        X * (a * (d₀ n (τ k) (τ l) - det2 (V s (τ k)) (V s (τ l)))) +
        X * (a * det2 (V s (τ k)) (V s (τ l)) - X * det2 (V t k) (V t l)) +
        (det2 (V t k) (V t l) - d₀ n k l) := by
      linear_combination (det2 (V t k) (V t l)) * hXX
    rw [hid]
    have t1 : |X * (a * (d₀ n (τ k) (τ l) - det2 (V s (τ k)) (V s (τ l))))| ≤
        22 / β n * (6 * ρ) := by
      rw [abs_mul, hX1, one_mul, abs_mul]
      have := hdW (τ k) (τ l)
      rw [abs_sub_comm] at this
      exact mul_le_mul hab this (abs_nonneg _) (by positivity)
    have t2 : |X * (a * det2 (V s (τ k)) (V s (τ l)) - X * det2 (V t k) (V t l))| ≤ 10 * ε := by
      rw [abs_mul, hX1, one_mul]; exact hdet k l
    have t3 := hdV k l
    calc _ ≤ |X * (a * (d₀ n (τ k) (τ l) - det2 (V s (τ k)) (V s (τ l))))| +
          |X * (a * det2 (V s (τ k)) (V s (τ l)) - X * det2 (V t k) (V t l))| +
          |det2 (V t k) (V t l) - d₀ n k l| := abs_add_three _ _ _
      _ ≤ 22 / β n * (6 * ρ) + 10 * ε + 6 * ρ := by linarith
      _ ≤ e := by
        rw [he]
        have : 22 / β n * (6 * ρ) = 132 / β n * ρ := by ring
        nlinarith
  obtain ⟨hτid, hfc⟩ := rigid (d₀ n) τ hτ f hf a (γ := γ n) (e := e) (exists_three hn)
    (fun k l hkl => lt_of_lt_of_le hg.e_beta (β_le hkl))
    (fun k l p q hkl hpq hne => γ_le ⟨hkl, hpq, hne⟩) hg.e_gamma hrel
  refine ⟨f (k₀ n), hf _, fun k => ?_⟩
  have h := hclose k
  rwa [show τ k = k from congr_fun hτid k, hfc k (k₀ n)] at h

/-- **Separation for small distortion.** -/
theorem sep_small (hn : 1 ≤ n) {ρ : ℝ} (hg : Good n ρ) {s t : Fin (n * 2) → ℝ}
    (hs : ‖s‖ ≤ ρ) (ht : ‖t‖ ≤ ρ) (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) {μ : ℝ} (hμ : 0 < μ)
    (h₁ : ∀ x, gauge (convexHull ℝ (range (vert s))) x ≤
      gauge (convexHull ℝ (range (vert t))) (T x))
    (h₂ : ∀ x, gauge (convexHull ℝ (range (vert t))) (T x) ≤
      μ * gauge (convexHull ℝ (range (vert s))) x)
    (hμη : (μ - 1) * A n ≤ ρ) :
    dist s t ≤ (μ - 1) * A n * (1 + 8 / |D₀ n|) := by
  obtain ⟨φ, hφ, hT⟩ := rigid_step hn hg hs ht T hμ h₁ h₂ hμη
  set ε := (μ - 1) * A n with hε
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hT 0)
  have hD := abs_D₀_pos n
  have hD0 : D₀ n ≠ 0 := abs_pos.1 hD
  set a₀ := V₀ (n + 2) (k₀ n) with ha₀
  set b₀ := V₀ (n + 2) (k₁ n) with hb₀
  have ha : ‖T a₀ - φ • a₀‖ ≤ ε := by have := hT (k₀ n); rwa [V_k₀, V_k₀] at this
  have hb : ‖T b₀ - φ • b₀‖ ≤ ε := by have := hT (k₁ n); rwa [V_k₁, V_k₁] at this
  have hna : ‖a₀‖ ≤ 1 := norm_V₀_le _ _
  have hnb : ‖b₀‖ ≤ 1 := norm_V₀_le _ _
  have hρ4 := hg.lt_quarter
  refine dist_le_of_δ (by positivity) fun k => ?_
  have hx : ‖V s k‖ ≤ 2 := norm_V_le hρ4 hs k
  have hc : V s k = (det2 (V s k) b₀ / D₀ n) • a₀ + (det2 a₀ (V s k) / D₀ n) • b₀ :=
    cramer hD0 (V s k)
  have hα : |det2 (V s k) b₀ / D₀ n| ≤ 4 / |D₀ n| := by
    rw [abs_div]
    gcongr
    exact (abs_det2_le _ _).trans (by nlinarith [norm_nonneg (V s k), norm_nonneg b₀])
  have hβ : |det2 a₀ (V s k) / D₀ n| ≤ 4 / |D₀ n| := by
    rw [abs_div]
    gcongr
    exact (abs_det2_le _ _).trans (by nlinarith [norm_nonneg (V s k), norm_nonneg a₀])
  generalize det2 (V s k) b₀ / D₀ n = α at hc hα
  generalize det2 a₀ (V s k) / D₀ n = β' at hc hβ
  have hTx : T (V s k) - φ • V s k = α • (T a₀ - φ • a₀) + β' • (T b₀ - φ • b₀) := by
    rw [hc, map_add, map_smul, map_smul]
    module
  have hTx' : ‖T (V s k) - φ • V s k‖ ≤ 8 / |D₀ n| * ε := by
    rw [hTx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := mul_le_mul hα ha (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul hβ hb (norm_nonneg _) (by positivity)
    have : 8 / |D₀ n| * ε = 4 / |D₀ n| * ε + 4 / |D₀ n| * ε := by ring
    linarith
  have hk := hT k
  have e1 : δ s k - δ t k = V s k - V t k := (V_sub_V s t k).symm
  have e2 : ‖V s k - V t k‖ = ‖φ • (V s k - V t k)‖ := by
    rw [norm_smul, Real.norm_eq_abs, hφ, one_mul]
  have e3 : φ • (V s k - V t k) = -(T (V s k) - φ • V s k) + (T (V s k) - φ • V t k) := by
    rw [smul_sub]; abel
  rw [e1, e2, e3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have : ε * (1 + 8 / |D₀ n|) = 8 / |D₀ n| * ε + ε := by ring
  linarith

variable (n) in
/-- A good radius exists. -/
theorem exists_good : ∃ ρ, Good n ρ := by
  have key : ∀ c d : ℝ, 0 < d → ∀ᶠ ρ in nhdsWithin (0 : ℝ) (Ioi 0), c * ρ < d := by
    intro c d hd
    have h : Filter.Tendsto (fun ρ : ℝ => c * ρ) (nhds 0) (nhds 0) := by
      simpa using (continuous_const_mul c).tendsto (0 : ℝ)
    exact (h.eventually_lt_const hd).filter_mono nhdsWithin_le_nhds
  have hg := g₀_pos (n := n)
  have hβ := β_pos (n := n)
  have hγ := γ_pos (n := n)
  obtain ⟨ρ, h0, h1, h2, h3, h4, h5, h6⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and <|
    (key 1 (1 / 4) (by norm_num)).and <|
    (key (4 + g₀ n / 2) _ (by positivity : 0 < g₀ n ^ 2 / 4)).and <|
    (key 4 _ hg).and <| (key 12 _ hβ).and <| (key (16 + 132 / β n) _ hβ).and <|
    key (2 * (16 + 132 / β n)) _ hγ).exists
  exact ⟨ρ, h0, by linarith, h2, h3, h4, h5, by rw [← mul_assoc]; exact h6⟩

/-- **Separation of the family.** For `n ≥ 1` there are `ρ > 0` and `c > 0` such that every linear
`T` between the polygons with parameters `s, t` in the ball of radius `ρ` and
`gauge_s x ≤ gauge_t (T x) ≤ μ * gauge_s x` satisfies `c * dist s t ≤ μ - 1`. -/
theorem separated (hn : 1 ≤ n) : ∃ ρ > 0, ∃ c > 0, ∀ s t : Fin (n * 2) → ℝ, ‖s‖ ≤ ρ → ‖t‖ ≤ ρ →
    ∀ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (μ : ℝ), 0 < μ →
    (∀ x, gauge (convexHull ℝ (range (vert s))) x ≤
      gauge (convexHull ℝ (range (vert t))) (T x)) →
    (∀ x, gauge (convexHull ℝ (range (vert t))) (T x) ≤
      μ * gauge (convexHull ℝ (range (vert s))) x) →
    c * dist s t ≤ μ - 1 := by
  obtain ⟨ρ, hg⟩ := exists_good n
  have hA := A_pos (n := n)
  have hD := abs_D₀_pos n
  set K := A n * (3 + 8 / |D₀ n|) with hK
  have hKpos : 0 < K := by positivity
  refine ⟨ρ, hg.pos, K⁻¹, inv_pos.2 hKpos, fun s t hs ht T μ hμ h₁ h₂ => ?_⟩
  have hdist : dist s t ≤ (μ - 1) * K := by
    rcases le_or_gt ((μ - 1) * A n) ρ with hsmall | hbig
    · have h := sep_small hn hg hs ht T hμ h₁ h₂ hsmall
      have hd0 := dist_nonneg (x := s) (y := t)
      have hμ1 : 0 ≤ μ - 1 := by
        by_contra hneg
        have : (μ - 1) * A n * (1 + 8 / |D₀ n|) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hA) (by positivity)
        linarith
      refine h.trans ?_
      rw [hK]
      have : 0 ≤ (μ - 1) * A n := mul_nonneg hμ1 hA.le
      nlinarith
    · have h : dist s t ≤ 2 * ρ := by
        rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith)
      have hμ1 : 0 ≤ μ - 1 := by
        by_contra hneg
        have : (μ - 1) * A n < 0 := mul_neg_of_neg_of_pos (by linarith) hA
        linarith [hg.pos]
      refine h.trans ?_
      rw [hK]
      have : 0 ≤ (μ - 1) * A n * (8 / |D₀ n|) := by positivity
      nlinarith
  rw [inv_mul_le_iff₀ hKpos]
  linarith

end ScottishBook41.Fin
