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
import Funktor.Goose.Bounds
import Funktor.Goose.Realify

/-!
# Davie's data satisfy the obstruction hypotheses (step D9 of `Funktor/Goose/PLAN.md`)

Columns `P = Option Γ`: `none ↦ e⁰`, `some ⟨n, g⟩ ↦ (n+1)² Φⁿ_g`. Matrix `M γ p = vcol p γ`.
Weights: `W γ none = α⁰`-coefficient at `γ` (level `0` only),
`W γ (some δ) = [γ = δ] |G_δ|⁻¹ / (level δ + 1)²`.

* (Z): for every column `b`, `∑' W γ p · vcol p a · vcol b γ = (EE K (vcol b)) a = 0`
  (finite support, telescoping identity).
* (T): `∑' W γ p · vcol p γ = α⁰(e⁰) = 1` (the diagonal terms vanish by `phi_self`).
-/

namespace Funktor.Goose

open Finset ComplexConjugate Filter

noncomputable section

/-- Columns. -/
abbrev Pcol := Option Γ

/-- The column vectors. -/
def vcol : Pcol → Γ → ℂ
  | none => evec 0 default
  | some ⟨n, g⟩ => ((n + 1 : ℂ) ^ 2) • phi n g

/-- The weight of the `α⁰` functional at a row (supported on level `0`). -/
def w0 : Γ → ℂ
  | ⟨0, u⟩ => invG 0 * conj (sgn 0 default * sig 0 default u)
  | ⟨_ + 1, _⟩ => 0

/-- The weights. -/
def Wt (γ : Γ) : Pcol → ℂ
  | none => w0 γ
  | some δ => if γ = δ then invG δ.1 / ((δ.1 + 1 : ℂ) ^ 2) else 0

/-- Rows of the levels `< K`. -/
def rowsBelow (K : ℕ) : Finset Γ := (Finset.range K).sigma fun _ ↦ Finset.univ

lemma mem_rowsBelow {K : ℕ} {γ : Γ} : γ ∈ rowsBelow K ↔ γ.1 < K := by
  simp [rowsBelow]

lemma sum_rowsBelow {K : ℕ} (f : Γ → ℂ) :
    ∑ γ ∈ rowsBelow K, f γ = ∑ m ∈ Finset.range K, ∑ u : G m, f ⟨m, u⟩ := by
  rw [rowsBelow, Finset.sum_sigma]

lemma sum_w0 (K : ℕ) (hK : 1 ≤ K) (x : Γ → ℂ) :
    ∑ γ ∈ rowsBelow K, w0 γ * x γ = alp 0 default x := by
  rw [sum_rowsBelow, Finset.sum_eq_single 0]
  · simp [w0, alp, Finset.mul_sum, mul_assoc]
  · intro m _ hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simp [w0]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- The key finite-support computation. -/
lemma tsum_W_eq_EE (K : ℕ) (hK : 1 ≤ K) (x : Γ → ℂ) (hx : ∀ γ : Γ, K ≤ γ.1 → x γ = 0)
    (a : Γ) :
    ∑' q : Γ × Pcol, Wt q.1 q.2 * vcol q.2 a * x q.1 = EE K x a := by
  classical
  set S1 : Finset (Γ × Pcol) := (rowsBelow K).image fun γ ↦ (γ, none)
  set S2 : Finset (Γ × Pcol) := (rowsBelow K).image fun γ ↦ (γ, some γ)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [S1, S2, Finset.mem_image] at h1 h2
    obtain ⟨γ, -, rfl⟩ := h1
    obtain ⟨δ, -, h⟩ := h2
    simp at h
  rw [tsum_eq_sum (s := S1 ∪ S2)]
  · rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.1 h).1),
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.1 h).1), EE_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    congr 1
    · simp only [Wt, vcol]
      rw [← sum_w0 K hK x, Finset.sum_mul]
      exact Finset.sum_congr rfl fun γ _ ↦ by ring
    · rw [sum_rowsBelow]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Wt, if_true, vcol, LL, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have : ((m : ℂ) + 1) ^ 2 ≠ 0 := by
        have : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        exact pow_ne_zero 2 this
      field_simp
  · intro q hq
    obtain ⟨γ, p⟩ := q
    by_cases hγ : γ.1 < K
    · rcases p with _ | δ
      · exact absurd (Finset.mem_union_left _ (Finset.mem_image.2 ⟨γ, mem_rowsBelow.2 hγ, rfl⟩))
          hq
      · by_cases h : γ = δ
        · subst h
          exact absurd (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨γ, mem_rowsBelow.2 hγ, rfl⟩)) hq
        · simp [Wt, h]
    · rw [hx γ (by omega), mul_zero]

/-! ### Supports of the columns -/

lemma vcol_none_vanish (γ : Γ) (h : 1 ≤ γ.1) : vcol none γ = 0 := by
  obtain ⟨m, u⟩ := γ
  have hm : m ≠ 0 := by simp only at h; omega
  show evec 0 default ⟨m, u⟩ = 0
  exact evec_other (n := 0) default u hm (by omega)

lemma vcol_some_vanish (n : ℕ) (g : G n) (γ : Γ) (h : n + 2 ≤ γ.1) :
    vcol (some ⟨n, g⟩) γ = 0 := by
  obtain ⟨m, u⟩ := γ
  simp only at h
  simp [vcol, phi_other_level n m g u (by omega) (by omega) (by omega)]

/-! ### (Z) and (T) -/

/-- **(Z)** for Davie's data. -/
theorem hZ_davie (a : Γ) (b : Pcol) :
    ∑' q : Γ × Pcol, Wt q.1 q.2 * vcol q.2 a * vcol b q.1 = 0 := by
  rcases b with _ | ⟨n, g⟩
  · rw [tsum_W_eq_EE 2 (by norm_num) _ (fun γ h ↦ vcol_none_vanish γ (by omega))]
    simp [vcol, EE_evec_zero 2 le_rfl]
  · rw [tsum_W_eq_EE (n + 4) (by omega) _ (fun γ h ↦ vcol_some_vanish n g γ (by omega))]
    simp [vcol, map_smul, EE_phi (n + 4) n le_rfl]

/-- **(T)** for Davie's data. -/
theorem hT_davie : ∑' q : Γ × Pcol, Wt q.1 q.2 * vcol q.2 q.1 = 1 := by
  classical
  rw [tsum_eq_sum (s := (rowsBelow 1).image fun γ ↦ (γ, (none : Pcol)))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.1 h).1)]
    simp only [Wt, vcol]
    rw [sum_w0 1 le_rfl, alp_evec_self, if_pos rfl]
  · intro q hq
    obtain ⟨γ, p⟩ := q
    rcases p with _ | δ
    · have hγ : ¬ γ.1 < 1 := fun h ↦ hq (Finset.mem_image.2 ⟨γ, mem_rowsBelow.2 h, rfl⟩)
      simp only [Wt, vcol]
      rw [show evec 0 default γ = 0 from vcol_none_vanish γ (by omega), mul_zero]
    · simp only [Wt]
      split_ifs with h
      · subst h
        obtain ⟨n, g⟩ := γ
        simp [vcol, phi_self]
      · simp

/-! ### Size of the columns -/

/-- `cₙ = (n+1)² · 6 · 2⁻ⁿ · μₙ₊₁`, a bound for the column `(n+1)² Φⁿ_g`. -/
def cs (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 2 * (6 * ((2 : ℝ) ^ n)⁻¹ * mu (n + 1))

lemma cs_nonneg (n : ℕ) : 0 ≤ cs n := by
  have := mu_nonneg (n + 1)
  unfold cs; positivity

lemma norm_vcol_some_le (n : ℕ) (g : G n) (γ : Γ) : ‖vcol (some ⟨n, g⟩) γ‖ ≤ cs n := by
  simp only [vcol, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  have h1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [show ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    push_cast; ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left (norm_phi_le n g γ) (by positivity)

lemma norm_vcol_none_le (γ : Γ) : ‖vcol none γ‖ ≤ 1 := by
  obtain ⟨m, u⟩ := γ
  rcases m with _ | m
  · show ‖evec 0 default ⟨0, u⟩‖ ≤ 1
    rw [evec_self, norm_mul, norm_sgn, sig, norm_pair, one_mul]
  · rw [vcol_none_vanish ⟨m + 1, u⟩ (by simp), norm_zero]; exact zero_le_one

lemma cs_sq (n : ℕ) : cs n ^ 2 = 144 * (((n : ℝ) + 1) ^ 4 * (2 * n + 5)) / 2 ^ n := by
  unfold cs
  rw [mul_pow, mul_pow, mul_pow, mu_sq]
  push_cast
  field_simp
  ring

lemma eventually_cs_le {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ n ≥ N, cs n ≤ ε := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 5 (by norm_num : (1 : ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)
  have hev := ht.eventually (Iic_mem_nhds (show (0 : ℝ) < ε ^ 2 / 1440 by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  simp only [Function.comp_apply] at h1
  push_cast at h1
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h2 : cs n ^ 2 ≤ ε ^ 2 := by
    rw [cs_sq, div_le_iff₀ hp]
    have h1' : ((n : ℝ) + 1) ^ 5 ≤ ε ^ 2 / 1440 * (2 * 2 ^ n) := by
      rw [div_le_iff₀ (by positivity)] at h1
      rw [show (2 : ℝ) * 2 ^ n = 2 ^ (n + 1) by ring]
      exact h1
    have h3 : ((n : ℝ) + 1) ^ 4 * (2 * n + 5) ≤ 5 * ((n : ℝ) + 1) ^ 5 := by
      have : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := by positivity
      nlinarith
    have h4 : ε ^ 2 / 1440 * (2 * 2 ^ n) = ε ^ 2 * 2 ^ n / 720 := by ring
    rw [h4] at h1'
    linarith
  have := cs_nonneg n
  nlinarith

/-! ### Hypotheses of the complex obstruction lemma -/

lemma vcol_bounded : ∃ B, ∀ (γ : Γ) (p : Pcol), ‖vcol p γ‖ ≤ B := by
  obtain ⟨N, hN⟩ := eventually_cs_le (ε := 1) one_pos
  refine ⟨1 + ∑ n ∈ Finset.range N, cs n, fun γ p ↦ ?_⟩
  have hsum : 0 ≤ ∑ n ∈ Finset.range N, cs n := Finset.sum_nonneg fun n _ ↦ cs_nonneg n
  rcases p with _ | ⟨n, g⟩
  · linarith [norm_vcol_none_le γ]
  · refine (norm_vcol_some_le n g γ).trans ?_
    by_cases hn : n < N
    · have := Finset.single_le_sum (fun k _ ↦ cs_nonneg k) (Finset.mem_range.2 hn)
      linarith
    · linarith [hN n (by omega)]

lemma rows_decay (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ γ in cofinite, ∀ p : Pcol, ‖vcol p γ‖ ≤ ε := by
  obtain ⟨N, hN⟩ := eventually_cs_le hε
  rw [eventually_cofinite]
  refine (rowsBelow (N + 2)).finite_toSet.subset fun γ hγ ↦ ?_
  simp only [Set.mem_ofPred_eq, not_forall, not_le] at hγ
  obtain ⟨p, hp⟩ := hγ
  rw [Finset.mem_coe, mem_rowsBelow]
  by_contra hlt
  rcases p with _ | ⟨n, g⟩
  · rw [vcol_none_vanish γ (by omega), norm_zero] at hp; linarith
  · by_cases hn : n + 2 ≤ γ.1
    · rw [vcol_some_vanish n g γ hn, norm_zero] at hp; linarith
    · linarith [norm_vcol_some_le n g γ, hN n (by omega)]

lemma cols_decay (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in cofinite, ∀ γ : Γ, ‖vcol p γ‖ ≤ ε := by
  classical
  obtain ⟨N, hN⟩ := eventually_cs_le hε
  rw [eventually_cofinite]
  refine (insert none ((rowsBelow N).image some)).finite_toSet.subset fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq, not_forall, not_le] at hp
  obtain ⟨γ, hγ⟩ := hp
  rcases p with _ | δ
  · simp
  · rw [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image]
    right
    refine ⟨δ, mem_rowsBelow.2 ?_, rfl⟩
    by_contra hlt
    obtain ⟨n, g⟩ := δ
    linarith [norm_vcol_some_le n g γ, hN n (by simp at hlt; omega)]

lemma summable_W : Summable fun q : Γ × Pcol ↦ ‖Wt q.1 q.2‖ := by
  classical
  set f1 : Γ × Pcol → ℝ := fun q ↦ if q.2 = none then ‖w0 q.1‖ else 0
  set f2 : Γ × Pcol → ℝ := fun q ↦
    if q.2 = some q.1 then ‖invG q.1.1 / ((q.1.1 + 1 : ℂ) ^ 2)‖ else 0
  have hsplit : (fun q : Γ × Pcol ↦ ‖Wt q.1 q.2‖) = f1 + f2 := by
    funext q
    obtain ⟨γ, p⟩ := q
    rcases p with _ | δ
    · simp [f1, f2, Wt]
    · by_cases h : γ = δ
      · subst h; simp [f1, f2, Wt]
      · simp [f1, f2, Wt, h, Ne.symm h]
  rw [hsplit]
  refine Summable.add ?_ ?_
  · refine summable_of_ne_finset_zero (s := (rowsBelow 1).image fun γ ↦ (γ, (none : Pcol)))
      fun q hq ↦ ?_
    obtain ⟨γ, p⟩ := q
    simp only [f1]
    split_ifs with h
    · obtain rfl : p = none := h
      obtain ⟨m, u⟩ := γ
      rcases m with _ | m
      · exact absurd (Finset.mem_image.2 ⟨⟨0, u⟩, mem_rowsBelow.2 (by simp), rfl⟩) hq
      · simp [w0]
    · rfl
  · have hD : Function.Injective fun γ : Γ ↦ (γ, (some γ : Pcol)) :=
      fun _ _ h ↦ (Prod.ext_iff.1 h).1
    rw [← hD.summable_iff]
    · have hg : (f2 ∘ fun γ : Γ ↦ (γ, (some γ : Pcol))) =
          fun γ : Γ ↦ (((3 * 2 ^ γ.1 : ℕ) : ℝ))⁻¹ / ((γ.1 : ℝ) + 1) ^ 2 := by
        funext γ
        simp only [f2, Function.comp_apply, if_true, invG, norm_div, norm_inv, norm_pow]
        congr 1
        · simp
        · rw [show ((γ.1 : ℂ) + 1) = (((γ.1 + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          push_cast; ring
      rw [hg, summable_sigma_of_nonneg (fun γ ↦ by positivity)]
      refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
      have : (fun m : ℕ ↦ ∑' _u : G m, (((3 * 2 ^ m : ℕ) : ℝ))⁻¹ / ((m : ℝ) + 1) ^ 2) =
          fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        funext m
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, card_G, nsmul_eq_mul]
        push_cast
        field_simp
      rw [this]
      exact (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num))
    · intro q hq
      obtain ⟨γ, p⟩ := q
      simp only [f2]
      split_ifs with h
      · exact absurd ⟨γ, by simp [h]⟩ hq
      · rfl

/-- **D9 + G5 (core).** Davie's construction answers Mazur's question negatively. -/
theorem davie_not_mazur :
    ¬ ∀ f : unitInterval → unitInterval → ℝ, Continuous (Function.uncurry f) → ∀ ε > 0,
      ∃ (n : ℕ) (a b : Fin n → unitInterval) (c : Fin n → ℝ),
        ∀ x y, |f x y - ∑ k, c k * f (a k) y * f x (b k)| ≤ ε := by
  obtain ⟨B, hB⟩ := vcol_bounded
  refine not_mazur_of_complex_obstruction (ι := Γ) (κ := Pcol) (fun γ p ↦ vcol p γ) Wt
    ⟨B, fun γ p ↦ hB γ p⟩ rows_decay cols_decay summable_W (fun a b ↦ hZ_davie a b) ?_
  rw [hT_davie]; simp

end

end Funktor.Goose
