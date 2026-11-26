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
import Funktor.Open.P56.GridSeq
import FormalConjecturesForMathlib.Algebra.Polynomial.CoeffBound

/-!
# Scottish Book Problem 56: the weak property for every degree

* `continuous_of_bounded_orders`: if the mixed differences at `0` of all orders `≥ 1` of a
  functional of degree `m` are bounded on small tuples, then the functional is continuous.
* `weak_all`: every discontinuous functional of degree `m` on a real normed space has the weak
  blow-up property; this is `scottish_book_56.variants.weak`.
-/

namespace Funktor.Open.P56

open ScottishBook56 Finset Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem AS_one (h : ℕ → E) (F : E → ℝ) (x : E) : mixedDiff 1 h F x = F (x + h 0) - F x := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, mixedDiff_succ, mixedDiff_zero, mixedDiff_zero]

theorem continuous_of_bounded_orders {F : E → ℝ} {m : ℕ} (hF : IsOfDegree F m) {ε M : ℝ}
    (hε : 0 < ε)
    (hbd : ∀ i, 0 < i → ∀ h : ℕ → E, (∀ t < i, ‖h t‖ < ε) → |mixedDiff i h F 0| ≤ M) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro y
  -- local boundedness at `y`
  obtain ⟨C, hC⟩ := transfer F 1 hε (fun i hi ↦ hbd i (by omega)) y
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = C + M := ⟨_, rfl⟩
  have hloc : ∀ h₀ : E, ‖h₀‖ < ε → |F (y + h₀) - F y| ≤ B := by
    intro h₀ hh₀
    have h1 := hC (fun _ ↦ h₀) (fun _ _ ↦ hh₀)
    have h2 := hbd 1 one_pos (fun _ ↦ h₀) (fun _ _ ↦ hh₀)
    rw [AS_one] at h1
    have h3 := abs_sub_abs_le_abs_sub (F (y + h₀) - F y) (mixedDiff 1 (fun _ ↦ h₀) F 0)
    rw [hBdef]
    linarith
  have hB0 : 0 ≤ B := by
    have := hloc 0 (by simpa using hε)
    simp only [add_zero, sub_self, abs_zero] at this
    exact this
  obtain ⟨K, hK0, hK⟩ := Real.exists_abs_coeff_le_of_abs_sum_le m
  rw [Metric.continuousAt_iff]
  intro η hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ) * (K * B) / η)
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  refine ⟨ε / N, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨h', hh'⟩ : ∃ h' : E, h' = (N : ℝ) • (x - y) := ⟨_, rfl⟩
  have hh'norm : ‖h'‖ < ε := by
    rw [hh', norm_smul, Real.norm_of_nonneg hNpos.le, ← dist_eq_norm]
    rw [lt_div_iff₀ hNpos] at hx
    linarith
  obtain ⟨c, hc⟩ := hF y h'
  have hc0 : c 0 = F y := by
    have := hc 0
    simp only [Rat.cast_zero, zero_smul, add_zero] at this
    rw [this, Fin.sum_univ_succ]
    simp
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ i (hi : i < m), a i = c ⟨i + 1, by omega⟩ :=
    ⟨fun i ↦ if hi : i < m then c ⟨i + 1, by omega⟩ else 0, fun i hi ↦ by simp [hi]⟩
  have hline : ∀ t : ℚ, F (y + (t : ℝ) • h') - F y = ∑ i ∈ range m, a i * (t : ℝ) ^ (i + 1) := by
    intro t
    rw [hc t, Fin.sum_univ_succ, hc0, ← Fin.sum_univ_eq_sum_range (fun i ↦ a i * (t : ℝ) ^ (i + 1))]
    simp only [Fin.val_zero, pow_zero, mul_one, add_sub_cancel_left, Fin.val_succ]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ha i i.2]; rfl
  have hcoef : ∀ i < m, |a i| ≤ K * B := by
    refine hK a B fun t ht0 ht1 ↦ ?_
    rw [← hline t]
    refine hloc _ ?_
    rw [norm_smul, Real.norm_eq_abs]
    have ht0' : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht0
    have ht1' : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
    rw [abs_of_nonneg ht0']
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht1') hh'norm
  -- evaluate at `t = 1 / N`
  have hx' : x = y + (((1 / N : ℚ)) : ℝ) • h' := by
    rw [hh', smul_smul]
    push_cast
    rw [one_div, inv_mul_cancel₀ hN0, one_smul]
    abel
  rw [Real.dist_eq, hx', hline]
  have hterm : ∀ i ∈ range m, |a i * (((1 / N : ℚ)) : ℝ) ^ (i + 1)| ≤ K * B / N := by
    intro i hi
    have h1 := hcoef i (mem_range.mp hi)
    have hN1 : (1 : ℝ) ≤ N := by
      have : 1 ≤ N := by
        rcases Nat.eq_zero_or_pos N with h0 | h0
        · rw [h0] at hNpos; simp at hNpos
        · exact h0
      exact_mod_cast this
    have h2 : (((1 / N : ℚ)) : ℝ) ^ (i + 1) ≤ 1 / N := by
      push_cast
      rw [pow_succ]
      have h3 : (1 / (N : ℝ)) ^ i ≤ 1 :=
        pow_le_one₀ (by positivity) (by rw [div_le_one hNpos]; exact hN1)
      exact mul_le_of_le_one_left (by positivity) h3
    have h4 : (0 : ℝ) ≤ (((1 / N : ℚ)) : ℝ) ^ (i + 1) := by push_cast; positivity
    rw [abs_mul, abs_of_nonneg h4]
    calc |a i| * (((1 / N : ℚ)) : ℝ) ^ (i + 1) ≤ (K * B) * (1 / N) :=
          mul_le_mul h1 h2 h4 (mul_nonneg hK0 hB0)
      _ = K * B / N := by ring
  have hsum : |∑ i ∈ range m, a i * (((1 / N : ℚ)) : ℝ) ^ (i + 1)| ≤ (m : ℝ) * (K * B / N) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have := sum_le_sum hterm
    rw [sum_const, card_range, nsmul_eq_mul] at this
    exact this
  have hlt : (m : ℝ) * (K * B / N) < η := by
    rw [div_lt_iff₀ hη] at hN
    rw [← mul_div_assoc, div_lt_iff₀ hNpos]
    linarith
  linarith

/-- Scottish Book Problem 56, the weak question, as stated in
`FormalConjectures/ScottishBook/56.lean`: every discontinuous functional of degree `m` has points
`xₙ → 0` with `limsup |F (xₙ + x)| = ∞` for all `x`. -/
theorem weak_all : type_of% scottish_book_56.variants.weak := by
  intro E _ _ _ m F hF hcont
  classical
  -- `P j`: all orders `> j` are bounded on small tuples
  let P : ℕ → Prop := fun j ↦ ∃ ε > 0, ∃ M : ℝ,
    ∀ i, j < i → ∀ h : ℕ → E, (∀ t < i, ‖h t‖ < ε) → |mixedDiff i h F 0| ≤ M
  have hPm : P m := ⟨1, one_pos, 0, fun i hi h _ ↦ by rw [AS_vanish hF i hi]; simp⟩
  have hP0 : ¬ P 0 := fun ⟨ε, hε, M, hbd⟩ ↦ hcont (continuous_of_bounded_orders hF hε hbd)
  have hex : ∃ j, P j := ⟨m, hPm⟩
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.find hex := ⟨_, rfl⟩
  have hPj : P j := hj ▸ Nat.find_spec hex
  have hj0 : j ≠ 0 := fun h0 ↦ hP0 (h0 ▸ hPj)
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hPj' : ¬ P j' := Nat.find_min hex (by rw [← hj]; exact Nat.lt_succ_self j')
  obtain ⟨ε₀, hε₀, M₀, hbd⟩ := hPj
  refine weak_of_order F (j' + 1) hε₀ hbd ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨ε, hε, M, hM⟩ := hcon
  apply hPj'
  refine ⟨min ε ε₀, lt_min hε hε₀, max M M₀, fun i hi h hh ↦ ?_⟩
  rcases Nat.lt_or_ge (j' + 1) i with hlt | hge
  · exact (hbd i hlt h fun t ht ↦ (hh t ht).trans_le (min_le_right _ _)).trans (le_max_right _ _)
  · have hi' : i = j' + 1 := by omega
    subst hi'
    exact (hM h fun t ht ↦ (hh t ht).trans_le (min_le_left _ _)).trans (le_max_left _ _)

end Funktor.Open.P56

#print axioms Funktor.Open.P56.weak_all
