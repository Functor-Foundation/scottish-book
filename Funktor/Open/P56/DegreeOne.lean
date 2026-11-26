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
import FormalConjectures.ScottishBook.«56»

/-!
# Scottish Book Problem 56: the case of degree one

A functional of degree one satisfies `F (x + y) + F 0 = F x + F y`, so `F - F 0` is additive. If
it is discontinuous, it is unbounded on every ball around zero, which gives points `xₙ → 0` with
`|F xₙ - F 0| > n`; then `|F (xₙ + y)| → ∞` for every `y`.
-/

namespace Funktor.Open.P56

open ScottishBook56 Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem add_of_degree_one {F : E → ℝ} (hF : IsOfDegree F 1) (x y : E) :
    F (x + y) + F 0 = F x + F y := by
  obtain ⟨a, ha⟩ := hF x (y - x)
  obtain ⟨b, hb⟩ := hF 0 (x + y)
  have a0 := ha 0
  have a1 := ha 1
  have a2 := ha (1 / 2)
  have b0 := hb 0
  have b1 := hb 1
  have b2 := hb (1 / 2)
  simp [Fin.sum_univ_two] at a0 a1 b0 b1
  have e : x + ((1 / 2 : ℚ) : ℝ) • (y - x) = 0 + ((1 / 2 : ℚ) : ℝ) • (x + y) := by
    push_cast
    module
  rw [e, b2] at a2
  simp [Fin.sum_univ_succ] at a2
  linarith

/-- The additive part of a functional of degree one. -/
noncomputable def additivePart {F : E → ℝ} (hF : IsOfDegree F 1) : E →+ ℝ :=
  AddMonoidHom.mk' (fun x ↦ F x - F 0) fun x y ↦ by
    have := add_of_degree_one hF x y
    linarith

theorem main : type_of% scottish_book_56.variants.degree_one := by
  intro E _ _ F hF hcont
  set G := additivePart hF with hG
  have hGF : ∀ x, G x = F x - F 0 := fun x ↦ rfl
  have hGcont : ¬ Continuous G := by
    intro h
    apply hcont
    have : F = fun x ↦ G x + F 0 := by
      ext x
      rw [hGF]
      ring
    rw [this]
    exact h.add continuous_const
  have key : ∀ n : ℕ, ∃ x : E, ‖x‖ < 1 / ((n : ℝ) + 1) ∧ (n : ℝ) < |G x| := by
    intro n
    have hball : Metric.ball (0 : E) (1 / ((n : ℝ) + 1)) ∈ 𝓝 (0 : E) :=
      Metric.ball_mem_nhds 0 (by positivity)
    have hnb : ¬ Bornology.IsBounded (G '' Metric.ball (0 : E) (1 / ((n : ℝ) + 1))) :=
      fun hb ↦ hGcont (G.continuous_of_isBounded_nhds_zero hball hb)
    rw [isBounded_iff_forall_norm_le] at hnb
    push Not at hnb
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := hnb n
    exact ⟨x, by simpa using hx, by simpa using hlt⟩
  choose x hx hGx using key
  refine ⟨x, ?_, fun y ↦ ?_⟩
  · apply squeeze_zero_norm (fun n ↦ (hx n).le)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · have hbound : ∀ n : ℕ, (n : ℝ) - |G y + F 0| ≤ |F (x n + y)| := by
      intro n
      have e : F (x n + y) = G (x n) + (G y + F 0) := by
        rw [hGF, hGF]
        have := add_of_degree_one hF (x n) y
        linarith
      rw [e]
      have h1 := abs_sub_abs_le_abs_sub (G (x n)) (-(G y + F 0))
      rw [sub_neg_eq_add, abs_neg] at h1
      linarith [hGx n]
    exact tendsto_atTop_mono hbound
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

end Funktor.Open.P56

#print axioms Funktor.Open.P56.main
