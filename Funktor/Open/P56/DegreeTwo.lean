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
import Funktor.Open.P56.Assembly

/-!
# Scottish Book Problem 56: the case `E = ℝ`, `m = 2`

A functional `F : ℝ → ℝ` of degree two (a quadratic polynomial on every rational line) has
vanishing third differences `Δ³ₕ F = 0`. By the Fréchet–Djoković identity the mixed third
differences vanish as well, which gives `F x = F 0 + A x + B x x` with `A` additive and `B`
symmetric biadditive. Together with `Funktor.Open.P56.quadratic` this proves
`scottish_book_56.variants.real_degree_two`.
-/

namespace Funktor.Open.P56

open ScottishBook56 Filter Topology

/-- Third differences of a functional of degree two vanish. -/
theorem third_difference {F : ℝ → ℝ} (hF : IsOfDegree F 2) (x h : ℝ) :
    F (x + 3 * h) - 3 * F (x + 2 * h) + 3 * F (x + h) - F x = 0 := by
  obtain ⟨a, ha⟩ := hF x h
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  simp [Fin.sum_univ_succ] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  ring

/-- The mixed third difference vanishes (Fréchet–Djoković identity for `n = 3`). -/
theorem mixed_third_difference {F : ℝ → ℝ}
    (T : ∀ x h : ℝ, F (x + 3 * h) - 3 * F (x + 2 * h) + 3 * F (x + h) - F x = 0)
    (x h₁ h₂ h₃ : ℝ) :
    F (x + h₁ + h₂ + h₃) - F (x + h₁ + h₂) - F (x + h₁ + h₃) - F (x + h₂ + h₃) +
      F (x + h₁) + F (x + h₂) + F (x + h₃) - F x = 0 := by
  have t100 : F (x - 2 * h₁) - 3 * F (x - h₁) + 3 * F x - F (x + h₁) = 0 := by
    have h := T (x + h₁) (-h₁)
    ring_nf at h ⊢
    linarith
  have t010 : F (x - h₂ / 2) - 3 * F x + 3 * F (x + h₂ / 2) - F (x + h₂) = 0 := by
    have h := T (x + h₂) (-(h₂ / 2))
    ring_nf at h ⊢
    linarith
  have t001 : F x - 3 * F (x + h₃ / 3) + 3 * F (x + 2 * h₃ / 3) - F (x + h₃) = 0 := by
    have h := T (x + h₃) (-(h₃ / 3))
    ring_nf at h ⊢
    linarith
  have t110 : F (x - 2 * h₁ - h₂ / 2) - 3 * F (x - h₁) + 3 * F (x + h₂ / 2) -
      F (x + h₁ + h₂) = 0 := by
    have h := T (x + h₁ + h₂) (-h₁ - h₂ / 2)
    ring_nf at h ⊢
    linarith
  have t101 : F (x - 2 * h₁) - 3 * F (x - h₁ + h₃ / 3) + 3 * F (x + 2 * h₃ / 3) -
      F (x + h₁ + h₃) = 0 := by
    have h := T (x + h₁ + h₃) (-h₁ - h₃ / 3)
    ring_nf at h ⊢
    linarith
  have t011 : F (x - h₂ / 2) - 3 * F (x + h₃ / 3) + 3 * F (x + h₂ / 2 + 2 * h₃ / 3) -
      F (x + h₂ + h₃) = 0 := by
    have h := T (x + h₂ + h₃) (-(h₂ / 2) - h₃ / 3)
    ring_nf at h ⊢
    linarith
  have t111 : F (x - 2 * h₁ - h₂ / 2) - 3 * F (x - h₁ + h₃ / 3) +
      3 * F (x + h₂ / 2 + 2 * h₃ / 3) - F (x + h₁ + h₂ + h₃) = 0 := by
    have h := T (x + h₁ + h₂ + h₃) (-h₁ - h₂ / 2 - h₃ / 3)
    ring_nf at h ⊢
    linarith
  linarith

/-- The representation `F x = F 0 + A x + B x x` of a functional of degree two on `ℝ`. -/
theorem exists_repr {F : ℝ → ℝ} (hF : IsOfDegree F 2) :
    ∃ (A : ℝ →+ ℝ) (B : ℝ →+ ℝ →+ ℝ), (∀ x y, B x y = B y x) ∧
      ∀ x, F x = F 0 + A x + B x x := by
  have M := mixed_third_difference (third_difference hF)
  -- `b u v = (F (u + v) - F u - F v + F 0) / 2`
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ → ℝ, ∀ u v, b u v = (F (u + v) - F u - F v + F 0) / 2 :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hsymm : ∀ u v, b u v = b v u := fun u v ↦ by rw [hb, hb, add_comm u v]; ring
  have hadd : ∀ u u' v, b (u + u') v = b u v + b u' v := by
    intro u u' v
    have h := M 0 u u' v
    simp only [zero_add] at h
    rw [hb, hb, hb]
    linarith
  have hadd' : ∀ u v v', b u (v + v') = b u v + b u v' := fun u v v' ↦ by
    rw [hsymm u (v + v'), hadd, hsymm v u, hsymm v' u]
  let B : ℝ →+ ℝ →+ ℝ := AddMonoidHom.mk' (fun u ↦ AddMonoidHom.mk' (b u) (hadd' u))
    fun u u' ↦ by
      ext v
      simp [hadd]
  have hB : ∀ u v, B u v = b u v := fun _ _ ↦ rfl
  have hGadd : ∀ x y, F (x + y) - b (x + y) (x + y) - F 0 =
      (F x - b x x - F 0) + (F y - b y y - F 0) := by
    intro x y
    have e : b (x + y) (x + y) = b x x + 2 * b x y + b y y := by
      rw [hadd, hadd', hadd', hsymm y x]
      ring
    rw [e, hb x y]
    ring
  refine ⟨AddMonoidHom.mk' (fun x ↦ F x - b x x - F 0) hGadd, B, fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [hB, hB, hsymm]
  · rw [hB]
    simp

/-- Scottish Book Problem 56 for `E = ℝ` and `m = 2`, as stated in
`FormalConjectures/ScottishBook/56.lean`. -/
theorem real_degree_two : type_of% scottish_book_56.variants.real_degree_two := by
  intro F hF hcont
  obtain ⟨A, B, hB, hrepr⟩ := exists_repr hF
  have e : F = fun x ↦ F 0 + A x + B x x := funext hrepr
  rw [e] at hcont ⊢
  exact quadratic A B hB (F 0) hcont

end Funktor.Open.P56

#print axioms Funktor.Open.P56.real_degree_two
