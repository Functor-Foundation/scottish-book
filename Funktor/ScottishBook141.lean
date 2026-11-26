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
import FormalConjectures.ScottishBook.«141»
import FormalConjecturesForMathlib.Analysis.Fourier.AddCircleShift

/-!
# Scottish Book entry 141: the literal reading is false

Proof of `ScottishBook141.scottish_book_141`: for irrational `α`, the rotations by `α` and `-α`
are different (else `2α` would be an integer), and the reflection `x ↦ -x` conjugates one into the
other.

The intended statement `variants.not_neg` (`β ≠ ±α`) is proved below by a Fourier argument:
`x ↦ e(h x)` is an eigenfunction of the rotation by `α` with eigenvalue `e(β)`, a nonzero Fourier
coefficient (Parseval) gives `β = k α`, symmetrically `α = m β`, hence `m k = 1`. The first step
only uses measurability of `h` (`variants.semiconj`, any period); `variants.iff` is the complete
answer.
-/

open ScottishBook141

namespace Funktor.ScottishBook141

local notation "𝕋" => AddCircle (1 : ℝ)

/-- Scottish Book entry 141 (Ulam), literal reading: false. -/
theorem scottish_book_141 :
    ¬ ∀ α β : ℝ, Irrational α → Irrational β → (α : 𝕋) ≠ β → ¬ RotationsConjugate α β := by
  intro H
  have hα : Irrational (Real.sqrt 2) := irrational_sqrt_two
  refine H (Real.sqrt 2) (-Real.sqrt 2) hα hα.neg ?_ ⟨MeasurableEquiv.neg 𝕋, fun x ↦ ?_⟩
  · intro he
    have h2 : ((Real.sqrt 2 - -Real.sqrt 2 : ℝ) : 𝕋) = 0 := by
      rw [AddCircle.coe_sub, he, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
    apply hα
    refine ⟨(n : ℚ) / 2, ?_⟩
    push_cast
    have : (n : ℝ) = Real.sqrt 2 + Real.sqrt 2 := by simpa using hn
    linarith
  · simp only [MeasurableEquiv.neg_apply, AddCircle.coe_neg]
    abel

section NotNeg

open MeasureTheory AddCircle

section General

variable {T : ℝ} [Fact (0 < T)]

/-- A measurable map `g` of the circle, not necessarily bijective, with `g (x + a) = g x + b`
forces `b = k • a` for some integer `k`: `x ↦ e(g x)` is an eigenfunction of the rotation by `a`
with eigenvalue `e(b)`, and one of its Fourier coefficients is nonzero (Parseval). -/
theorem exists_zsmul_eq_of_measurable {a b : AddCircle T} {g : AddCircle T → AddCircle T}
    (hgm : Measurable g) (hg : ∀ x, g (x + a) = g x + b) : ∃ k : ℤ, k • a = b := by
  set f : AddCircle T → ℂ := fun x ↦ fourier 1 (g x)
  have hfm : Measurable f := (fourier 1).continuous.measurable.comp hgm
  have hf1 : ∀ x, ‖f x‖ = 1 := fun x ↦ by simp [f, fourier_apply, Circle.norm_coe]
  have hcoef : ∀ k, fourier k a * fourierCoeff f k = fourier 1 b * fourierCoeff f k := by
    intro k
    rw [← fourierCoeff_comp_add_right, ← fourierCoeff.const_mul]
    congr 1
    funext x
    simp only [f, hg, fourier_add_apply]
    ring
  have hmem : MemLp f 2 haarAddCircle :=
    MemLp.of_bound hfm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ (hf1 x).le)
  obtain ⟨k, hk⟩ : ∃ k, fourierCoeff f k ≠ 0 := by
    by_contra! hall
    have hP := tsum_sq_fourierCoeff (hmem.toLp f)
    have hae : (fun t ↦ ‖(hmem.toLp f : AddCircle T → ℂ) t‖ ^ 2) =ᵐ[haarAddCircle]
        fun _ ↦ (1 : ℝ) := hmem.coeFn_toLp.mono fun x hx ↦ by simp only [hx, hf1, one_pow]
    rw [fourierCoeff_congr_ae hmem.coeFn_toLp, integral_congr_ae hae] at hP
    simp [hall] at hP
  have heq : fourier k a = fourier 1 b := mul_right_cancel₀ hk (hcoef k)
  rw [fourier_apply, fourier_apply, one_smul] at heq
  exact ⟨k, injective_toCircle (Fact.out : 0 < T).ne' (Circle.coe_inj.1 heq)⟩

end General

/-- Scottish Book entry 141, semiconjugacy by a measurable map. -/
theorem scottish_book_141.variants.semiconj (α β : ℝ) (h : 𝕋 → 𝕋) (hm : Measurable h)
    (hh : ∀ x : 𝕋, h (x + α) = h x + β) : ∃ k : ℤ, k • (α : 𝕋) = β :=
  exists_zsmul_eq_of_measurable hm hh

/-- A conjugacy by a measurable bijection gives `β = k α` and `α = m β` on the circle. -/
theorem exists_zsmul_eq_of_conj {α β : ℝ} (h : 𝕋 ≃ᵐ 𝕋) (hh : ∀ x : 𝕋, h (x + α) = h x + β) :
    (∃ k : ℤ, k • (α : 𝕋) = β) ∧ ∃ m : ℤ, m • (β : 𝕋) = α :=
  ⟨exists_zsmul_eq_of_measurable h.measurable hh,
    exists_zsmul_eq_of_measurable h.symm.measurable fun y ↦ by
      have := hh (h.symm y)
      rw [h.apply_symm_apply] at this
      rw [← this, h.symm_apply_apply]⟩

/-- Ulam's intended statement: rotations by irrational `α`, `β` with `β ≠ ±α` are not conjugate by
a measurable bijection. The function `e(h x)` is an eigenfunction of the rotation by `α` with
eigenvalue `e(β)`; a nonzero Fourier coefficient (Parseval) gives `β = k α`, and symmetrically
`α = m β`, so `m k = 1`. -/
theorem scottish_book_141.variants.not_neg (α β : ℝ) (hα : Irrational α)
    (h₁ : (α : 𝕋) ≠ β) (h₂ : (α : 𝕋) ≠ -β) : ¬ RotationsConjugate α β := by
  rintro ⟨h, hh⟩
  obtain ⟨⟨k, hk⟩, m, hm⟩ := exists_zsmul_eq_of_conj h hh
  have h0 : ((m * k - 1 : ℤ) • (α : 𝕋)) = 0 := by
    rw [sub_smul, mul_smul, hk, hm, one_smul, sub_self]
  rw [← AddCircle.coe_zsmul] at h0
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0
  by_cases hmk : m * k = 1
  · rcases Int.eq_one_or_neg_one_of_mul_eq_one (by rwa [mul_comm] at hmk) with rfl | rfl
    · exact h₁ (by simpa using hk)
    · exact h₂ (by rw [← hk]; simp)
  · apply hα
    have hne : ((m * k - 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hmk
    refine ⟨(z : ℚ) / ((m * k - 1 : ℤ) : ℚ), ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hz
    push_cast at hz hne ⊢
    rw [hz]
    field_simp

/-- Scottish Book entry 141, the complete answer: for irrational `α`, the rotations by `α` and `β`
are conjugate by a measurable bijection iff `β = ±α` on the circle. -/
theorem scottish_book_141.variants.iff (α β : ℝ) (hα : Irrational α) :
    RotationsConjugate α β ↔ (α : 𝕋) = β ∨ (α : 𝕋) = -β := by
  constructor
  · intro hc
    by_contra! hne
    exact scottish_book_141.variants.not_neg α β hα hne.1 hne.2 hc
  · rintro (h | h)
    · exact ⟨MeasurableEquiv.refl _, fun x ↦ by simp [h]⟩
    · refine ⟨MeasurableEquiv.neg 𝕋, fun x ↦ ?_⟩
      simp only [MeasurableEquiv.neg_apply, neg_add, h, neg_neg]

end NotNeg

end Funktor.ScottishBook141
