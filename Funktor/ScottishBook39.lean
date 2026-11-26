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
import FormalConjectures.ScottishBook.«39»
import FormalConjecturesForMathlib.FieldTheory.IsAlgClosed.PermTranscendenceBasis
import FormalConjecturesForMathlib.NumberTheory.Padics.Cardinality

/-!
# Scottish Book Problem 39: the literal reading and its variants

Proof of `ScottishBook39.scottish_book_39` with the trivial absolute value (`0` at `0`, `1`
elsewhere), which is discontinuous at `0`. The continuous absolute values are `|x| ^ α`
(`scottish_book_39.variants.continuous`: Ostrowski's theorem on `ℚ`, archimedean case, and
density). Mazur's nontrivial example (a discontinuous automorphism of `ℂ`) is
`scottish_book_39.variants.nontrivial`: an automorphism permuting three elements of a
transcendence basis of `ℂ` over `ℚ` cyclically, and the absolute value `x ↦ ‖σ x‖` on `ℝ`; the
addendum for every discontinuous ring endomorphism of `ℂ` is
`scottish_book_39.variants.of_ringHom`. A non-archimedean one,
`scottish_book_39.variants.nonarchimedean`, transports the norm of the algebraic closure of `ℚ_[2]`
along a field isomorphism with `ℂ`.
-/

open Cardinal Filter Topology ScottishBook39

namespace Funktor.ScottishBook39

/-- Scottish Book Problem 39 (Auerbach), literal reading: the trivial absolute value is
discontinuous, since `{x | φ x < 1} = {0}` is not open. -/
theorem scottish_book_39 : ∃ φ : AbsoluteValue ℝ ℝ, ¬ Continuous φ := by
  refine ⟨.trivial, fun h ↦ not_isOpen_singleton (0 : ℝ) ?_⟩
  convert isOpen_lt h (continuous_const (y := (1 : ℝ))) using 1
  ext x
  by_cases hx : x = 0 <;> simp [hx]

/-- `x ↦ ‖e x‖` for a ring homomorphism `e` from `ℂ` to a normed field, as an absolute value on
`ℝ`. -/
noncomputable def absOfRingHom {L : Type*} [NormedField L] (e : ℂ →+* L) : AbsoluteValue ℝ ℝ :=
  (NormedField.toAbsoluteValue L).comp (f := e.comp Complex.ofRealHom)
    (e.injective.comp Complex.ofReal_injective)

@[simp]
theorem absOfRingHom_apply {L : Type*} [NormedField L] (e : ℂ →+* L) (x : ℝ) :
    absOfRingHom e x = ‖e x‖ := rfl

section Continuous

/-- For continuous `φ`, `|x| < 1` forces `φ x < 1` (since `φ (x ^ n) → φ 0 = 0`). -/
theorem lt_one_of_abs_lt_one (φ : AbsoluteValue ℝ ℝ) (hφ : Continuous φ) {x : ℝ} (hx : |x| < 1) :
    φ x < 1 := by
  by_contra! h
  have h1 : Tendsto (fun n : ℕ ↦ φ (x ^ n)) atTop (𝓝 0) := by
    have := (hφ.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx)
    rwa [map_zero] at this
  have := ge_of_tendsto' h1 fun n ↦ by rw [map_pow]; exact one_le_pow₀ h
  linarith

/-- Scottish Book Problem 39, continuous case: a continuous absolute value on `ℝ` is `|x| ^ α` with
`0 < α ≤ 1` (Ostrowski's theorem on `ℚ`, archimedean case, and density). -/
theorem scottish_book_39.variants.continuous (φ : AbsoluteValue ℝ ℝ) (hφ : Continuous φ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ x, φ x = |x| ^ α := by
  let f : AbsoluteValue ℚ ℝ := φ.comp (Rat.castHom ℝ).injective
  have h2 : 1 < φ 2 := by
    have h := lt_one_of_abs_lt_one φ hφ (x := 2⁻¹) (by norm_num [abs_of_pos])
    rwa [map_inv₀, inv_lt_one₀ (φ.pos two_ne_zero)] at h
  have hunb : ¬ ∀ n : ℕ, f n ≤ 1 := fun h ↦ (h 2).not_gt <| by
    change 1 < φ ((2 : ℕ) : ℚ)
    simpa using h2
  obtain ⟨c, hc, hfc⟩ :=
    AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 (Rat.AbsoluteValue.equiv_real_of_unbounded hunb)
  have hq (q : ℚ) : φ q = |(q : ℝ)| ^ c⁻¹ := by
    have e := congrFun hfc q
    simp only [Rat.AbsoluteValue.real_eq_abs, Rat.cast_abs] at e
    rw [← e, ← Real.rpow_mul (f.nonneg q), mul_inv_cancel₀ hc.ne', Real.rpow_one]
    rfl
  have hall : ∀ x : ℝ, φ x = |x| ^ c⁻¹ := congrFun <|
    Continuous.ext_on (Rat.denseRange_cast (𝕜 := ℝ)) hφ
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity)) (by rintro _ ⟨q, rfl⟩; exact hq q)
  refine ⟨c⁻¹, by positivity, ?_, hall⟩
  have h2' : φ 2 ≤ 2 := by simpa [one_add_one_eq_two] using φ.add_le 1 1
  rw [hall, abs_two] at h2'
  exact (Real.rpow_le_rpow_left_iff one_lt_two).1 (by simpa using h2')

end Continuous

section Nontrivial

/-- If `‖σ x‖ = |x|` on `ℝ` for a ring endomorphism `σ` of `ℂ`, then `σ` is the identity or the
conjugation. -/
theorem eq_id_or_conj_of_norm (σ : ℂ →+* ℂ) (h : ∀ x : ℝ, ‖σ x‖ = |x|) :
    (∀ z, σ z = z) ∨ (∀ z, σ z = (starRingEnd ℂ) z) := by
  have hfix (x : ℝ) : σ x = x := by
    have h1 := h x
    have h2 := h (x + 1)
    rw [Complex.ofReal_add, map_add, Complex.ofReal_one, map_one] at h2
    set w := σ x
    have e1 : w.re ^ 2 + w.im ^ 2 = x ^ 2 := by
      rw [← sq_abs x, ← h1, Complex.sq_norm, Complex.normSq_apply]; ring
    have e2 : (w.re + 1) ^ 2 + w.im ^ 2 = (x + 1) ^ 2 := by
      rw [← sq_abs (x + 1), ← h2, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
      ring
    have hre : w.re = x := by nlinarith
    have him : w.im = 0 := by nlinarith
    exact Complex.ext (by simp [hre]) (by simp [him])
  let f : ℂ →ₐ[ℝ] ℂ := { σ with commutes' := hfix }
  refine (Complex.real_algHom_eq_id_or_conj f).imp (fun hf z ↦ ?_) (fun hf z ↦ ?_)
  · exact DFunLike.congr_fun hf z
  · exact DFunLike.congr_fun hf z

/-- If `x ↦ ‖f x‖` is continuous on `ℝ` for a ring endomorphism `f` of `ℂ`, then `f` is the identity
or the conjugation: the absolute value is `|x| ^ α`, and `α = 1` since it is `2` at `2`. -/
theorem eq_id_or_conj_of_continuous (f : ℂ →+* ℂ) (hcont : Continuous (absOfRingHom f)) :
    (∀ z, f z = z) ∨ (∀ z, f z = (starRingEnd ℂ) z) := by
  have h2 : absOfRingHom f 2 = 2 := by simp [map_ofNat]
  obtain ⟨α, -, -, hα⟩ := scottish_book_39.variants.continuous _ hcont
  have hα1 : α = 1 := by
    have := hα 2
    rw [h2, abs_two] at this
    exact ((Real.rpow_right_inj two_pos (by norm_num)).1 (by rw [Real.rpow_one]; exact this)).symm
  exact eq_id_or_conj_of_norm f fun x ↦ by simpa [hα1] using hα x

/-- Mazur's example: `x ↦ ‖σ x‖` for an automorphism `σ` of `ℂ` that permutes three elements of a
transcendence basis cyclically; it is discontinuous, since a continuous absolute value is
`|x| ^ α`. -/
theorem scottish_book_39.variants.nontrivial :
    ∃ φ : AbsoluteValue ℝ ℝ, ¬ Continuous φ ∧ ∃ x, φ x ≠ 0 ∧ φ x ≠ 1 := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hcard : #ℂ = #s :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs mk_le_aleph0
      (by rw [mk_complex]; exact aleph0_lt_continuum)
  have : Infinite s := by
    rw [infinite_iff, ← hcard, mk_complex]; exact aleph0_lt_continuum.le
  let g := Infinite.natEmbedding s
  have hab : g 0 ≠ g 1 := g.injective.ne (by decide)
  have hac : g 0 ≠ g 2 := g.injective.ne (by decide)
  have hbc : g 1 ≠ g 2 := g.injective.ne (by decide)
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_ringEquiv_apply_eq_of_isTranscendenceBasis hs
    ((Equiv.swap (g 0) (g 1)).trans (Equiv.swap (g 1) (g 2)))
  have hσa : σ (g 0) = g 2 := by rw [hσ]; simp
  have hσc : σ (g 2) = g 1 := by
    rw [hσ]; simp [Equiv.swap_apply_of_ne_of_ne, hac.symm, hbc.symm]
  have h2 : absOfRingHom σ.toRingHom 2 = 2 := by
    rw [absOfRingHom_apply, Complex.ofReal_ofNat, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      map_ofNat]
    simp
  refine ⟨absOfRingHom σ.toRingHom, fun hcont ↦ ?_, 2, by rw [h2]; norm_num,
    by rw [h2]; norm_num⟩
  rcases eq_id_or_conj_of_continuous σ.toRingHom hcont with h | h <;> change ∀ z, σ z = _ at h
  · exact hac (Subtype.ext (by rw [← hσa, h]))
  · refine hab (Subtype.ext ?_)
    rw [← hσc, h, ← hσa, h, Complex.conj_conj]

/-- Mazur's addendum (p. 113) for every discontinuous ring endomorphism `f` of `ℂ`, by the argument
the commentary of Beyer and Mauldin gives for automorphisms: if `x ↦ ‖f x‖` were continuous on
`ℝ`, then `f` would be the identity or the conjugation, both continuous. -/
theorem scottish_book_39.variants.of_ringHom (f : ℂ →+* ℂ) (hf : ¬ Continuous f) :
    ∃ φ : AbsoluteValue ℝ ℝ, (∀ x : ℝ, φ x = ‖f x‖) ∧ ¬ Continuous φ := by
  refine ⟨absOfRingHom f, absOfRingHom_apply f, fun hcont ↦ hf ?_⟩
  rcases eq_id_or_conj_of_continuous f hcont with h | h
  · rw [show ⇑f = id from funext h]; exact continuous_id
  · rw [show ⇑f = starRingEnd ℂ from funext h]; exact Complex.continuous_conj

end Nontrivial

section Nonarchimedean

/-- A discontinuous non-archimedean absolute value on `ℝ`: `x ↦ ‖e x‖` for a field isomorphism
`e` of `ℂ` onto the algebraic closure of `ℚ_[2]`; its value at `2` is `1 / 2`. -/
theorem scottish_book_39.variants.nonarchimedean :
    ∃ φ : AbsoluteValue ℝ ℝ, ¬ Continuous φ ∧ IsNonarchimedean φ ∧ φ 2 < 1 := by
  obtain ⟨e⟩ := Complex.nonempty_ringEquiv_padicAlgCl 2
  have h2 : absOfRingHom e.toRingHom 2 < 1 := by
    rw [absOfRingHom_apply, show ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_natCast,
      ← map_natCast (algebraMap ℚ_[2] (PadicAlgCl 2)),
      PadicAlgCl.norm_extends, Padic.norm_p]
    norm_num
  refine ⟨absOfRingHom e.toRingHom, fun hcont ↦ ?_, fun x y ↦ ?_, h2⟩
  · obtain ⟨α, hα0, -, hα⟩ := scottish_book_39.variants.continuous _ hcont
    rw [hα, abs_two] at h2
    exact (Real.one_lt_rpow one_lt_two hα0).not_gt h2
  · simpa using PadicAlgCl.isNonarchimedean 2 (e x) (e y)

/-- `variants.nontrivial` also follows from `variants.nonarchimedean`; the proof above keeps
Mazur's construction. -/
example : ∃ φ : AbsoluteValue ℝ ℝ, ¬ Continuous φ ∧ ∃ x, φ x ≠ 0 ∧ φ x ≠ 1 := by
  obtain ⟨φ, hφ, -, h2⟩ := scottish_book_39.variants.nonarchimedean
  exact ⟨φ, hφ, 2, φ.ne_zero two_ne_zero, h2.ne⟩

end Nonarchimedean

example : type_of% scottish_book_39 = type_of% _root_.ScottishBook39.scottish_book_39 := rfl

example : type_of% scottish_book_39.variants.continuous =
    type_of% _root_.ScottishBook39.scottish_book_39.variants.continuous := rfl

example : type_of% scottish_book_39.variants.nontrivial =
    type_of% _root_.ScottishBook39.scottish_book_39.variants.nontrivial := rfl

example : type_of% scottish_book_39.variants.of_ringHom =
    type_of% _root_.ScottishBook39.scottish_book_39.variants.of_ringHom := rfl

example : type_of% scottish_book_39.variants.nonarchimedean =
    type_of% _root_.ScottishBook39.scottish_book_39.variants.nonarchimedean := rfl

end Funktor.ScottishBook39
