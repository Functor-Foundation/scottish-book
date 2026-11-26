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
import FormalConjectures.ScottishBook.«44»

/-!
# Scottish Book Problem 44: a surface with two lines through every point

Proof of `ScottishBook44.scottish_book_44` and of `variants.exactly_two` (an addendum dated
July 30, 1935 reports that Banach solved the problem without continuity, with the remark that two
lines on the surface either meet or project to parallel lines; his proof is not recorded, the
argument below is our own). Write `g (x, y) = f x y`. A line in the graph is not vertical, so it
lies over a line of the plane along which `g` is affine; two different lines of the graph through a
point lie over non-parallel lines (`H2_of_lines`).

* `eq_zero_of_triangle`: if `g` has two non-parallel affine lines through every point and vanishes
  on the three lines `v = 0`, `u = 0`, `u + v = 1`, then `g = 0`. An affine line through `Q` meets
  two of the three lines in different points, unless it passes through a vertex parallel to the
  opposite side; both lines through `Q` can fail only at the three points completing the triangle
  to parallelograms, and those lie on affine lines with infinitely many other zeros.
* `normal_form`: if the two axes are affine lines through the origin, either an affine line through
  some `(s, 0)` meets the second axis away from the origin (a triangle: `g` is affine, by an affine
  change of variables to the standard triangle), or the same happens with the axes exchanged, or
  through every point `(s, 0)` the line parallel to the second axis is affine, and through every
  point `(0, t)` the line parallel to the first axis is affine, and then
  `g (u, v) = α + β u + γ v + c u v`.
* `scottish_book_44`: in the coordinates of two affine lines through the origin, `f` is
  `α + β u + γ v + c u v`; for `c = 0` a plane, otherwise a hyperbolic paraboloid (the
  discriminant of the quadratic part is `c² / D² > 0`).
* `variants.exactly_two`: a plane has infinitely many lines through each point.
* `variants.exactly_two_iff`, the converse (classical, not asked in the book): the quadratic part
  of a hyperbolic paraboloid is a product `(α x + β y) (γ x + δ y)` of two independent linear
  forms (`exists_prod_of_isHyperbolicParaboloid`); a line of the graph through a point has
  horizontal direction killing one of the forms (compare the coefficients of `t²` and `t`), so
  the lines through a point are exactly the two with horizontal directions `(β, -α)` and `(δ, -γ)`
  (`encard_linesThrough_prod`).
-/

namespace Funktor.ScottishBook44

/-- `g` is affine along the line `P + ℝ d`. -/
def AffOn (g : ℝ × ℝ → ℝ) (P d : ℝ × ℝ) : Prop := ∃ k : ℝ, ∀ τ : ℝ, g (P + τ • d) = g P + τ * k

/-- The determinant of two plane vectors. -/
def det (d e : ℝ × ℝ) : ℝ := d.1 * e.2 - d.2 * e.1

/-- Two non-parallel lines along which `g` is affine pass through every point. -/
def H2 (g : ℝ × ℝ → ℝ) : Prop := ∀ P, ∃ d e, det d e ≠ 0 ∧ AffOn g P d ∧ AffOn g P e

lemma ne_zero_of_det_left {d e : ℝ × ℝ} (h : det d e ≠ 0) : d ≠ 0 := by
  rintro rfl; simp [det] at h

lemma ne_zero_of_det_right {d e : ℝ × ℝ} (h : det d e ≠ 0) : e ≠ 0 := by
  rintro rfl; simp [det] at h

lemma solve2 {x k a b : ℝ} (hab : a ≠ b) (h1 : x + a * k = 0) (h2 : x + b * k = 0) : x = 0 := by
  have : (a - b) * k = 0 := by linarith
  have hk : k = 0 := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hab)
  rw [hk] at h1; linarith

/-- Subtracting an affine function keeps the hypothesis. -/
lemma H2.sub_affine {g : ℝ × ℝ → ℝ} (hg : H2 g) (a b c : ℝ) :
    H2 fun p ↦ g p - (a * p.1 + b * p.2 + c) := by
  intro P
  obtain ⟨d, e, hde, ⟨k, hk⟩, ⟨l, hl⟩⟩ := hg P
  refine ⟨d, e, hde, ⟨k - (a * d.1 + b * d.2), fun τ ↦ ?_⟩, ⟨l - (a * e.1 + b * e.2), fun τ ↦ ?_⟩⟩
  · simp only [hk, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · simp only [hl, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- An invertible affine change of variables keeps the hypothesis. -/
lemma H2.comp {g : ℝ × ℝ → ℝ} (hg : H2 g) (A e e' : ℝ × ℝ) (hD : det e e' ≠ 0) :
    H2 fun p ↦ g (A + p.1 • e + p.2 • e') := by
  intro P
  obtain ⟨D, hD0, hDdef⟩ : ∃ D : ℝ, D ≠ 0 ∧ e.1 * e'.2 - e.2 * e'.1 = D := ⟨_, hD, rfl⟩
  obtain ⟨d, d', hdd, ⟨k, hk⟩, ⟨l, hl⟩⟩ := hg (A + P.1 • e + P.2 • e')
  let inv : ℝ × ℝ → ℝ × ℝ := fun d ↦ ((d.1 * e'.2 - d.2 * e'.1) * D⁻¹,
    (e.1 * d.2 - e.2 * d.1) * D⁻¹)
  have c1 : ∀ d : ℝ × ℝ, (inv d).1 * e.1 + (inv d).2 * e'.1 = d.1 := fun d ↦ by
    calc (inv d).1 * e.1 + (inv d).2 * e'.1
        = (d.1 * (e.1 * e'.2 - e.2 * e'.1)) * D⁻¹ := by simp only [inv]; ring
      _ = d.1 := by rw [hDdef, mul_assoc, mul_inv_cancel₀ hD0, mul_one]
  have c2 : ∀ d : ℝ × ℝ, (inv d).1 * e.2 + (inv d).2 * e'.2 = d.2 := fun d ↦ by
    calc (inv d).1 * e.2 + (inv d).2 * e'.2
        = (d.2 * (e.1 * e'.2 - e.2 * e'.1)) * D⁻¹ := by simp only [inv]; ring
      _ = d.2 := by rw [hDdef, mul_assoc, mul_inv_cancel₀ hD0, mul_one]
  have key : ∀ (d : ℝ × ℝ) (τ : ℝ), A + (P + τ • inv d).1 • e + (P + τ • inv d).2 • e' =
      (A + P.1 • e + P.2 • e') + τ • d := by
    intro d τ
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination τ * c1 d
    · linear_combination τ * c2 d
  refine ⟨inv d, inv d', ?_, ⟨k, fun τ ↦ ?_⟩, ⟨l, fun τ ↦ ?_⟩⟩
  · have : det (inv d) (inv d') = det d d' * D⁻¹ := by
      calc det (inv d) (inv d') = det d d' * (e.1 * e'.2 - e.2 * e'.1) * (D⁻¹ * D⁻¹) := by
            simp only [inv, det]; ring
        _ = det d d' * D⁻¹ := by rw [hDdef]; field_simp
    rw [this]
    exact mul_ne_zero hdd (inv_ne_zero hD0)
  · simp only
    rw [key, hk]
  · simp only
    rw [key, hl]

section Triangle

variable {g : ℝ × ℝ → ℝ} (hA : ∀ u, g (u, 0) = 0) (hB : ∀ v, g (0, v) = 0)
  (hC : ∀ u v, u + v = 1 → g (u, v) = 0)
include hA hB hC

/-- A line along which `g` is affine gives `g Q = 0`, unless it passes through a vertex of the
standard triangle parallel to the opposite side. -/
lemma line_zero {Q d : ℝ × ℝ} (hd : d ≠ 0) (h : AffOn g Q d) :
    g Q = 0 ∨ (d.1 + d.2 = 0 ∧ Q.1 + Q.2 = 0) ∨ (d.1 = 0 ∧ Q.1 = 1) ∨ (d.2 = 0 ∧ Q.2 = 1) := by
  obtain ⟨k, hk⟩ := h
  have z0 : d.2 ≠ 0 → g Q + (-Q.2 / d.2) * k = 0 := fun h2 ↦ by
    rw [← hk]
    convert hA (Q.1 + (-Q.2 / d.2) * d.1) using 2
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp; ring
  have z1 : d.1 ≠ 0 → g Q + (-Q.1 / d.1) * k = 0 := fun h1 ↦ by
    rw [← hk]
    convert hB (Q.2 + (-Q.1 / d.1) * d.2) using 2
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp; ring
  have z2 : d.1 + d.2 ≠ 0 → g Q + ((1 - Q.1 - Q.2) / (d.1 + d.2)) * k = 0 := fun h3 ↦ by
    rw [← hk]
    refine hC _ _ ?_
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp; ring
  have hd' : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra hc; push Not at hc; exact hd (Prod.ext hc.1 hc.2)
  by_cases e1 : d.1 = 0
  · have e2 : d.2 ≠ 0 := hd'.resolve_left (not_not.2 e1)
    have e3 : d.1 + d.2 ≠ 0 := by rw [e1, zero_add]; exact e2
    by_cases hq : Q.1 = 1
    · exact Or.inr (Or.inr (Or.inl ⟨e1, hq⟩))
    · left
      refine solve2 ?_ (z0 e2) (z2 e3)
      rw [e1, zero_add]
      intro hc
      field_simp at hc
      exact hq (by linarith)
  by_cases e2 : d.2 = 0
  · have e3 : d.1 + d.2 ≠ 0 := by rw [e2, add_zero]; exact e1
    by_cases hq : Q.2 = 1
    · exact Or.inr (Or.inr (Or.inr ⟨e2, hq⟩))
    · left
      refine solve2 ?_ (z1 e1) (z2 e3)
      rw [e2, add_zero]
      intro hc
      field_simp at hc
      exact hq (by linarith)
  by_cases hab : -Q.2 / d.2 = -Q.1 / d.1
  · have hcross : Q.2 * d.1 = Q.1 * d.2 := by
      field_simp at hab; linarith
    by_cases e3 : d.1 + d.2 = 0
    · right; left
      refine ⟨e3, ?_⟩
      have : (Q.1 + Q.2) * d.1 = 0 := by
        have : d.2 = -d.1 := by linarith
        rw [this] at hcross; linarith
      exact (mul_eq_zero.1 this).resolve_right e1
    · left
      refine solve2 ?_ (z0 e2) (z2 e3)
      intro hc
      field_simp at hc
      apply e2
      linarith
  · exact Or.inl (solve2 hab (z0 e2) (z1 e1))

/-- The completions of the standard triangle to parallelograms. -/
def Exc (Q : ℝ × ℝ) : Prop := Q = (1, -1) ∨ Q = (-1, 1) ∨ Q = (1, 1)

lemma zero_of_not_exc (hH : H2 g) {Q : ℝ × ℝ} (hQ : ¬ Exc Q) : g Q = 0 := by
  obtain ⟨d, e, hde, hd, he⟩ := hH Q
  rcases line_zero hA hB hC (ne_zero_of_det_left hde) hd with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases line_zero hA hB hC (ne_zero_of_det_right hde) he with
      h' | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  all_goals first
    | assumption
    | exact absurd (show det d e = 0 by unfold det; linear_combination d.1 * h1' - e.1 * h1) hde
    | exact absurd (show det d e = 0 by unfold det; linear_combination e.2 * h1 - d.2 * h1') hde
    | (exfalso; apply hQ; unfold Exc; simp only [Prod.ext_iff]
       first
       | (left; constructor <;> linarith)
       | (right; left; constructor <;> linarith)
       | (right; right; constructor <;> linarith))

/-- **The standard triangle**: if `g` has two non-parallel affine lines through every point and
vanishes on the lines `v = 0`, `u = 0` and `u + v = 1`, it vanishes everywhere. -/
lemma eq_zero_of_triangle (hH : H2 g) (Q : ℝ × ℝ) : g Q = 0 := by
  by_cases hQ : Exc Q
  · obtain ⟨d, e, hde, ⟨k, hk⟩, -⟩ := hH Q
    have hd := ne_zero_of_det_left hde
    have hE : {P : ℝ × ℝ | Exc P}.Finite := by
      refine (Set.toFinite ({(1, -1), (-1, 1), (1, 1)} : Set (ℝ × ℝ))).subset fun P hP ↦ ?_
      simpa [Exc] using hP
    have hinj : Function.Injective fun τ : ℝ ↦ Q + τ • d :=
      (add_right_injective Q).comp (smul_left_injective ℝ hd)
    have hfin : {τ : ℝ | Exc (Q + τ • d)}.Finite := hE.preimage hinj.injOn
    obtain ⟨τ1, hτ1⟩ := (hfin.union (Set.finite_singleton 0)).infinite_compl.nonempty
    obtain ⟨τ2, hτ2⟩ :=
      ((hfin.union (Set.finite_singleton 0)).union
        (Set.finite_singleton τ1)).infinite_compl.nonempty
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      not_or] at hτ1 hτ2
    have z1 : g Q + τ1 * k = 0 := by rw [← hk]; exact zero_of_not_exc hA hB hC hH hτ1.1
    have z2 : g Q + τ2 * k = 0 := by rw [← hk]; exact zero_of_not_exc hA hB hC hH hτ2.1.1
    exact solve2 (Ne.symm hτ2.2) z1 z2
  · exact zero_of_not_exc hA hB hC hH hQ

end Triangle

lemma AffOn.smul {g : ℝ × ℝ → ℝ} {P d : ℝ × ℝ} (h : AffOn g P d) (c : ℝ) : AffOn g P (c • d) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨c * k, fun τ ↦ by rw [smul_smul, hk]; ring⟩

/-- Two zeros on an affine line make it vanish. -/
lemma AffOn.eq_zero {g : ℝ × ℝ → ℝ} {P d : ℝ × ℝ} (h : AffOn g P d) {τ₁ τ₂ : ℝ} (hne : τ₁ ≠ τ₂)
    (h₁ : g (P + τ₁ • d) = 0) (h₂ : g (P + τ₂ • d) = 0) (τ : ℝ) : g (P + τ • d) = 0 := by
  obtain ⟨k, hk⟩ := h
  rw [hk] at h₁ h₂ ⊢
  have hk0 : k = 0 := by
    have : (τ₁ - τ₂) * k = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  rw [hk0] at h₁ ⊢
  linarith

/-- Through every point there is an affine line with direction `(σ, 1)` for some `σ`. -/
lemma exists_dir_one {g : ℝ × ℝ → ℝ} (hH : H2 g) (P : ℝ × ℝ) : ∃ σ, AffOn g P (σ, 1) := by
  obtain ⟨d, e, hde, hd, he⟩ := hH P
  by_cases h2 : d.2 = 0
  · have he2 : e.2 ≠ 0 := by
      intro he2; apply hde; unfold det; rw [h2, he2]; ring
    refine ⟨e.1 / e.2, ?_⟩
    have : ((e.1 / e.2, 1) : ℝ × ℝ) = e.2⁻¹ • e := by
      ext
      · simp [div_eq_inv_mul]
      · simp [he2]
    rw [this]
    exact he.smul _
  · refine ⟨d.1 / d.2, ?_⟩
    have : ((d.1 / d.2, 1) : ℝ × ℝ) = d.2⁻¹ • d := by
      ext
      · simp [div_eq_inv_mul]
      · simp [h2]
    rw [this]
    exact hd.smul _

/-- **Triangle case**: an affine line through `(s, 0)` meeting the second axis away from the
origin makes `g` affine. -/
lemma affine_of_triangle {g : ℝ × ℝ → ℝ} (hH : H2 g) (h1 : AffOn g 0 (1, 0)) (h2 : AffOn g 0 (0, 1))
    {s σ : ℝ} (hs : s ≠ 0) (hσ : σ ≠ 0) (h3 : AffOn g (s, 0) (σ, 1)) :
    ∃ α β γ : ℝ, ∀ u v, g (u, v) = α + β * u + γ * v := by
  set w := -s / σ with hw
  have hw0 : w ≠ 0 := div_ne_zero (neg_ne_zero.2 hs) hσ
  set β := (g (s, 0) - g 0) / s
  set γ := (g (0, w) - g 0) / w
  set h : ℝ × ℝ → ℝ := fun p ↦ g p - (β * p.1 + γ * p.2 + g 0) with hh
  have hH' : H2 h := hH.sub_affine β γ (g 0)
  have aff : ∀ {P d : ℝ × ℝ}, AffOn g P d → AffOn h P d := fun {P d} hP ↦ by
    obtain ⟨k, hk⟩ := hP
    refine ⟨k - (β * d.1 + γ * d.2), fun τ ↦ ?_⟩
    simp only [hh, hk, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have h00 : h 0 = 0 := by simp [hh]
  have hs0 : h (s, 0) = 0 := by simp only [hh, β]; field_simp; ring
  have h0w : h (0, w) = 0 := by simp only [hh, γ]; field_simp; ring
  -- vanishing on the three lines
  have zA : ∀ u, h (u, 0) = 0 := fun u ↦ by
    have := (aff h1).eq_zero (τ₁ := 0) (τ₂ := s) (Ne.symm hs) (by simpa using h00)
      (by simpa using hs0) u
    simpa using this
  have zB : ∀ v, h (0, v) = 0 := fun v ↦ by
    have := (aff h2).eq_zero (τ₁ := 0) (τ₂ := w) (Ne.symm hw0) (by simpa using h00)
      (by simpa using h0w) v
    simpa using this
  have hσw : w * σ = -s := by rw [hw]; field_simp
  have zC : ∀ τ : ℝ, h ((s, 0) + τ • ((σ, 1) : ℝ × ℝ)) = 0 := fun τ ↦ by
    refine (aff h3).eq_zero (τ₁ := 0) (τ₂ := w) (Ne.symm hw0) (by simpa using hs0) ?_ τ
    have e : ((s, 0) : ℝ × ℝ) + w • ((σ, 1) : ℝ × ℝ) = (0, w) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_mk, smul_eq_mul, mul_one]; linarith
      · simp
    rw [e]; exact h0w
  -- the standard triangle
  set h' : ℝ × ℝ → ℝ := fun p ↦ h (0 + p.1 • (s, 0) + p.2 • (0, w))
  have hH'' : H2 h' := hH'.comp 0 (s, 0) (0, w) (by unfold det; simp [hs, hw0])
  have z' : ∀ Q, h' Q = 0 := eq_zero_of_triangle
    (fun u ↦ by simp only [h']; convert zA (u * s) using 2; ext <;> simp)
    (fun v ↦ by simp only [h']; convert zB (v * w) using 2; ext <;> simp)
    (fun a b hab ↦ by
      simp only [h']
      have e : (0 : ℝ × ℝ) + a • ((s, 0) : ℝ × ℝ) + b • ((0, w) : ℝ × ℝ) =
          (s, 0) + (b * w) • ((σ, 1) : ℝ × ℝ) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.smul_mk, smul_eq_mul, mul_zero, add_zero,
            zero_add, mul_one]
          linear_combination s * hab - b * hσw
        · simp
      rw [e]; exact zC _)
    hH''
  refine ⟨g 0, β, γ, fun u v ↦ ?_⟩
  have := z' (u / s, v / w)
  simp only [h', hh] at this
  have e : (0 : ℝ × ℝ) + (u / s) • (s, 0) + (v / w) • (0, w) = (u, v) := by
    ext <;> simp <;> field_simp
  rw [e] at this
  linarith

/-- `g` with the coordinates exchanged. -/
def swapF (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p ↦ g p.swap

lemma affOn_swap {g : ℝ × ℝ → ℝ} {P d : ℝ × ℝ} : AffOn (swapF g) P d ↔ AffOn g P.swap d.swap := by
  have e : ∀ τ : ℝ, (P + τ • d).swap = P.swap + τ • d.swap := fun _ ↦ rfl
  simp only [AffOn, swapF, e]

lemma H2.swap {g : ℝ × ℝ → ℝ} (hH : H2 g) : H2 (swapF g) := by
  intro P
  obtain ⟨d, e, hde, hd, he⟩ := hH P.swap
  refine ⟨d.swap, e.swap, ?_, affOn_swap.2 hd, affOn_swap.2 he⟩
  intro h; apply hde; unfold det at h ⊢; simp only [Prod.fst_swap, Prod.snd_swap] at h; linarith

/-- **Normal form**: if the two axes are affine lines through the origin, then
`g (u, v) = α + β u + γ v + c u v`. -/
theorem normal_form {g : ℝ × ℝ → ℝ} (hH : H2 g) (h1 : AffOn g 0 (1, 0)) (h2 : AffOn g 0 (0, 1)) :
    ∃ α β γ c : ℝ, ∀ u v, g (u, v) = α + β * u + γ * v + c * u * v := by
  by_cases hA1 : ∃ s σ, s ≠ 0 ∧ σ ≠ 0 ∧ AffOn g (s, 0) (σ, 1)
  · obtain ⟨s, σ, hs, hσ, h3⟩ := hA1
    obtain ⟨α, β, γ, hg⟩ := affine_of_triangle hH h1 h2 hs hσ h3
    exact ⟨α, β, γ, 0, fun u v ↦ by rw [hg]; ring⟩
  by_cases hA2 : ∃ t ρ, t ≠ 0 ∧ ρ ≠ 0 ∧ AffOn g (0, t) (1, ρ)
  · obtain ⟨t, ρ, ht, hρ, h3⟩ := hA2
    obtain ⟨α, β, γ, hg⟩ := affine_of_triangle hH.swap (affOn_swap.2 h2) (affOn_swap.2 h1) ht hρ
      (affOn_swap.2 h3)
    refine ⟨α, γ, β, 0, fun u v ↦ ?_⟩
    have := hg v u
    simp only [swapF, Prod.swap_prod_mk] at this
    rw [this]; ring
  push Not at hA1 hA2
  have hv : ∀ s, AffOn g (s, 0) (0, 1) := by
    intro s
    by_cases hs : s = 0
    · subst hs; exact h2
    · obtain ⟨σ, hσ⟩ := exists_dir_one hH (s, 0)
      by_cases hσ0 : σ = 0
      · subst hσ0; exact hσ
      · exact absurd hσ (hA1 s σ hs hσ0)
  have hh : ∀ t, AffOn g (0, t) (1, 0) := by
    intro t
    by_cases ht : t = 0
    · subst ht; exact h1
    · obtain ⟨σ, hσ⟩ := exists_dir_one hH.swap (t, 0)
      have hσ' : AffOn g (0, t) (1, σ) := affOn_swap.1 hσ
      by_cases hσ0 : σ = 0
      · subst hσ0; exact hσ'
      · exact absurd hσ' (hA2 t σ ht hσ0)
  choose k hk using hv
  choose l hl using hh
  obtain ⟨β, hβ⟩ := h1
  obtain ⟨γ, hγ⟩ := h2
  have gs : ∀ s t, g (s, t) = g 0 + s * β + t * k s := fun s t ↦ by
    have e1 := hk s t
    have e2 := hβ s
    have p1 : ((s, 0) : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ) = (s, t) := by ext <;> simp
    have p2 : (0 : ℝ × ℝ) + s • ((1, 0) : ℝ × ℝ) = (s, 0) := by ext <;> simp
    rw [p1] at e1; rw [p2] at e2
    rw [e1, e2]
  have gt : ∀ s t, g (s, t) = g 0 + t * γ + s * l t := fun s t ↦ by
    have e1 := hl t s
    have e2 := hγ t
    have p1 : ((0, t) : ℝ × ℝ) + s • ((1, 0) : ℝ × ℝ) = (s, t) := by ext <;> simp
    have p2 : (0 : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ) = (0, t) := by ext <;> simp
    rw [p1] at e1; rw [p2] at e2
    rw [e1, e2]
  refine ⟨g 0, β, γ, l 1 - β, fun u v ↦ ?_⟩
  have e3 := gs u 1
  have e4 := gt u 1
  have hku : k u = γ + u * l 1 - u * β := by linarith
  rw [gs u v, hku]; ring

open _root_.ScottishBook44

lemma exists_smul_of_det_eq_zero {v w : ℝ × ℝ} (hv : v ≠ 0) (h : det v w = 0) :
    ∃ c : ℝ, w = c • v := by
  unfold det at h
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h2 ↦ hv (Prod.ext h1 h2)
    refine ⟨w.2 / v.2, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul, h1, mul_zero]
      rw [h1, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.1 h).resolve_left h2
    · simp only [Prod.smul_snd, smul_eq_mul]; field_simp
  · refine ⟨w.1 / v.1, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]; field_simp
    · simp only [Prod.smul_snd, smul_eq_mul]; field_simp; linarith

/-- Along a line of the graph through `(P, f P)` with direction `v`, `f` is affine with
slope `v.2.2`. -/
lemma affine_of_line {f : ℝ → ℝ → ℝ} {P : ℝ × ℝ} {v : ℝ × ℝ × ℝ}
    (hL : line (P.1, P.2, f P.1 P.2) v ⊆ graph f) (t : ℝ) :
    f (P.1 + t * v.1) (P.2 + t * v.2.1) = f P.1 P.2 + t * v.2.2 := by
  have := hL ⟨t, rfl⟩
  simp only [graph, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at this
  exact this.symm

/-- **Reduction**: two lines of the graph through every point give two non-parallel affine lines
in the plane. -/
lemma H2_of_lines (f : ℝ → ℝ → ℝ) (h : ∀ p ∈ graph f, 2 ≤ (linesThrough f p).encard) :
    H2 fun q : ℝ × ℝ ↦ f q.1 q.2 := by
  intro P
  set p : ℝ × ℝ × ℝ := (P.1, P.2, f P.1 P.2) with hpdef
  have hp : p ∈ graph f := rfl
  have h1 : 1 < (linesThrough f p).encard := lt_of_lt_of_le (by norm_num) (h p hp)
  obtain ⟨L1, L2, ⟨v, hv0, rfl, hv⟩, ⟨w, hw0, rfl, hw⟩, hne⟩ := Set.one_lt_encard_iff.1 h1
  have aff : ∀ u : ℝ × ℝ × ℝ, line p u ⊆ graph f → AffOn (fun q : ℝ × ℝ ↦ f q.1 q.2) P
      (u.1, u.2.1) := fun u hu ↦ ⟨u.2.2, fun τ ↦ by
    simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      using affine_of_line hu τ⟩
  have plane_ne : ∀ u : ℝ × ℝ × ℝ, u ≠ 0 → line p u ⊆ graph f → ((u.1, u.2.1) : ℝ × ℝ) ≠ 0 := by
    intro u hu0 hu hpl
    have e1 : u.1 = 0 := congrArg Prod.fst hpl
    have e2 : u.2.1 = 0 := congrArg Prod.snd hpl
    have := affine_of_line hu 1
    rw [e1, e2, mul_zero, add_zero, add_zero, one_mul] at this
    exact hu0 (Prod.ext e1 (Prod.ext e2 (by simp only [Prod.snd_zero]; linarith)))
  refine ⟨(v.1, v.2.1), (w.1, w.2.1), fun hdet ↦ hne ?_, aff v hv, aff w hw⟩
  obtain ⟨c, hc⟩ := exists_smul_of_det_eq_zero (plane_ne v hv0 hv) hdet
  have hc1 : w.1 = c * v.1 := congrArg Prod.fst hc
  have hc2 : w.2.1 = c * v.2.1 := congrArg Prod.snd hc
  have hc3 : w.2.2 = c * v.2.2 := by
    have a := affine_of_line hw 1
    have b := affine_of_line hv c
    rw [hc1, hc2, one_mul, one_mul] at a
    rw [a] at b
    linarith
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hw0 (Prod.ext (by simpa using hc1) (Prod.ext (by simpa using hc2) (by simpa using hc3)))
  have hwc : w = c • v := Prod.ext (by simpa using hc1) (Prod.ext (by simpa using hc2)
    (by simpa using hc3))
  subst hwc
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t / c, show p + (t / c) • c • v = p + t • v by rw [smul_smul, div_mul_cancel₀ t hc0]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t * c, show p + (t * c) • v = p + t • c • v by rw [smul_smul]⟩

theorem scottish_book_44 : type_of% ScottishBook44.scottish_book_44 := by
  intro f h
  have hH := H2_of_lines f h
  obtain ⟨d, e, hde, hd, he⟩ := hH 0
  set G : ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2 with hG
  set g : ℝ × ℝ → ℝ := fun p ↦ G (0 + p.1 • d + p.2 • e) with hgdef
  have hg : H2 g := hH.comp 0 d e hde
  have h1 : AffOn g 0 (1, 0) := by
    obtain ⟨k, hk⟩ := hd
    exact ⟨k, fun τ ↦ by simpa [hgdef] using hk τ⟩
  have h2 : AffOn g 0 (0, 1) := by
    obtain ⟨k, hk⟩ := he
    exact ⟨k, fun τ ↦ by simpa [hgdef] using hk τ⟩
  obtain ⟨α, β, γ, c, hnf⟩ := normal_form hg h1 h2
  set D := det d e with hD
  have hD0 : D ≠ 0 := hde
  have hfx : ∀ x y, f x y = α + β * ((x * e.2 - y * e.1) / D) + γ * ((d.1 * y - d.2 * x) / D) +
      c * ((x * e.2 - y * e.1) / D) * ((d.1 * y - d.2 * x) / D) := by
    intro x y
    have := hnf ((x * e.2 - y * e.1) / D) ((d.1 * y - d.2 * x) / D)
    have hp : (0 : ℝ × ℝ) + ((x * e.2 - y * e.1) / D) • d + ((d.1 * y - d.2 * x) / D) • e =
        (x, y) := by
      refine Prod.ext ?_ ?_ <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          zero_add] <;> field_simp <;> simp only [hD, det] <;> ring
    simp only [hgdef, hG] at this
    rw [hp] at this
    exact this
  by_cases hc : c = 0
  · left
    refine ⟨(β * e.2 - γ * d.2) / D, (γ * d.1 - β * e.1) / D, α, fun x y ↦ ?_⟩
    rw [hfx, hc]; field_simp; ring
  · right
    refine ⟨-c * e.2 * d.2 / D ^ 2, c * (e.2 * d.1 + e.1 * d.2) / D ^ 2, -c * e.1 * d.1 / D ^ 2,
      (β * e.2 - γ * d.2) / D, (γ * d.1 - β * e.1) / D, α, ?_, fun x y ↦ ?_⟩
    · have : (c * (e.2 * d.1 + e.1 * d.2) / D ^ 2) ^ 2 - 4 * (-c * e.2 * d.2 / D ^ 2) *
          (-c * e.1 * d.1 / D ^ 2) = c ^ 2 / D ^ 2 := by
        field_simp
        simp only [hD, det]
        ring
      rw [this]
      positivity
    · rw [hfx]; field_simp; ring

/-- A plane contains infinitely many lines through the point over the origin (the same
directions `(1, t, d + e t)` work at every point; only the origin is needed below). -/
lemma not_two_of_plane {f : ℝ → ℝ → ℝ} (hf : IsPlane f) :
    (linesThrough f (0, 0, f 0 0)).encard ≠ 2 := by
  obtain ⟨d, e, g, hfe⟩ := hf
  have hinf : (linesThrough f (0, 0, f 0 0)).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ ↦ line (0, 0, f 0 0)
      (1, t, d + e * t)) (fun t t' htt ↦ ?_) (fun t ↦ ?_)
    · have : ((0, 0, f 0 0) : ℝ × ℝ × ℝ) + (1 : ℝ) • ((1, t, d + e * t) : ℝ × ℝ × ℝ) ∈
          line (0, 0, f 0 0) (1, t', d + e * t') := by
        simp only at htt
        rw [← htt]; exact ⟨1, rfl⟩
      obtain ⟨τ, hτ⟩ := this
      have a := congrArg Prod.fst hτ
      have b := congrArg (fun q ↦ q.2.1) hτ
      simp at a b
      rw [a] at b
      linarith
    · refine ⟨(1, t, d + e * t), by simp, rfl, ?_⟩
      rintro _ ⟨τ, rfl⟩
      simp only [graph, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, hfe]
      ring
  rw [hinf.encard_eq]
  exact ENat.top_ne_ofNat 2

theorem scottish_book_44.variants.exactly_two :
    type_of% ScottishBook44.scottish_book_44.variants.exactly_two := by
  intro f h
  rcases scottish_book_44 f (fun p hp ↦ (h p hp).ge) with hpl | hhp
  · exact absurd (h (0, 0, f 0 0) rfl) (not_two_of_plane hpl)
  · exact hhp

/-- Rescaling the direction does not change the line. -/
lemma line_smul (p u : ℝ × ℝ × ℝ) {k : ℝ} (hk : k ≠ 0) : line p (k • u) = line p u := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t * k, by simp only [smul_smul]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t / k, by simp only [smul_smul, div_mul_cancel₀ t hk]⟩

/-- **Check that `exactly_two` is not vacuous**: through every point of the saddle `z = xy` there
are exactly two lines of the surface, `(1, 0, y₀)` and `(0, 1, x₀)`. -/
lemma encard_linesThrough_mul (p : ℝ × ℝ × ℝ) (hp : p ∈ graph fun x y ↦ x * y) :
    (linesThrough (fun x y ↦ x * y) p).encard = 2 := by
  obtain ⟨x₀, y₀, z₀⟩ := p
  simp only [graph, Set.mem_ofPred_eq] at hp
  subst hp
  set p : ℝ × ℝ × ℝ := (x₀, y₀, x₀ * y₀)
  have hsub : ∀ u : ℝ × ℝ × ℝ, (∀ t : ℝ, (x₀ + t * u.1) * (y₀ + t * u.2.1) = x₀ * y₀ + t * u.2.2) →
      line p u ⊆ graph fun x y ↦ x * y := by
    rintro u hu _ ⟨t, rfl⟩
    simp only [graph, Set.mem_ofPred_eq, p, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    exact (hu t).symm
  have hne : line p (1, 0, y₀) ≠ line p (0, 1, x₀) := by
    intro h
    have : p + (1 : ℝ) • ((1, 0, y₀) : ℝ × ℝ × ℝ) ∈ line p (0, 1, x₀) := h ▸ ⟨1, rfl⟩
    obtain ⟨τ, hτ⟩ := this
    have := congrArg Prod.fst hτ
    simp [p] at this
  have heq : linesThrough (fun x y ↦ x * y) p = {line p (1, 0, y₀), line p (0, 1, x₀)} := by
    ext L
    simp only [linesThrough, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv0, rfl, hv⟩
      obtain ⟨a, b, c⟩ := v
      have key : ∀ t : ℝ, (x₀ + t * a) * (y₀ + t * b) = x₀ * y₀ + t * c := by
        intro t
        have := hv ⟨t, rfl⟩
        simp only [graph, Set.mem_ofPred_eq, p, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul] at this
        exact this.symm
      have k1 := key 1
      have k2 := key (-1)
      have hab : a * b = 0 := by nlinarith
      have hc : c = x₀ * b + y₀ * a := by nlinarith
      rcases mul_eq_zero.1 hab with ha | hb
      · subst ha
        have hb : b ≠ 0 := by
          rintro rfl
          exact hv0 (by simp [hc])
        right
        rw [← line_smul p (0, 1, x₀) hb]
        congr 1
        simp [hc, mul_comm]
      · subst hb
        have ha : a ≠ 0 := by
          rintro rfl
          exact hv0 (by simp [hc])
        left
        rw [← line_smul p (1, 0, y₀) ha]
        congr 1
        simp [hc, mul_comm]
    · rintro (rfl | rfl)
      · exact ⟨_, by simp, rfl, hsub _ fun t ↦ by ring⟩
      · exact ⟨_, by simp, rfl, hsub _ fun t ↦ by ring⟩
  rw [heq, Set.encard_pair hne]

/-- A product of two independent linear forms plus an affine function has exactly two lines of
its graph through every point, with horizontal directions `(β, -α)` and `(δ, -γ)`, the kernels
of the two forms. -/
lemma encard_linesThrough_prod {f : ℝ → ℝ → ℝ} {α β γ δ d e g : ℝ} (hΔ : α * δ - β * γ ≠ 0)
    (hf : ∀ x y, f x y = (α * x + β * y) * (γ * x + δ * y) + d * x + e * y + g)
    (p : ℝ × ℝ × ℝ) (hp : p ∈ graph f) : (linesThrough f p).encard = 2 := by
  obtain ⟨x₀, y₀, z₀⟩ := p
  simp only [graph, Set.mem_ofPred_eq] at hp
  subst hp
  set Δ := α * δ - β * γ with hΔdef
  set L₁ := α * x₀ + β * y₀
  set L₂ := γ * x₀ + δ * y₀
  set p : ℝ × ℝ × ℝ := (x₀, y₀, f x₀ y₀)
  have key : ∀ u : ℝ × ℝ × ℝ, line p u ⊆ graph f ↔
      ∀ t : ℝ, f (x₀ + t * u.1) (y₀ + t * u.2.1) = f x₀ y₀ + t * u.2.2 := by
    intro u
    constructor
    · intro hu t
      have := hu ⟨t, rfl⟩
      simp only [graph, Set.mem_ofPred_eq, p, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] at this
      exact this.symm
    · rintro hu _ ⟨t, rfl⟩
      simp only [graph, Set.mem_ofPred_eq, p, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      exact (hu t).symm
  set w₁ : ℝ × ℝ × ℝ := (β, -α, -Δ * L₁ + d * β - e * α)
  set w₂ : ℝ × ℝ × ℝ := (δ, -γ, Δ * L₂ + d * δ - e * γ)
  have hw₁ : line p w₁ ⊆ graph f := (key w₁).2 fun t ↦ by
    simp only [w₁, hf, L₁, hΔdef]; ring
  have hw₂ : line p w₂ ⊆ graph f := (key w₂).2 fun t ↦ by
    simp only [w₂, hf, L₂, hΔdef]; ring
  have hw₁0 : w₁ ≠ 0 := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun q ↦ q.2.1) h
    simp only [w₁, Prod.fst_zero, Prod.snd_zero] at h1 h2
    exact hΔ (by rw [hΔdef]; linear_combination (-δ) * h2 - γ * h1)
  have hw₂0 : w₂ ≠ 0 := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun q ↦ q.2.1) h
    simp only [w₂, Prod.fst_zero, Prod.snd_zero] at h1 h2
    exact hΔ (by rw [hΔdef]; linear_combination α * h1 + β * h2)
  have hne : line p w₁ ≠ line p w₂ := by
    intro h
    have : p + (1 : ℝ) • w₁ ∈ line p w₂ := h ▸ ⟨1, rfl⟩
    obtain ⟨τ, hτ⟩ := this
    have h1 := congrArg Prod.fst hτ
    have h2 := congrArg (fun q ↦ q.2.1) hτ
    simp only [p, w₁, w₂, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, one_mul] at h1 h2
    apply hΔ
    have a' : τ * δ = β := by linarith
    have b' : τ * γ = α := by linarith
    rw [hΔdef]; linear_combination γ * a' - δ * b'
  have heq : linesThrough f p = {line p w₁, line p w₂} := by
    ext L
    simp only [linesThrough, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv0, rfl, hv⟩
      obtain ⟨a, b, c⟩ := v
      have k := (key (a, b, c)).1 hv
      have k1 := k 1
      have k2 := k (-1)
      simp only [hf] at k1 k2
      set A := α * a + β * b with hA
      set B := γ * a + δ * b with hB
      have hAB : A * B = 0 := by linear_combination (k1 + k2) / 2
      have hc : c = A * L₂ + L₁ * B + d * a + e * b := by linear_combination (k2 - k1) / 2
      rcases mul_eq_zero.1 hAB with h0 | h0
      · -- horizontal direction in the kernel of the first form
        have ha : a = (-B / Δ) * β := by
          field_simp; linear_combination (-β) * hB + δ * h0
        have hb : b = (-B / Δ) * -α := by
          field_simp; linear_combination α * hB - γ * h0
        have hk : -B / Δ ≠ 0 := by
          intro hk0
          apply hv0
          have hB0 : B = 0 := by
            rw [div_eq_zero_iff, neg_eq_zero] at hk0
            exact hk0.resolve_right hΔ
          rw [hk0, zero_mul] at ha hb
          rw [h0, hB0, ha, hb] at hc
          simp [ha, hb, hc]
        left
        rw [← line_smul p w₁ hk]
        congr 1
        refine Prod.ext ha (Prod.ext hb ?_)
        simp only [w₁, Prod.smul_snd, smul_eq_mul]
        rw [hc, h0, ha, hb]; field_simp; ring
      · -- horizontal direction in the kernel of the second form
        have ha : a = (A / Δ) * δ := by
          field_simp; linear_combination δ * hA - β * h0
        have hb : b = (A / Δ) * -γ := by
          field_simp; linear_combination (-γ) * hA + α * h0
        have hk : A / Δ ≠ 0 := by
          intro hk0
          apply hv0
          have hA0 : A = 0 := (div_eq_zero_iff.1 hk0).resolve_right hΔ
          rw [hk0, zero_mul] at ha hb
          rw [h0, hA0, ha, hb] at hc
          simp [ha, hb, hc]
        right
        rw [← line_smul p w₂ hk]
        congr 1
        refine Prod.ext ha (Prod.ext hb ?_)
        simp only [w₂, Prod.smul_snd, smul_eq_mul]
        rw [hc, h0, ha, hb]; field_simp; ring
    · rintro (rfl | rfl)
      · exact ⟨w₁, hw₁0, rfl, hw₁⟩
      · exact ⟨w₂, hw₂0, rfl, hw₂⟩
  rw [heq, Set.encard_pair hne]

/-- The quadratic part of a hyperbolic paraboloid is a product of two independent linear forms. -/
lemma exists_prod_of_isHyperbolicParaboloid {f : ℝ → ℝ → ℝ} (hf : IsHyperbolicParaboloid f) :
    ∃ α β γ δ d e g : ℝ, α * δ - β * γ ≠ 0 ∧
      ∀ x y, f x y = (α * x + β * y) * (γ * x + δ * y) + d * x + e * y + g := by
  obtain ⟨a, b, c, d, e, g, hD, hf⟩ := hf
  by_cases ha : a = 0
  · subst ha
    refine ⟨b, c, 0, 1, d, e, g, ?_, fun x y ↦ by rw [hf]; ring⟩
    intro h
    have : b = 0 := by linarith
    subst this
    norm_num at hD
  · set s := Real.sqrt (b ^ 2 - 4 * a * c) with hs
    have hs2 : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hD.le
    have hs0 : s ≠ 0 := (Real.sqrt_pos.2 hD).ne'
    refine ⟨1, (b - s) / (2 * a), a, (b + s) / 2, d, e, g, ?_, fun x y ↦ ?_⟩
    · field_simp; intro h; apply hs0; linarith
    · rw [hf]; field_simp; linear_combination y ^ 2 * hs2

/-- Converse of Problem 44: a hyperbolic paraboloid has exactly two lines through every point. -/
theorem encard_linesThrough_of_isHyperbolicParaboloid {f : ℝ → ℝ → ℝ}
    (hf : IsHyperbolicParaboloid f) (p : ℝ × ℝ × ℝ) (hp : p ∈ graph f) :
    (linesThrough f p).encard = 2 := by
  obtain ⟨α, β, γ, δ, d, e, g, hΔ, hf⟩ := exists_prod_of_isHyperbolicParaboloid hf
  exact encard_linesThrough_prod hΔ hf p hp

theorem scottish_book_44.variants.exactly_two_iff :
    type_of% ScottishBook44.scottish_book_44.variants.exactly_two_iff := fun f ↦
  ⟨scottish_book_44.variants.exactly_two f, fun hf p hp ↦
    encard_linesThrough_of_isHyperbolicParaboloid hf p hp⟩

end Funktor.ScottishBook44
