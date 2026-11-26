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

public import FormalConjecturesUtil

/-!
# Scottish Book Problem 14 (Schauder, Mazur)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 14, p. 70
  (no commentary).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 14,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
- A. Wannebo, [arXiv:math/0401278](https://arxiv.org/abs/math/0401278) (density of polynomials in
  Sobolev spaces `W^{m,p}`, `1 ≤ p < ∞`, on bounded uniform domains, a class containing the cube;
  a new proof of a known result; an unrefereed preprint, which defines `W^{m,p}` as the closure of
  `C^m` functions).
- O. Nikodym, *Sur une classe de fonctions considérée dans l'étude du problème de Dirichlet*,
  Fund. Math. 21 (1933), 129–150 (functions absolutely continuous on lines).
- W. P. Ziemer, *Weakly Differentiable Functions*, Springer (1989), §2.1 (the ACL characterisation
  of Sobolev functions).
- R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003), Theorem 3.22
  (density of smooth functions on the closure of a domain with the segment condition).

*The entry.* Let `f(x₁, …, xₙ)` be defined in the cube `Kⁿ`, with all partial derivatives up to
order `r` existing almost everywhere, the derivatives up to order `r - 1` absolutely continuous on
almost every line parallel to an axis, and all partial derivatives up to order `r` in `Lᵖ`, `p > 1`.
Is there a sequence of polynomials converging to `f` in the mean of order `p`, together with all
partial derivatives up to order `r`? The authors note that they settled the case `r = 1`
positively, and that the analogous question makes sense for other domains.

*Status.* The answer is positive. In modern terms the hypotheses imply that `f` lies in the
Sobolev space `W^{r,p}` of the open cube, the pointwise partial derivatives being its weak
derivatives (the ACL characterisation going back to Nikodym, applied to the derivatives of order
`< r`); smooth functions on the closed cube are dense in `W^{r,p}` of the cube (the cube satisfies
the segment condition; Adams–Fournier, Theorem 3.22), and a smooth function on the closed cube is
approximated by polynomials together with its derivatives up to order `r`, uniformly (Weierstrass).
A proof of `scottish_book_14` and of the variants `order_one` and `one_le` along these lines, with a
dilation towards the centre and a mollification combined into one averaging operator and Landau
kernels for the polynomial step, is in `Funktor/ScottishBook14.lean`.

*Reading (modelling choices).*
- `Kⁿ = [0, 1]ⁿ` and `f` is real-valued; `n` and `r` are arbitrary (for `r = 0` the hypothesis is
  `f ∈ Lᵖ` and the question is the density of polynomials in `Lᵖ`).
- Partial derivatives are computed pointwise (`iteratedLineDeriv` along coordinate vectors, `0`
  where a derivative does not exist), in every order of differentiation; the entry does not distinguish
  the order of a mixed derivative, and we require the hypotheses for all of them.
- "Absolutely continuous on almost every straight line parallel to any axis" is the ACL condition
  `MeasureTheory.AbsolutelyContinuousOnLines`: absolute continuity on every compact subinterval of
  the open segment, for almost every line. The exceptional set of lines is measured through its
  union in the cube, which is equivalent by Fubini's theorem. Absolute continuity up to the closed
  segment would make the hypothesis depend on the values of `f` outside the cube (the derivatives at
  the boundary are two-sided), so we use the interior version, which is the classical one.
- The existence almost everywhere of the derivatives of order `≤ r` (the field
  `lineDifferentiable`) is stated because the entry states it; for a derivative of the form
  `∂ₘ (∂_{m'} f)` with `∂_{m'} f` absolutely continuous on almost every line it follows from the ACL
  condition (Lebesgue's theorem on each line and Fubini), and our proof does not use it.
- "Converges in the mean in the `p`-th power" is convergence of the `Lᵖ` seminorm on the cube, i.e.
  `∫ |wᵢ - f|ᵖ → 0`, and likewise for every partial derivative of order `≤ r`.
-/

@[expose] public section

namespace ScottishBook14

open MeasureTheory Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-- The cube `Kⁿ = [0, 1]ⁿ`. -/
abbrev cube (n : ℕ) : Set (Fin n → ℝ) := Set.Icc 0 1

/-- The partial derivative `∂ᵏf / ∂x_{m 0} ⋯ ∂x_{m (k - 1)}` of order `k` (the derivative in
`x_{m (k - 1)}` is taken first), computed pointwise; it is `0` where it does not exist. -/
noncomputable def partialDeriv {k : ℕ} (m : Fin k → Fin n) (f : (Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → ℝ :=
  iteratedLineDeriv ℝ (fun j ↦ Pi.single (m j) 1) f

/-- The hypotheses of the entry on `f`, for the order `r` and the exponent `p`:
* all partial derivatives of order `≤ r` exist almost everywhere in the cube;
* the partial derivatives of order `≤ r - 1` are absolutely continuous on almost every line parallel
  to an axis (locally inside the cube);
* all partial derivatives of order `≤ r`, including `f` itself, are in `Lᵖ` of the cube. -/
structure IsAdmissible (r : ℕ) (p : ℝ) (f : (Fin n → ℝ) → ℝ) : Prop where
  lineDifferentiable : ∀ k < r, ∀ m : Fin (k + 1) → Fin n, ∀ᵐ x ∂(volume.restrict (cube n)),
    LineDifferentiableAt ℝ (partialDeriv (Fin.tail m) f) x (Pi.single (m 0) 1)
  absolutelyContinuousOnLines : ∀ k < r, ∀ m : Fin k → Fin n,
    AbsolutelyContinuousOnLines (partialDeriv m f) 0 1
  memLp : ∀ k ≤ r, ∀ m : Fin k → Fin n,
    MemLp (partialDeriv m f) (ENNReal.ofReal p) (volume.restrict (cube n))

/-- `w i → f` in the mean of order `p` on the cube, together with all partial derivatives of
order `≤ r`. -/
def TendstoWithDerivs (r : ℕ) (p : ℝ) (w : ℕ → MvPolynomial (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ k ≤ r, ∀ m : Fin k → Fin n,
    Tendsto (fun i ↦ eLpNorm (partialDeriv m (fun x ↦ MvPolynomial.eval x (w i)) -
      partialDeriv m f) (ENNReal.ofReal p) (volume.restrict (cube n))) atTop (𝓝 0)

/-- **Scottish Book Problem 14** (Schauder, Mazur): every function on the cube satisfying the
hypotheses of the entry for the order `r` and the exponent `p > 1` is the limit, in the mean of
order `p` together with all partial derivatives of order `≤ r`, of a sequence of polynomials. -/
@[category research solved, AMS 41 46]
theorem scottish_book_14 :
    ∀ (n r : ℕ) (p : ℝ), 1 < p → ∀ f : (Fin n → ℝ) → ℝ, IsAdmissible r p f →
      ∃ w : ℕ → MvPolynomial (Fin n) ℝ, TendstoWithDerivs r p w f := by
  sorry

/-- The case `r = 1`, which the authors report having settled positively. -/
@[category research solved, AMS 41 46]
theorem scottish_book_14.variants.order_one :
    ∀ (n : ℕ) (p : ℝ), 1 < p → ∀ f : (Fin n → ℝ) → ℝ, IsAdmissible 1 p f →
      ∃ w : ℕ → MvPolynomial (Fin n) ℝ, TendstoWithDerivs 1 p w f := by
  sorry

/-- The exponent `p = 1` is allowed as well: for each exponent `p ≥ 1`, every function satisfying
the hypotheses of the entry for that `p` is the limit, in the mean of order `p` together with all
partial derivatives of order `≤ r`, of a sequence of polynomials (the entry asks only about
`p > 1`). -/
@[category research solved, AMS 41 46]
theorem scottish_book_14.variants.one_le :
    ∀ (n r : ℕ) (p : ℝ), 1 ≤ p → ∀ f : (Fin n → ℝ) → ℝ, IsAdmissible r p f →
      ∃ w : ℕ → MvPolynomial (Fin n) ℝ, TendstoWithDerivs r p w f := by
  sorry

/-- The partial derivatives of a smooth function are smooth. -/
@[category API, AMS 26]
theorem contDiff_partialDeriv {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) {k : ℕ}
    (m : Fin k → Fin n) : ContDiff ℝ ∞ (partialDeriv m f) := by
  rw [partialDeriv, hf.iteratedLineDeriv_eq (by exact_mod_cast le_top)]
  exact (ContinuousMultilinearMap.apply ℝ _ ℝ _).contDiff.comp
    (hf.iteratedFDeriv_right (m := ∞) (i := k) (by exact_mod_cast (le_top : (⊤ : ℕ∞) + k ≤ ⊤)))

/-- Every smooth function satisfies the hypotheses of the entry, for every `r` and `p`. -/
@[category test, AMS 26]
theorem scottish_book_14.test_hypothesis_smooth (r : ℕ) (p : ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) : IsAdmissible r p f where
  lineDifferentiable k _ m := ae_of_all _ fun x ↦
    ((contDiff_partialDeriv hf (Fin.tail m)).differentiable (by simp) x).lineDifferentiableAt
  absolutelyContinuousOnLines k _ m :=
    ((contDiff_partialDeriv hf m).of_le (by simp)).absolutelyContinuousOnLines 0 1
  memLp k _ m := by
    have hc := (contDiff_partialDeriv hf m).continuous
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).exists_bound_of_continuousOn
      hc.continuousOn
    have : IsFiniteMeasure (volume.restrict (cube n)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    exact MemLp.of_bound hc.aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hC))

/-- The hypothesis is not empty: a jump in the cube `[0, 1]` violates it already for `r = 1`. -/
@[category test, AMS 26]
theorem scottish_book_14.test_hypothesis_step (p : ℝ) :
    ¬ IsAdmissible 1 p (fun x : Fin 1 → ℝ ↦ if x 0 ≤ 1 / 2 then (0 : ℝ) else 1) := fun h ↦
  not_absolutelyContinuousOnLines_step (h.absolutelyContinuousOnLines 0 one_pos Fin.elim0)

/-- The conclusion holds for a polynomial (take the constant sequence). -/
@[category test, AMS 41]
theorem scottish_book_14.test_conclusion_polynomial (r : ℕ) (p : ℝ) (P : MvPolynomial (Fin n) ℝ) :
    TendstoWithDerivs r p (fun _ ↦ P) (fun x ↦ MvPolynomial.eval x P) := by
  intro k _ m
  simp

end ScottishBook14
