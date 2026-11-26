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
# Scottish Book Problem 104 (Schauder)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 104, p. 189
  (no commentary).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 104,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
- C. B. Morrey, *On the solutions of quasi-linear elliptic partial differential equations*,
  Trans. Amer. Math. Soc. 43 (1938), 126–166; JFM 64.0460.02.
- C. B. Morrey, *Existence and differentiability theorems for the solutions of variational
  problems for multiple integrals*, Bull. Amer. Math. Soc. 46 (1940), 439–458; JFM 66.0476.02.
- R. Gratwick, *Singular sets and the Lavrentiev phenomenon*, Proc. Roy. Soc. Edinburgh Sect. A
  145 (2015), 513–533, arXiv:1503.06694.

*Status.* As stated, with the hypotheses of the entry, the claim is false: there is a smooth
integrand satisfying the growth and regularity conditions (with exponent `4`) and a smooth boundary
datum on the unit disc for which the infimum over `C¹` (and over `C²`) competitors is finite and not
attained (`Funktor/Open/P104/Main.lean`, in this repository: `f` independent of `z`, boundary datum
`φ(x, y) = y`, the infimum is the energy of the singular function `y r^(-1/4)`, approached by smooth
competitors and strictly below the integral of every `C¹` competitor). Both statements below are
therefore recorded as negations. In the example `f` is bounded below by `(p⁴ + q⁴) / 4` (and, by an
estimate not formalised, above by a multiple of `1 + p⁴ + q⁴`), and its Hessian in `(p, q)` is at
least the identity; what the entry does not control, and the example exploits, is the dependence on
`(x, y)`: along `|P| ~ r^(-1/4)` the derivatives of `f` in `(x, y)` grow like `|P|⁸`. For the
one-dimensional analogue, failure in the class `C¹` follows from Theorem 1 of R. Gratwick (Proc.
Roy. Soc. Edinburgh Sect. A 145 (2015), 513–533), where the unique minimiser has infinite derivative
on a prescribed set; Ball and Mizel (1985) gave related earlier examples of singular minimisers.
Under classical structural conditions on `f` and its derivatives, existence and regularity of
minimisers are the subject of Morrey's work cited above (see also his book *Multiple Integrals in
the Calculus of Variations*, Springer, 1966). The entry most likely assumes such conditions tacitly,
or a wider class of competitors; the category `research solved` records only that the statements as
written are settled, and they should not be presented as a solution of the entry.

*The entry.* Let `f(x, y, z, p, q)` be a sufficiently differentiable function of five variables with
`f > M (|p|^{2+a} + |q|^{2+a})`, `M` constant, `a > 0`. Find a minimum of
`∬_Ω f(x, y, z, z_x, z_y) dx dy` over a sufficiently regular region `Ω`, among all `z = z(x, y)`
with continuous first (possibly also second) derivatives and prescribed boundary values; the
boundary values may be assumed to have a given number of derivatives with respect to arc length.
The integral is assumed regular (`f_pp f_qq - f_pq² > 0`); a similar question is asked for free
boundary conditions. Prove the existence of a minimising function in a given class.

*Reading (modelling choices).*
- The printed exponent reads `z + a` in both the 1977 report and the 2015 edition; we read it as
  `2 + a` (the only reading in which the condition involves `p` and `q` alone, and the standard
  coercivity condition for double integrals). The printed regularity condition reads
  `f_pp f_qq - 4 f_pq > 0` (in the flattened text layer; superscripts may be lost); we read it as
  the Legendre condition `f_pp f_qq - f_pq² > 0`, presumably misprinted.
  Together with the growth condition it forces `f_pp > 0`, i.e. the Hessian of `f` in `(p, q)` is
  positive definite (otherwise `f` would be concave in `p` on all of `ℝ⁵`, contradicting
  superlinear growth). The printed condition itself is not formalised.
- `M > 0`; `f` is `C^∞` on `ℝ⁵`; the region is the open unit disc `Ω ⊆ ℝ²` (a special case of a
  "sufficiently regular" region); the boundary datum is the restriction of a `C^∞` function `φ` on
  the plane to the unit circle (so it has every number of derivatives with respect to arc length).
- Admissible functions: `C¹` functions on the plane (so `C¹` up to the boundary of the disc) equal
  to `φ` on the unit circle; the variant `c2` uses `C²` ("possibly also the second").
- The integral is taken as an extended non-negative integral (`f > 0`), so competitors with
  infinite integral are compared correctly.
- The question for free boundary conditions is not formalised.
- Competitors are `C¹` up to the boundary; the reading `C¹` inside and continuous up to the
  boundary is not covered by the counterexample in Lean (whose proof uses that the gradient of a
  competitor is bounded on the closed disc).
- The special choices (unit disc, smooth boundary datum) only weaken the universal claim, so its
  failure refutes every wider reading with the same class of competitors and the same conditions
  on `f`.
-/

@[expose] public section

namespace ScottishBook104

open MeasureTheory
open scoped ContDiff

/-- The open unit disc in `ℝ²`, the region `Ω`. -/
abbrev Disc : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1

/-- The unit circle in `ℝ²`, the boundary of `Ω`. -/
abbrev Circle : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1

/-- The second partial derivative `f_pp` of `f(x, y, z, p, q)`. -/
noncomputable def fpp (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x y z p q : ℝ) : ℝ :=
  deriv (fun p' ↦ deriv (fun p'' ↦ f x y z p'' q) p') p

/-- The second partial derivative `f_qq` of `f(x, y, z, p, q)`. -/
noncomputable def fqq (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x y z p q : ℝ) : ℝ :=
  deriv (fun q' ↦ deriv (fun q'' ↦ f x y z p q'') q') q

/-- The mixed second partial derivative `f_pq` of `f(x, y, z, p, q)`. -/
noncomputable def fpq (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x y z p q : ℝ) : ℝ :=
  deriv (fun q' ↦ deriv (fun p' ↦ f x y z p' q') p) q

/-- Schauder's conditions on the integrand: `f` is smooth, satisfies the growth condition
`f > M (|p|^{2+a} + |q|^{2+a})` for some constants `M > 0`, `a > 0`, and is regular:
`f_pp f_qq - f_pq² > 0`. -/
structure IsRegularIntegrand (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ (fun v : ℝ × ℝ × ℝ × ℝ × ℝ ↦ f v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2)
  growth : ∃ M : ℝ, 0 < M ∧ ∃ a : ℝ, 0 < a ∧ ∀ x y z p q : ℝ,
    M * (|p| ^ (2 + a) + |q| ^ (2 + a)) < f x y z p q
  regular : ∀ x y z p q : ℝ, fpq f x y z p q ^ 2 < fpp f x y z p q * fqq f x y z p q

/-- The integral `∬_Ω f(x, y, z, z_x, z_y) dx dy` (as an extended non-negative number). -/
noncomputable def integral (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ENNReal :=
  ∫⁻ w in Disc, ENNReal.ofReal (f (w 0) (w 1) (u w)
    (fderiv ℝ u w (EuclideanSpace.single 0 1)) (fderiv ℝ u w (EuclideanSpace.single 1 1)))

/-- `u` is admissible of class `C^k` for the boundary datum `φ`: `u` is `C^k` on the plane and
equals `φ` on the unit circle. -/
def Admissible (k : ℕ) (φ u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiff ℝ k u ∧ Set.EqOn u φ Circle

/--
Schauder's claim, as stated, fails: it is not true that for every integrand satisfying Schauder's
conditions and every smooth boundary datum the integral `∬_Ω f(x, y, z, z_x, z_y) dx dy` attains
its minimum among the `C¹` functions with the prescribed boundary values.

Proved in `Funktor/Open/P104/Main.lean` (`main`) by an explicit counterexample; reading and
conditions are ours (see the module docstring).
-/
@[category research solved, AMS 35 49]
theorem scottish_book_104 :
    ¬ ∀ f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ, IsRegularIntegrand f →
      ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ φ →
        ∃ u₀, Admissible 1 φ u₀ ∧ ∀ u, Admissible 1 φ u → integral f u₀ ≤ integral f u := by
  sorry

/--
The same claim in the class of `C²` functions ("possibly also the second continuous
derivatives") fails as well (`Funktor/Open/P104/Main.lean`, `main_c2`, same counterexample).
-/
@[category research solved, AMS 35 49]
theorem scottish_book_104.variants.c2 :
    ¬ ∀ f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ, IsRegularIntegrand f →
      ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ φ →
        ∃ u₀, Admissible 2 φ u₀ ∧ ∀ u, Admissible 2 φ u → integral f u₀ ≤ integral f u := by
  sorry

/-- Sanity check: a smooth boundary datum is itself admissible, so the class of competitors is
nonempty. -/
@[category test, AMS 49]
theorem admissible_self (k : ℕ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    Admissible k φ φ :=
  ⟨hφ.of_le (by exact_mod_cast le_top), fun _ _ ↦ rfl⟩

/-- The integrand `f = 1 + p² + q² + p⁴ + q⁴`. -/
noncomputable def quartic : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ _ _ p q ↦ 1 + p ^ 2 + q ^ 2 + p ^ 4 + q ^ 4

/-- Sanity check: `f = 1 + p² + q² + p⁴ + q⁴` satisfies Schauder's conditions (with `M = 1/2`,
`a = 2`), so the class of integrands is nonempty. -/
@[category test, AMS 49]
theorem isRegularIntegrand_quartic : IsRegularIntegrand quartic where
  contDiff := by unfold quartic; fun_prop
  growth := ⟨1 / 2, by norm_num, 2, by norm_num, fun x y z p q ↦ by
    have hp : |p| ^ ((2 : ℝ) + 2) = p ^ 4 := by
      rw [show (2 : ℝ) + 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs]
      exact abs_of_nonneg (by positivity)
    have hq : |q| ^ ((2 : ℝ) + 2) = q ^ 4 := by
      rw [show (2 : ℝ) + 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs]
      exact abs_of_nonneg (by positivity)
    show 1 / 2 * (|p| ^ ((2 : ℝ) + 2) + |q| ^ ((2 : ℝ) + 2)) < 1 + p ^ 2 + q ^ 2 + p ^ 4 + q ^ 4
    rw [hp, hq]; nlinarith [sq_nonneg p, sq_nonneg q, pow_two_nonneg (p ^ 2),
      pow_two_nonneg (q ^ 2)]⟩
  regular := fun x y z p q ↦ by
    have hP : ∀ q' : ℝ, (fun p ↦ deriv (fun p' ↦ quartic x y z p' q') p) =
        fun p ↦ 2 * p + 4 * p ^ 3 := fun q' ↦ funext fun p ↦
      ((((((hasDerivAt_const p (1 : ℝ)).add (hasDerivAt_pow 2 p)).add
        (hasDerivAt_const p (q' ^ 2))).add (hasDerivAt_pow 4 p)).add
          (hasDerivAt_const p (q' ^ 4))).congr_deriv (by norm_num) :
        HasDerivAt (fun p' ↦ quartic x y z p' q') (2 * p + 4 * p ^ 3) p).deriv
    have hQ : (fun q ↦ deriv (fun q' ↦ quartic x y z p q') q) = fun q ↦ 2 * q + 4 * q ^ 3 :=
      funext fun q ↦
        ((((((hasDerivAt_const q (1 : ℝ)).add (hasDerivAt_const q (p ^ 2))).add
          (hasDerivAt_pow 2 q)).add (hasDerivAt_const q (p ^ 4))).add
            (hasDerivAt_pow 4 q)).congr_deriv (by norm_num) :
          HasDerivAt (fun q' ↦ quartic x y z p q') (2 * q + 4 * q ^ 3) q).deriv
    have hC : ∀ t : ℝ, deriv (fun s : ℝ ↦ 2 * s + 4 * s ^ 3) t = 2 + 12 * t ^ 2 := fun t ↦
      ((((hasDerivAt_id' t).const_mul 2).add ((hasDerivAt_pow 3 t).const_mul 4)).congr_deriv
        (by norm_num; ring) : HasDerivAt (fun s : ℝ ↦ 2 * s + 4 * s ^ 3) (2 + 12 * t ^ 2) t).deriv
    have hpq : fpq quartic x y z p q = 0 := by
      have : (fun q' ↦ deriv (fun p' ↦ quartic x y z p' q') p) = fun _ ↦ 2 * p + 4 * p ^ 3 := by
        ext q'; exact congrFun (hP q') p
      simp [fpq, this]
    have h1 : fpp quartic x y z p q = 2 + 12 * p ^ 2 := by simp only [fpp, hP, hC]
    have h2 : fqq quartic x y z p q = 2 + 12 * q ^ 2 := by simp only [fqq, hQ, hC]
    rw [hpq, h1, h2]
    norm_num
    positivity

end ScottishBook104
