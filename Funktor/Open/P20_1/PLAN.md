# Scottish Book 20.1: plan for the upper bound k_n ≤ 3 (Bertini)

Status: the complex case is DONE (2026-11-12): `main` and `bounded` in `Main.lean`. The real
case is DONE as well (2026-11-12): `real` in `RealMain.lean`, with `Bertini/Real.lean` (R1)
and `Bertini/RealStep.lean` (R2, R3). Standard axioms, no unfinished proofs. The plan below is kept as a record.
Already in Lean: k_1 = 1, k_2 = 2, 3 ≤ k_n ≤ n over ℂ and ℝ (`LowerBound`, `SmallCases`, `RealCases`).

## Target

`scottish_book_20_1 : ∀ n ≥ 3, IsLeast {k | HasIrreducibleRestriction ℂ n k} 3`, then
`variants.bounded` and `variants.real`. What is missing is the upper bound:

> (T) K algebraically closed of characteristic 0, n ≥ 3, f ∈ K[x_1..x_n] irreducible. Then there is a
> 3-dimensional linear subspace W ⊂ K^n such that f restricted to W is irreducible.

## Reduction to one step

(T) follows by induction from

> (S) Let m ≥ 3 and f ∈ K[x_1..x_m][y] be irreducible and monic in y. Then there are c, t_0 ∈ K such that
> f(t_0 x_2 − c x_3, x_2, x_3, …, x_m, y) ∈ K[x_2..x_m][y] is irreducible (it is again monic in y).

Monicity is arranged by a linear change of coordinates (top form f_d(v) ≠ 0 for some v). The step uses
linear hyperplanes only, so the final 3-space passes through the origin. For m = 2 the statement is false
(cones, e.g. y² − x_1 x_2), which is why the answer is 3 and not 2.

Chart. Put g(s_1, s_3, x_2, x_4.., y) = f(s_1 x_2, x_2, s_3 x_2, x_4, …, y). Then g is monic in y and
irreducible (a factorization of g gives one of f over K[x][1/x_2], and K[x] is integrally closed), and the
pencil of linear hyperplanes x_1 + c x_3 = t x_2 becomes the pencil of parallel hyperplanes s_1 + c s_3 = t.
Irreducibility of the fibre of g implies irreducibility of the fibre of f (easy direction). So (S) follows from

> (AP) Affine pencil. R = K[s_1, s_2, z_1..z_k], g ∈ R[y] monic in y and irreducible. Then for all but
> finitely many c ∈ K, for all but finitely many t_0 ∈ K, g(t_0 − c s_2, s_2, z, y) is irreducible.

## Lemmas for (AP), main route

Notation: Q = Frac R = K(s_1, s_2, z), M = Q[y]/(g) (a field, finite separable over Q), u_c = s_1 + c s_2.

1. **L\*** (`Bertini/Transcendental.lean`; DONE: `exists_descent`, `exists_const`,
   field forms `mem_adjoin_of_isAlgebraic` (L\*) and `mem_range_of_isAlgebraic` (L1')). M a field, F ⊂ M a subfield, k ⊂ F an infinite subfield
   algebraically closed in F, τ a finite family algebraically independent over F. If w ∈ F(τ) is algebraic
   over k(τ), then w ∈ k(τ). Proof: write w = p(τ)/q(τ); specialize τ to points of k (values are algebraic
   over k, hence in k); apply a k-linear functional F → k to the coefficients; polynomial identity.
   Companion **L1'**: w ∈ k(τ_1, τ_2) algebraic over k(τ_1) lies in k(τ_1) (k[τ] integrally closed, or the
   same specialization argument).
2. **Z, Zariski's lemma** (`Bertini/Zariski.lean`; DONE: `finite_bad`, with
   `algebraicIndependent_change` and `key_step`). For all but finitely many c, K(u_c) is algebraically
   closed in M. Proof: let N_c be the algebraic closure of K(u_c) in M. M/Q has finitely many intermediate
   fields, so infinitely many bad c give c ≠ c' with N_c·Q = N_c'·Q. Then N_c' ⊂ N_c(u_c', z); by L\* and L1'
   every element of N_c' lies in K(u_c'). Contradiction.
   Mathlib: `Field.exists_primitive_element_iff_finite_intermediateField`, `IntermediateField.algebraicClosure`,
   `IntermediateField.mem_adjoin_iff`, `AlgebraicIndependent.sumElim_iff`.
3. **AI, absolute irreducibility** (`Bertini/Absolute.lean`; DONE:
   `irreducible_map_of_algClosedIn`, `exists_compositum`, and the application
   `irreducible_map_of_algClosedIn_functionField`: a monic `G` over `k[x']` with a root `η` generating a field
   `N = Q(η)` of degree `deg G` in which `k` is algebraically closed is irreducible over every algebraic
   extension of `k`. The statement is abstract in `Q` and `N`; no fraction field or `AdjoinRoot` is fixed.) k a field of characteristic 0, S = k[x'],
   G ∈ S[y] monic and irreducible, M = Frac(S)[y]/(G). If k is algebraically closed in M then G is irreducible
   over an algebraic closure Ω of k. Proof: a factor A over Ω has coefficients in a finite k' = k(θ); if the
   minimal polynomial p of θ stays irreducible over M, then in M[T]/(p) the root of G has degree d over
   Frac(S)(θ) but is a root of A of smaller degree; so p is reducible over M and a coefficient of a factor is
   algebraic over k and not in k (`integralClosure.mem_lifts_of_monic_of_dvd_map`).
4. **BN, Bertini-Noether in one parameter** (`Bertini/Specialize.lean`; DONE:
   `finite_not_irreducible`. The proof in the file differs from the sketch below: reducibility is expressed
   by `SplitsBelow` (two factors of smaller total degree), infinitely many reducible fibres give a splitting
   over an ultrapower of `K` (`exists_splitsBelow_of_infinite`), and a splitting over an extension field
   descends to an algebraically closed field through a point of a finitely generated algebra
   (`SplitsBelow.descend`). No monicity assumption is needed.) G ∈ K[t][x'][y] monic in y, irreducible
   over the algebraic closure of K(t). Then G(t_0) is irreducible for all but finitely many t_0 ∈ K.
   Proof: for each split of the y-degree write the system "A·B = G, A and B monic in y, bounded degree" as
   polynomial equations over K[t] in the unknown coefficients. No solution over Ω, so by the Nullstellensatz
   (`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`) 1 lies in the ideal over Ω, hence over K(t) (apply a
   K(t)-linear retraction Ω → K(t)), hence some nonzero q(t) lies in the ideal over K[t]; bad t_0 are roots of q.
5. **Gauss transfers** (now `Bertini/Pencil.lean`; first `FunField`, `varM`,
   `algebraicIndependent_varM`, `finiteDimensional_adjoin_varM`, `finite_bad_varM` (Zariski's lemma applied to
   the function field `Q[y]/(g)`). Then `algClosedIn_of_map`, `optionEquivLeft_map`,
   `map_optionEquivLeft_symm` and, in `Bertini/AffinePencil.lean`, `substHom` with `map_comp_substHom`,
   `aeval_pencilElt_injective`, the field `pencilField c = K(s_1 + c s_2)` inside `Q`, `paramHom`,
   `paramHom_injective`, `exists_eval₂_paramHom_eq_zero`. DONE: `finite_reducible_fibres`
   (for a good `c`: AI over `pencilField c`, then BN over `K[t]`, then translation back to the fibres) and the
   affine pencil theorem `affine_pencil`: for `h` monic in `y` over `K[z, s_2, s_1]` and irreducible, for all but
   finitely many `c`, the fibre `h.map (substHom (RingHom.id K) t_0 c)` is irreducible for all but finitely
   many `t_0`. Some lines of `AffinePencil.lean` are longer than 100 characters (to be wrapped).) Monic g irreducible in R[y] iff irreducible in Q[y]
   (`Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map`); change of variables s_1 ↦ t − c s_2;
   identification of the function field of G over K(t) with M.
6. **Assembly** (`Bertini/Chart.lean` DONE: `irreducible_map_chartRingHom` and the linear
   hyperplane step `exists_irreducible_hyperplane` for a polynomial monic in `y`, with `c`, `t_0` in arbitrary
   infinite sets, which prepares the real case. `Bertini/Monic.lean`, first part:
   `totalDegree_aeval_le`, `lineHom`, `coeff_lineHom`, `exists_lineHom_coeff_ne_zero` (a direction `v` with
   `v j_0 ≠ 0` in which the top-degree part of `f` does not vanish). `Monic.lean`, second part: `shear`,
   `shearEquiv` (the shear is an algebra automorphism for `v none ≠ 0`), `natDegree_optionEquivLeft_le`,
   `totalDegree_coeff_optionEquivLeft`, and `exists_shear_leadingCoeff`: for `f ≠ 0` over an infinite field
   there is a shear after which the leading coefficient with respect to the variable `none` is a nonzero
   constant. `Upper.lean`, first part: `IsLinearHom` (each
   variable goes to a linear form) with `IsLinearHom.comp`, `isLinearHom_rename`, `isLinearHom_shear`,
   `hyperAlgHom` with `optionEquivLeft_hyperAlgHom`, and the step `exists_linear_step`: an irreducible
   polynomial in `N + 4` variables has an irreducible image under a linear homomorphism to `N + 3`
   variables. DONE: `exists_linear_to_three` (induction over the number of
   variables), `IsLinearHom.exists_matrix`, and in `Funktor/Open/P20_1/Main.lean`:
   `hasIrreducibleRestriction_three`, `main : type_of% @scottish_book_20_1` and
   `bounded : type_of% @scottish_book_20_1.variants.bounded`.) (AP) from 2-5; chart; (S); coordinate change; induction;
   translation to `restrict` and `HasIrreducibleRestriction`; `main : type_of% @scottish_book_20_1`.

Order of work: 1, 2 (the mathematical heart, most API risk), then 4, 3, 5, 6. Each file is built with
`lake build --wfail` and committed separately. Estimated total: 3000-4500 lines.

## Real case (DONE: R0-R3 are formalized)

Target: `variants.real : ∀ n ≥ 3, IsLeast {k | HasIrreducibleRestriction ℝ n k} 3`. The lower bound is done
(`real_lower_bound`). For the upper bound let `f` be irreducible over ℝ in `n ≥ 3` variables.

- **R0** (DONE, `finite_bad_hyperplane` in `Chart.lean`): the hyperplane step in the form "for all but
  finitely many `c`, for all but finitely many `t_0`", so that further finite sets of parameters can be avoided.
- **R1, descent** (`Bertini/Real.lean`: `toC`, `conjP`, `reP`, `imP`,
  `toC_reP_add`, `reP_toC_mul`, `dvd_of_toC_dvd`, `isUnit_of_isUnit_toC`, `irreducible_of_irreducible_toC`;
  then `cplx`, `cplx_mul_conjP` (norm), `IndepPair`, `relations_of_conj_eq`,
  `not_dvd_conjP_of_indep` and `irreducible_sq_add_sq`; R1 is finished by
  `dvd_conjP_of_not_indep`, `exists_real_of_dvd_conjP` and the decomposition `irreducible_toC_or_sq_add_sq`).
  Either `f` is irreducible over ℂ, or `f = r (a² + b²)` with `r` a nonzero real constant,
  `a, b` real polynomials that are linearly independent over ℝ, and `a + i b` irreducible over ℂ. (Take an
  irreducible factor `g = a + i b` of `f` over ℂ; `a`, `b` are obtained with `coeffMap`; if `g` is not associated
  to its conjugate then `g ḡ = a² + b²` divides `f`.) Conversely, if `a + i b` is irreducible over ℂ and `a, b`
  are independent, then `a² + b²` is irreducible over ℝ.
- **R2, real step.** Carry a pair of real polynomials `(a, b)` with `a + i b` irreducible over ℂ through the step
  from n+1 to n variables with *real* data: a real shear (real points are Zariski dense, `MvPolynomial.funext_set`),
  real `c`, `t_0` (R0 with the infinite set of real numbers), and naturality of `shear`, `hyperAlgHom` under the
  base change ℝ → ℂ. If `a, b` are independent, they stay independent: shears and renamings are automorphisms,
  and for the hyperplane restriction the bad `(c, t_0)` lie in the zero set of a nonzero polynomial `E(c, t_0)`
  (choose two points `p, q` with `a(p) b(q) ≠ a(q) b(p)` and `p_2 q_3 ≠ p_3 q_2`; there is a hyperplane of the
  family through both).
- **R3, assembly.** Induction as in `exists_linear_to_three`, then `IsLinearHom.exists_matrix` over ℝ and the
  final theorem `real : type_of% @scottish_book_20_1.variants.real`.

Estimated size: 800-1200 lines. The case `b = 0` covers polynomials irreducible over ℂ.

## Backup routes

- For Z: the derivation proof (Lang) instead of the finiteness-of-intermediate-fields argument.
- For AI + BN together: Ruppert's criterion in Gao's form (reducibility over the algebraic closure is the
  rank drop of an explicit linear system), which makes the bad set closed by linear algebra; needs the hard
  direction of the criterion at the generic point.
- If the chart causes too much friction: prove Z directly for the ratio (ξ_1 + c ξ_3)/ξ_2.

## Risks

- Friction with `FractionRing (MvPolynomial …)`, `AdjoinRoot` and intermediate fields over varying bases.
- BN needs bookkeeping for "universal" factors with unknown coefficients.
- The argument has not been reviewed by an algebraic geometer; the statement (S) for m ≥ 3 and its failure
  for m = 2 match the expected answer k_n = 3.
- Novelty: the second edition of the Scottish Book (Mauldin 2015, pp. 93-94) records 20.1 as unsolved; four
  literature searches found nothing on the problem itself. Bertini-type theorems are classical, so the answer
  may be considered folklore by specialists.
