# Plan G: Mazur's goose — DONE 2026-11-12

**Status: G5 complete.** `Funktor.ScottishBook153.scottish_book_153` has exactly the type of
`ScottishBook153.scottish_book_153`, no `sorry`, standard axioms only.

# (original plan) (Scottish Book 153, negative answer, Mazur's own formulation)

Target: `Funktor.Goose.scottish_book_153` with the type of `ScottishBook153.scottish_book_153`
(checked by `audyt.py`: alpha-equivalent types, no `sorryAx`, standard axioms only):

```lean
¬ ∀ f : I → I → ℝ, Continuous (Function.uncurry f) → ∀ ε > 0,
    ∃ (n : ℕ) (a b : Fin n → I) (c : Fin n → ℝ),
      ∀ x y, |f x y - ∑ k, c k * f (a k) y * f x (b k)| ≤ ε
```

Own proof, written from scratch on Mathlib `0df444a3` (Lean v4.33.1).

## Route (main): Davie's construction as a concrete trace obstruction

No general theory of the approximation property (AP) is needed for the crown. Grothendieck's trace
criterion is used in a concrete form that we prove directly:

**Obstruction.** Suppose `M W : ℕ → ℕ → ℝ` with `M` bounded, `M i j → 0` as `i → ∞` uniformly in `j`
and as `j → ∞` uniformly in `i`, `∑ |W| < ∞`, and

- (Z) `∀ a b, ∑' (i, j), W i j * M a j * M i b = 0`,
- (T) `∑' (i, j), W i j * M i j ≠ 0`.

Interpolate `M` on the nodes `tᵢ = 2⁻ⁱ` by bumps `φᵢ` of radius `tᵢ/8` with pairwise disjoint
supports: `f x y = φ_{i(x)}(x) φ_{j(y)}(y) M (i(x)) (j(y))`, where `i(x)` (`act x`) is the only index
whose bump can be nonzero at `x` (continuous: uniform limit of finite truncations). (The first plan
used hat functions on `1/(i+1)`, at most two nonzero at a point; disjoint bumps made O2 and O4 shorter.) The functional `Φ g = ∑ W i j * g (tᵢ) (tⱼ)` has
`|Φ g| ≤ ‖W‖₁ ‖g‖∞`, kills every `(x, y) ↦ f a y * f x b` (by (Z) and bilinearity of the
interpolation), and `Φ f ≠ 0` by (T). A Mazur approximation within `ε < |Φ f| / ‖W‖₁` contradicts this.

**Davie data (complex).** `Gₙ = ZMod 3 × (Fin n → ZMod 2)` (order `3·2ⁿ`), characters
`χ_{a,S}(t, h) = ω^{a t} (-1)^{⟨S, h⟩}`. Triple trick: for each `S` pick `aₙ(S) ∈ ZMod 3`;
`H⁺ₙ = {σₛ = χ_{aₙ(S),S}}` (indexed by `Vₙ = Fin n → ZMod 2`, `2ⁿ` elements),
`H⁻ₙ = {χ_{b,S} : b ≠ aₙ(S)}` (indexed by `V_{n+1}`, `2ⁿ⁺¹` elements, written `τ_{S'}`).
Vectors on `Γ = Σ n, Gₙ`: `eⁿ_S = τ^{n-1}_S` on `G_{n-1}`, `εⁿ_S σⁿ_S` on `Gₙ`, `0` elsewhere.
`Φⁿ_g = 2^{-n-1} ∑_{S'} conj τⁿ_{S'}(g) e^{n+1}_{S'} − 2^{-n} ∑_S εⁿ_S conj σⁿ_S(g) eⁿ_S` (`g ∈ Gₙ`).
Columns `p ∈ P = {⋆} ∪ Γ`: `v_⋆ = e⁰`, `v_{(n,g)} = (n+1)² Φⁿ_g`. Weights: `W(γ, ⋆) = α⁰` (on `G₀`),
`W(γ, (n,g)) = [γ = (n,g)] / ((n+1)² |Gₙ|)`. Then (Z) is a finite telescoping identity
(`S(e^k_S) = 0`), (T) equals `α⁰(e⁰) = 1` (because `Φⁿ_g(g) = 0`), `∑|W| = 1 + ∑ (n+1)⁻²`, and the decay
of `M(γ, p) = v_p(γ)` follows from `‖Φⁿ_g‖∞ ≤ C √(n+2) 2^{-n/2}` (two random-choice lemmas).

**Realification.** `z ↦ [[Re z, −Im z], [Im z, Re z]]` is a ring map `ℂ → M₂(ℝ)` with
`R(z)ᵀ = R(z̄)`. With `M' = R(M)`, `W' = R(conj W)` (blockwise, indices `ℕ × Fin 2`), (Z) and (T)
transfer: `(T') = 2 Re (T) = 2`.

## Steps

| Id | Statement (informal) | File | Status |
|---|---|---|---|
| O1 | Hat functions `φᵢ : I → ℝ` on nodes `tᵢ = 1/(i+1)`: continuous, `≥ 0`, `φᵢ(tₖ) = δᵢₖ`, `∑ᵢ φᵢ ≤ 1`, at most two nonzero at each point, `φᵢ = 0` on `[0, t_{i+1}]`. | `Obstruction.lean` | ✅ `hat`, `hat_disjoint`, `act` (nodes `2⁻ⁱ`, bumps of radius `tᵢ/8` with disjoint supports instead of hats) |
| O2 | Interpolation `F M x y = φ_{act x} x · φ_{act y} y · M (act x) (act y)` (first plan: `∑' i j, φᵢ x φⱼ y M i j`): continuous on `I × I` under the decay hypotheses (uniform limit of finite truncations); grid values; `F (a) (tⱼ) = ∑' i, φᵢ a M i j` and symmetric. | `Obstruction.lean` | ✅ `F`, `F_node`, `F_left`, `F_right`, `continuous_F` (uniform limit of `FN`) |
| O3 | Functional `Φ W g = ∑' (i,j), W i j g (tᵢ) (tⱼ)`: linear, `|Φ g| ≤ ‖W‖₁ sup |g|`. | `Obstruction.lean` | ✅ `abs_tsum_le_of_le` |
| O4 | (Z) on the grid ⇒ `Φ ((x,y) ↦ F a y * F x b) = 0` for all `a b : I` (bilinearity, Fubini for absolutely summable families). | `Obstruction.lean` | ✅ `tsum_F_prod`, `abs_trace_le` |
| O5 | **Obstruction lemma (real).** (decay, `‖W‖₁ < ∞`, (Z), (T)) ⇒ `¬ ∀ f …` (the target type). | `Obstruction.lean` | ✅ `not_mazur_of_obstruction` (conclusion = upstream type of 153) |
| O6 | Transport to countable index types `ι κ` with cofinite decay (via `Encodable` injections into `ℕ`). | `Realify.lean` | ✅ `not_mazur_of_obstruction_countable` (injections into `ℕ`, extension by zero) |
| R1 | Realification: complex data (decay, `‖W‖₁ < ∞`, (Z), (T) `= 1`) ⇒ real data on `ι × Fin 2`, `κ × Fin 2`. | `Realify.lean` | ✅ `not_mazur_of_complex_obstruction` (hypothesis (T) as `Re ≠ 0`) |
| D1 | Characters of `Gₙ`: `χ_{a,S}`, `‖χ‖ = 1`, `χ(u+v) = χ u χ v`, `conj χ u = χ (−u)`, orthogonality in `u`, dual orthogonality `∑_{a,S} χ_{a,S} u = |Gₙ| [u = 0]`. | `Characters.lean` | ✅ symmetric pairing `pair : G n → G n → ℂ` (`G n = ZMod 3 × (Fin n → ZMod 2)`), `norm_pair`, `pair_add_left`, `pair_neg_left`, `sum_pair`, `sum_pair_mul_conj` (via `ZMod.stdAddChar`, `AddChar.sum_mulShift`) |
| D2 | **Counting lemma (Hoeffding by counting).** `c : K → Fin N → ℂ`, `‖c‖ ≤ 1`; finite `R ⊆ ℂ`, `‖ρ‖ ≤ 1`, `∑_{ρ∈R} ρ = 0`; if `4 |K| exp(−μ²/(2N)) < 1` then `∃ r : Fin N → R, ∀ k, ‖∑ₛ c k s * r s‖ ≤ 2μ`. Proof: `#{Re(θ̄ Σ) > μ} e^{sμ} ≤ ∑_r e^{s Re(θ̄ Σ)} = ∏ₛ ∑_ρ e^{s Re(θ̄ cₛ ρ)} ≤ (|R| cosh s)^N` (`Real.exp_mul_le_cosh_add_mul_sinh`, `Real.cosh_le_exp_half_sq`, `Finset.prod_univ_sum`), `θ ∈ {±1, ±i}`. | `Counting.lean` | ✅ `exists_good_choice` (any finite index type `σ`; conclusion `≤ 2μ` under `4 |K| exp(−μ²/(2N)) < 1`), `card_le_of_ge`, `sum_exp_le` |
| D3 | Partition lemma: `∃ aₙ, ∀ t ≠ 0, ∀ h, ‖∑_S ω^{aₙ(S) t} (−1)^{⟨S,h⟩}‖ ≤ λₙ` (D2 with `R = {1, ω, ω²}`, `N = 2ⁿ`, `|K| = 2ⁿ⁺¹`), `λₙ² = 2ⁿ⁺²(2n+3)`. | `Davie.lean` | ✅ `exists_partition` (only `t = 1` tests; `t = 2` by conjugation) |
| D4 | Sign lemma: given `a_{n-1}, aₙ`, `∃ εₙ : Vₙ → {±1}, ∀ g ∈ Gₙ, h ∈ G_{n-1}, ‖∑_S εₛ conj σⁿ_S(g) τ^{n-1}_S(h)‖ ≤ λₙ` (D2 with `R = {1, −1}`, `|K| = 9·2^{2n-1}`). | `Davie.lean` | ✅ `exists_signs` (stated at level `n+1`, `sigIdx`, `tauIdx`) |
| D5 | Definitions: `σ, τ` (with the index bijection `V_{n+1} ≃ {(b,S) : b ≠ aₙ(S)}`), `e`, `α` (both forms), `Φ`, `v`, `W`; supports (`eⁿ` lives on levels `n−1, n`; `Φⁿ` on `n−1, n, n+1`). | `Vectors.lean` | ✅ `Vectors.lean`, `Trace.lean` (`phi`), `Assembly.lean` (`vcol`, `Wt`) |
| D6 | Orthogonality consequences: `αⁿ_S(e^k_{S'}) = [n=k][S=S']` in both forms. | `Vectors.lean` | ✅ `alp_evec_self`, `alp_evec_succ`, `alp_evec_other`, `alq_evec_succ`, `alq_evec_self`, `alq_evec_other` |
| D7 | `‖Φⁿ_g‖∞ ≤ C √(n+2) 2^{-n/2}`: on `Gₙ` (D3, exact cancellation at `t = 0`), on `G_{n−1}` (D4 at level `n`), on `G_{n+1}` (D4 at level `n+1`, conjugated). | `Bounds.lean` | ✅ `norm_phi_le`: `‖Φⁿ_g γ‖ ≤ 6 · 2⁻ⁿ · μₙ₊₁`; `phi_other_level` (zero off levels `n-1, n, n+1`); level `n` via `sum_tau_eq`, `sum_pair_fst` |
| D8 | Telescoping: `∑_p x*_p(e^k_S) v_p = 0` (finite sums; levels `k−1, k` only) and `∑_p x*_p(v_p) = α⁰(e⁰) = 1`. | `Trace.lean` | ✅ `Trace.lean` (`EE_phi`, `phi_self`), `Assembly.lean` (`tsum_W_eq_EE`: finite-support reduction) |
| D9 | Complex Davie data satisfies the hypotheses of R1 (decay with `(n+1)²`, `‖W‖₁ = 1 + ∑ (n+1)⁻²`, (Z) from D8 by linearity, (T) = 1). | `Trace.lean` | ✅ `Assembly.lean`: `hZ_davie`, `hT_davie`, `summable_W`, `rows_decay`, `cols_decay`, `vcol_bounded`, `davie_not_mazur` |
| G5 | `scottish_book_153` (O6 + R1 + D9), same type as upstream. | `Funktor/ScottishBook153.lean` | ✅ `Funktor.ScottishBook153.scottish_book_153` (type = upstream by `rfl`: kernel-checked `example`s at the end of `Funktor/ScottishBook153.lean`, and by the audit; axioms: propext, Classical.choice, Quot.sound) |
| X1 | (bonus, paper) `c₀(Γ, ℂ)` has a closed subspace without AP (atlas-lean-style definition), from the same data. | `NoAP.lean` | ✅ `exists_c0_subspace_not_approximationProperty` (closed, separable subspace of `C₀(ℕ, ℂ)`), `exists_separable_banach_not_approximationProperty`; definition and trace obstruction in the library (`FormalConjecturesForMathlib/Analysis/Normed/Module/ApproximationProperty`) |

Mapping to the loop milestones: G2 = O1–O6 + R1 (the trace criterion in the form we need),
G3 = D1–D9 (Davie's space, as concrete data), G4 = assembly, G5 = crown. X1 after G5.

## Fallbacks

- D2 too heavy: use Mathlib's sub-Gaussian / Hoeffding (`Mathlib/Probability/Moments/SubGaussian.lean`)
  on the uniform measure on `Fin N → R`; or Chebyshev with 4th moments (bound `C (n+1)^{?} 2^{-n/4}`
  still summable after scaling).
- D3 deterministic alternative for even `n`: cubic multiplicative character of `GF(2ⁿ)` and Gauss sums
  (`gaussSum_mul_gaussSum_eq_card`).
- Realification trouble: run the whole Davie construction over `ℝ` with 2×2 rotation blocks from the
  start (characters of `ZMod 3` as rotations by `2π/3`).
- Interpolation trouble: put nodes on a Cantor-type set and use Tietze (`ContinuousMap.exists_extension`)
  for the continuous extension of `M` from the compact grid closure.
- If all else fails: Enflo's original construction (Walsh functions) or Szankowski.

Rules: no `sorry`, no `axiom`, no `native_decide`; `#print axioms` after each lemma; progress counted
by `audyt.py` (theorems in `Funktor/Goose/` without `sorryAx`).

## Implementation notes for D3–D9 (fixed 2026-11-12)

- Characters are `pair x : G n → ℂ` for `x : G n` (self-dual). `σⁿ_S = pair (aₙ S, S)` for `S : V n`;
  `τⁿ_{S'} = pair (tauIdx aₙ S')` for `S' : V (n+1)`, `tauIdx a S' = (a (tail S') + 1 + bit (S' 0), tail S')`
  with `bit : ZMod 2 → ZMod 3` (`0 ↦ 0`, `1 ↦ 1`), so `τ` runs over the characters `(b, S)`, `b ≠ a S`,
  bijectively (`Equiv.piFinSucc`).
- `μₙ = √(2ⁿ⁺¹(2n+3))`. D3: `‖∑_S (∏ᵢ e2(Sᵢhᵢ)) e3(aₙ S)‖ ≤ 2μₙ` for all `h` (t = 2 by conjugation).
  D4 at level `n+1`: `‖∑_{S'} conj σⁿ⁺¹_{S'}(g) τⁿ_{S'}(h) e2(εₙ₊₁ S')‖ ≤ 2μₙ₊₁` for `g : G (n+1)`, `h : G n`.
- Rows `Γ = Σ m, G m`. Vectors `e n S : Γ → ℂ` defined by cases on the level (one cast); value lemmas
  on levels `n` and `n-1`, zero elsewhere. Functionals `α n S x` (level `n`, `σ`-form) and `α' n S' x`
  (level `n`, `τ`-form for the vectors of level `n+1`): no casts.
- Columns `P = Option (Σ n, G n)`: `none ↦ e⁰`, `some ⟨n, g⟩ ↦ (n+1)² Φⁿ_g`,
  `Φⁿ_g = 2^{-n-1} ∑_{S'} conj τⁿ_{S'}(g) eⁿ⁺¹_{S'} − 2^{-n} ∑_S sgn εₙ(S) conj σⁿ_S(g) eⁿ_S`.
- `T x a = ∑'_p x*_p(x) v_p(a)`; `Lₙ x = |Gₙ|⁻¹ ∑_g x⟨n,g⟩ Φⁿ_g = 2^{-n-1} ∑ α'(x) eⁿ⁺¹ − 2^{-n} ∑ α(x) eⁿ`;
  `Lₙ(eⁿ⁺¹_S) = 2^{-n-1} eⁿ⁺¹_S`, `Lₙ(eⁿ_S) = −2^{-n} eⁿ_S`, `T(eᵏ_S) = 0` (telescoping, k = 0 and k+1).
- `Φⁿ_g` on level `n` equals `2^{-n-1}(3·2ⁿ[y=0] − 3 ∑_S σ_S(y))`, `y = u − g`: zero if `y₁ = 0`,
  D3 otherwise; on levels `n±1`: D4.
