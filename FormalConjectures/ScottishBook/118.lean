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
# Scottish Book Problem 118 (M. Fréchet)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 118.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 212–214, commentary:
  the problem goes back to Hadamard (1893); comparing the known bounds, the commentator concludes
  that there seems to be no simple analytic expression for `Δ(n)` and no analytic asymptotic
  expression either, but reports the bound of Clements and Lindström, which gives the asymptotics
  of `log Δ(n)`.
- [Ha93] J. Hadamard, *Résolution d'une question relative aux déterminants*, Bull. Sci. Math. (2) 17
  (1893), 240–246.
- [CL65] G. F. Clements, B. Lindström, *A sequence of (±1)-determinants with large values*,
  Proc. Amer. Math. Soc. 16 (1965), 548–550.
- [BO13] R. P. Brent, J. H. Osborn, *General lower bounds on maximal determinants of binary
  matrices*, [arXiv:1208.1805](https://arxiv.org/abs/1208.1805) (v6, 2013).
- R. P. Brent, J. H. Osborn, W. D. Smith, Australas. J. Combin. 66 (2016), 350–364, and the survey
  P. Browne, R. Egan, F. Hegarty, P. Ó Catháin, Electron. J. Combin. 28 (2021), P4.41 (later
  bounds; both known to us from the abstracts only).

Let `Δ(n)` be the largest absolute value of the determinant of an `n × n` matrix with entries `±1`.
Fréchet asks whether `Δ(n)` has a simple analytic expression, or at least an analytic asymptotic
expression. This is not a yes/no question; we record the precise statements the commentary gives
in its place: Hadamard's bound `Δ(n) ≤ n ^ (n / 2)`, the lower bound of Clements and Lindström,
and its consequence `log Δ(n) ~ log n ^ (n / 2)`. They are readings of the entry, not its literal
content.

Later results (not formalised). The commentary stops at 1965. Brent and Osborn [BO13, Theorem 9]
prove unconditionally `Δ(n) / n ^ (n / 2) ≥ (4 / (n e)) ^ (δ(n) / 2)`, where `δ(n)` is the distance
from `n` to the nearest order of a Hadamard matrix; with bounds on prime gaps this gives
`0 ≤ n log n − 2 log Δ(n) = O(n ^ (21/40) log n)` [BO13, Corollary 13], a sharper form of the
logarithmic asymptotics below. Assuming the Hadamard conjecture they get
`Δ(n) / n ^ (n / 2) ≥ (3n) ^ (-1/2)` [BO13, Corollary 18]. No closed formula for `Δ(n)` is known;
for example `Δ(94)` was unknown in 2013 [BO13, §4].

Modelling choices. A `±1` matrix is encoded by a matrix of booleans (`true ↦ 1`, `false ↦ -1`),
so that `Δ(n)` is a maximum over a finite type (`maxDet_one`, `maxDet_two` check the definition).
The bound `n ^ (n / 2)` is stated in squared form, `Δ(n) ^ 2 ≤ n ^ n`, to avoid real powers.
-/

@[expose] public section

namespace ScottishBook118

open Filter Topology

/-- The `±1` integer matrix encoded by a boolean matrix (`true ↦ 1`, `false ↦ -1`). -/
def signMatrix {n : ℕ} (s : Matrix (Fin n) (Fin n) Bool) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ if s i j then 1 else -1

/-- `Δ(n)`: the largest absolute value of the determinant of an `n × n` matrix with entries `±1`. -/
def maxDet (n : ℕ) : ℕ :=
  Finset.univ.sup fun s : Matrix (Fin n) (Fin n) Bool ↦ (signMatrix s).det.natAbs

@[category test, AMS 15]
theorem maxDet_one : maxDet 1 = 1 := by
  decide +kernel

@[category test, AMS 15]
theorem maxDet_two : maxDet 2 = 2 := by
  decide +kernel

/--
Hadamard's inequality for `±1` matrices [Ha93]: `Δ(n) ≤ n ^ (n / 2)`, stated as
`Δ(n) ^ 2 ≤ n ^ n`.

A reading of the entry following the commentary (Mauldin 2015, pp. 212–213). A proof (AM-GM on the
eigenvalues of `A Aᵀ`) is in `Funktor/ScottishBook118.lean`.
-/
@[category textbook, AMS 15]
theorem scottish_book_118.variants.hadamard_bound (n : ℕ) : maxDet n ^ 2 ≤ n ^ n := by
  sorry

/--
The lower bound of Clements and Lindström [CL65], as reported in the commentary (Mauldin 2015,
p. 213): `n ^ ((n / 2) (1 − C(n))) < Δ(n)` with `C(n) = log₂(4/3) / log₂ n` (for `n ≥ 2`; the
formula is undefined at `n = 1`). Since `n ^ (- (n / 2) C(n)) = (3/4) ^ (n / 2)`, this is
`(3n/4) ^ (n / 2) < Δ(n)`, stated here in squared form `(3n) ^ n < 4 ^ n Δ(n) ^ 2`, which also
holds for `n = 1`. A proof (leading blocks of the Walsh–Sylvester matrix, a Schur complement
recursion for their determinants, and Gibbs' inequality) is in `Funktor/ScottishBook118.lean`.
-/
@[category research solved, AMS 15]
theorem scottish_book_118.variants.clements_lindstrom (n : ℕ) (hn : 1 ≤ n) :
    (3 * n) ^ n < 4 ^ n * maxDet n ^ 2 := by
  sorry

/--
The answer at the logarithmic scale (Mauldin 2015, p. 213, from [Ha93] and [CL65]):
`log Δ(n) ~ log n ^ (n / 2)`, i.e. `log Δ(n) / ((n / 2) log n) → 1`.

A proof is in `Funktor/ScottishBook118.lean`; it does not use [CL65]: the average of `det A ^ 2`
over all sign matrices is `n!`, so `n! ≤ Δ(n) ^ 2 ≤ n ^ n`, which suffices at the logarithmic scale.
-/
@[category research solved, AMS 15]
theorem scottish_book_118.variants.log_asymptotic :
    Tendsto (fun n : ℕ ↦ Real.log (maxDet n) / ((n / 2 : ℝ) * Real.log n)) atTop (𝓝 1) := by
  sorry

end ScottishBook118
