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
# Scottish Book Problem 179 (A. C. Offord)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 179, p. 50
  (dated January 1, 1939; the 2nd ed. of Mauldin's edition prints January 10, 1939).
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), pp. 270–271,
  commentary by W. A. Beyer: Littlewood and Offord (Mat. Sb. 12 (1943)) had `c log n/√n`, Erdős
  (Bull. AMS 51 (1945)) improved the bound to `c/√n`, Kleitman (Math. Z. 90 (1965)) to
  `C(n, ⌊n/2⌋)`, best possible, and Kleitman (Adv. Math. 5 (1970)) generalized to vectors in
  Hilbert space. The commentary then concludes that the answer to (ii) is "no".
- G. O. H. Katona, Studia Sci. Math. Hungar. 1 (1966), 59–63: the complex (planar) case,
  independently of Kleitman.
- arXiv:1707.01085 (on the concentration at a single point): "This bound is optimal as can be
  seen by taking g_i = 1".
-/

@[expose] public section

namespace ScottishBook179

open Finset

/-- The sign `±1` encoded by a boolean. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/--
If `a₀, a₁, …, aₙ` are real or complex numbers and `εᵥ = ±1`, then
`|a₀ + ε₁a₁ + ⋯ + εₙaₙ| ≥ min_{0 ≤ ν ≤ n} |a_ν|` except for a ratio at most `A/n^{1/4}` of the
`2ⁿ` sums.
(i) Find a short proof. (ii) When all `aᵥ = 1` the exceptional set has size `(A/√n) 2ⁿ`. Is this the
right upper bound whatever the numbers `aᵥ`?

We state the answer to (ii) as posed, "is `(A/√n) 2ⁿ` an upper bound for all choices": yes, in
the sharp form `C(n, ⌊n/2⌋)` (Erdős for real numbers, `variants.real`; Katona and Kleitman for
complex numbers, Kleitman for vectors). The commentary concludes "no", which does not match the
results it cites; it may refer to the exponent `1/4` of the theorem. We assume only `|aᵢ| ≥ 1` for
`i ≥ 1` and leave `a₀` free; by scaling this implies the statement with the minimum over
`0 ≤ ν ≤ n` (which is stronger).
-/
@[category research solved, question, AMS 5 60]
theorem scottish_book_179 (n : ℕ) (a₀ : ℂ) (a : Fin n → ℂ) (ha : ∀ i, 1 ≤ ‖a i‖) :
    #{ε : Fin n → Bool | ‖a₀ + ∑ i, (sgn (ε i) : ℂ) * a i‖ < 1} ≤ n.choose (n / 2) := by
  sorry

/-- Erdős (1945): the real case. -/
@[category research solved, AMS 5 60]
theorem scottish_book_179.variants.real (n : ℕ) (a₀ : ℝ) (a : Fin n → ℝ) (ha : ∀ i, 1 ≤ |a i|) :
    #{ε : Fin n → Bool | |a₀ + ∑ i, (sgn (ε i) : ℝ) * a i| < 1} ≤ n.choose (n / 2) := by
  sorry

/--
Sharpness: with `a₁ = ⋯ = aₙ = 1` and `a₀ = n mod 2`, exactly `C(n, ⌊n/2⌋)` of the `2ⁿ` sums
lie in `(-1, 1)`, so the bound in `scottish_book_179` cannot be improved. For odd `n` this is the
case "all `a_ν` equal to 1" of (ii); for even `n` we take `a₀ = 0` (with `a₀ = 1` no sum is
exceptional). This is the standard example (Erdős 1945, Kleitman 1965); by Stirling,
`C(n, ⌊n/2⌋) ~ 2ⁿ √(2/(π n))`.
-/
@[category textbook, AMS 5 60]
theorem scottish_book_179.variants.sharp (n : ℕ) :
    #{ε : Fin n → Bool | |((n % 2 : ℕ) : ℝ) + ∑ i, (sgn (ε i) : ℝ)| < 1} = n.choose (n / 2) := by
  sorry

end ScottishBook179
