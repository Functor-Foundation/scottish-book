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
# Scottish Book Problem 137 (S. Eilenberg)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 137.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 238–239 (commentary: the
  particular question was settled by J. L. Kelley, Trans. Amer. Math. Soc. 52 (1942), who credits
  Eilenberg and Zippin).
- [KW82] J. Keesling, D. C. Wilson, *A solution to a problem of Eilenberg concerning dimension
  lowering mappings*, Proc. Amer. Math. Soc. 86 (1982), 159–162 (not cited in the 2015 commentary;
  their example is a map on a compact metric space; they credit an earlier answer by L. R. Rubin,
  R. M. Schori, J. J. Walsh, General Topology Appl. 10 (1979), 93–102).
-/

@[expose] public section

namespace ScottishBook137

/--
The particular question: for every continuous mapping `f` of a square into the interval (with
nondegenerate image), is there a closed `0`-dimensional set whose image is an interval?

Positive (Kelley): there is a closed totally disconnected `K` with `f(K) = f(square)`. For compact
metric spaces, dimension `0` is the same as total disconnectedness (in Mathlib's small inductive
dimension, `HasSmallInductiveDimensionLE K 0`, this is a short corollary of the statement below).
The general question (a closed `Y ⊆ X` with `dim Y < dim f(Y)` whenever `dim X > dim f(X) > 0`)
is not stated: it uses covering dimension, which Mathlib does not provide (Mathlib has small
inductive dimension, which agrees with it on compact metric spaces, but that theorem is not in
Mathlib); [KW82] answers it negatively with a compact example (p. 159), as the problem requires.
The hypothesis `hnd` is redundant (for constant `f` a singleton works) but harmless.
-/
@[category research solved, question, AMS 54]
theorem scottish_book_137.parts.square (f : unitInterval × unitInterval → ℝ) (hf : Continuous f)
    (hnd : ∃ p q, f p ≠ f q) :
    ∃ K : Set (unitInterval × unitInterval), IsClosed K ∧ IsTotallyDisconnected K ∧
      f '' K = Set.range f := by
  sorry

end ScottishBook137
