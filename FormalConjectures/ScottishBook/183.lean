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
# Scottish Book Problem 183 (N. N. Bogolyubov)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 183 (February 8,
  1940).
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), remark to Problem 183
  (the answer is no; an early counterexample of Conner and Floyd is presented in G. E. Bredon,
  *Introduction to Compact Transformation Groups*, Academic Press, 1972, pp. 58–61).
-/

@[expose] public section

namespace ScottishBook183

/--
Given a compact, connected and locally connected group of transformations of the `n`-dimensional
Euclidean space, prove (or give a counterexample) that one can introduce coordinates in this space in
which the transformations of the group are linear.

Negative (Conner and Floyd; see the remark in the 1981 edition). A group of transformations is a
compact Hausdorff, connected, locally connected topological group acting continuously and faithfully;
new coordinates are a homeomorphism `h` of `ℝⁿ`.
-/
@[category research solved, question, AMS 57]
theorem scottish_book_183 :
    ¬ ∀ (n : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [CompactSpace G] [ConnectedSpace G] [LocallyConnectedSpace G]
      [MulAction G (EuclideanSpace ℝ (Fin n))] [ContinuousSMul G (EuclideanSpace ℝ (Fin n))]
      [FaithfulSMul G (EuclideanSpace ℝ (Fin n))],
      ∃ h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n), ∀ g : G,
        ∃ A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
          ∀ x, h (g • h.symm x) = A x := by
  sorry

end ScottishBook183
