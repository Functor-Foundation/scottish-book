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
# Scottish Book Problem 72 (Mazur)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 72.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problems 26 and 72,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
-/

@[expose] public section

open Filter Topology

namespace ScottishBook72

/-- The condition defining spaces of type $(F_0)$ in Problem 26 of [Ul77]: if $x_n \to 0$ and the
numerical series $\sum |t_n|$ converges, then the series $\sum t_n x_n$ converges. -/
def IsF0 (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop :=
  ∀ (x : ℕ → E) (t : ℕ → ℝ), Tendsto x atTop (𝓝 0) → Summable (fun n ↦ |t n|) →
    ∃ s, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, t n • x n) atTop (𝓝 s)

/--
Let $E$ be a space of type $(F)$ with the following property: if $Z \subset E$ is a compact set,
then the smallest convex set containing $Z$ is also compact. Is $E$ then a space of type $(F_0)$?

Yes, with the definition of $(F_0)$ from Problem 26. Let $x_n \to 0$ and $\sum |t_n| < \infty$. The
set $Z = \{0\} \cup \{\pm x_n\}$ is compact, so its convex hull $C$ is compact, hence bounded. A
finite sum $\sum_{n \in T} t_n x_n$ lies in $\left(\sum_{n \in T} |t_n|\right) C$, so the partial
sums form a Cauchy sequence, and $E$ is complete. Proved in `Funktor/Open/P72/Main.lean`; the
argument is elementary and probably folklore, but we know of no published reference.

A space of type $(F)$ is a complete metrizable topological vector space; metrizability is not
used in the proof.
-/
@[category research solved, question, AMS 46]
theorem scottish_book_72 :
    ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
      [ContinuousSMul ℝ E] [T0Space E] [(uniformity E).IsCountablyGenerated] [CompleteSpace E],
      (∀ Z : Set E, IsCompact Z → IsCompact (convexHull ℝ Z)) → IsF0 E := by
  sorry

/-- The hypothesis of the problem is satisfiable: on the real line the convex hull of a compact
set is compact. -/
@[category test, AMS 46]
theorem scottish_book_72.variants.real :
    ∀ Z : Set ℝ, IsCompact Z → IsCompact (convexHull ℝ Z) := by
  sorry

end ScottishBook72
