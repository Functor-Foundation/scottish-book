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
# Scottish Book Problem 1 (Banach)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 1 and its
  commentary.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 1 (July 17, 1935).
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  arXiv:2603.27867, §1.
-/

@[expose] public section

namespace ScottishBook1

/--
(a) When can a metric space (possibly of type `(B)`) be remetrized so that it becomes compact
(and complete), all sequences converging originally still converging in the new metric?
(b) Can, for example, the space `c₀` be so metrized?

We state (b), the concrete question: is there a compact metrizable topology on `c₀` coarser than
the norm topology (for a metrizable topology, keeping all convergent sequences convergent is the same
as being coarser, i.e. the identity being continuous)? `c₀` is modelled as `C₀(ℕ, ℝ)`.

Yes: [DSZ26] reports the separable case as solved (Anderson–Kadec, according to the commentary in the
2015 edition), and the non-separable cases of densities `ω₁` and `𝔠` (Banakh–Plichko); intermediate
densities are reported to be independent of ZFC. Part (a) is a characterization question and is not
stated.
-/
@[category research solved, question, AMS 46 54]
theorem scottish_book_1 :
    ∃ t : TopologicalSpace (ZeroAtInftyContinuousMap ℕ ℝ),
      (inferInstance : TopologicalSpace (ZeroAtInftyContinuousMap ℕ ℝ)) ≤ t ∧
        @CompactSpace _ t ∧ @TopologicalSpace.MetrizableSpace _ t := by
  sorry

end ScottishBook1
