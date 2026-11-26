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
# Scottish Book Problem 131 (A. Zygmund)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 131.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, p. 235 (remark: raised by
  Zygmund in a lecture in Lwów, solved positively by Marcinkiewicz, Bull. Sém. Math. Univ. Wilno,
  1938).
-/

@[expose] public section

namespace ScottishBook131

open MeasureTheory Filter Topology intervalIntegral

/--
Let `f` be continuous and suppose that the truncated Dini integrals
`∫ₕ¹ (f(x + t) - f(x)) / t dt` stay bounded as `h → 0⁺` for every `x` in a set `E` of positive
measure. Must the Dini integral `∫₀¹ (f(x + t) - f(x)) / t dt` exist almost everywhere in `E`?

The printed translation asks whether the integral "may not exist" almost everywhere in `E`; we read
the question as whether it must exist, which is the form in which Marcinkiewicz's theorem answers it
positively (the remark in the 2015 edition says "solved positively"). The analogous question for
other Dini integrals is not stated.
-/
@[category research solved, AMS 26 42]
theorem scottish_book_131 (f : ℝ → ℝ) (hf : Continuous f) (E : Set ℝ) (hE : MeasurableSet E)
    (hE0 : 0 < volume E)
    (hb : ∀ x ∈ E, ∃ C, ∀ h ∈ Set.Ioo (0 : ℝ) 1, |∫ t in h..1, (f (x + t) - f x) / t| ≤ C) :
    ∀ᵐ x ∂volume.restrict E, ∃ L,
      Tendsto (fun h ↦ ∫ t in h..1, (f (x + t) - f x) / t) (𝓝[>] 0) (𝓝 L) := by
  sorry

end ScottishBook131
