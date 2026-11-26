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
# Scottish Book Problem 57 (Ruziewicz)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 57.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 57,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
-/

@[expose] public section

open Filter Topology

namespace ScottishBook57

/-- A positive function of $h \ne 0$ which decreases to $0$ together with $|h|$. -/
structure IsGauge (ω : ℝ → ℝ) : Prop where
  pos : ∀ h, h ≠ 0 → 0 < ω h
  mono_right : ∀ s t, 0 < s → s ≤ t → ω s ≤ ω t
  mono_left : ∀ s t, 0 < s → s ≤ t → ω (-s) ≤ ω (-t)
  tendsto : Tendsto ω (𝓝[≠] 0) (𝓝 0)

/--
Given are two functions $\omega(h)$ and $\varphi(h)$, decreasing with $|h|$ to $0$ and satisfying
$\lim_{h \to 0} \omega(h)/|h| = \infty$ and $\lim_{h \to 0} \omega(h)/\varphi(h) = \infty$. Does
there exist a function $f$ satisfying
(1) $|f(x + h) - f(x)| < \omega(h)$,
(2) $\limsup_{h \to 0} |f(x + h) - f(x)| / \varphi(h) = \infty$?

Yes; (2) is required at every point $x$. Let $\omega_0(t) = \min(\omega(t), \omega(-t))$. One
chooses scales $\lambda_j \to 0$ at which $\omega_0(t)/t$ is almost a record minimum and takes
$f(x) = \sum_j \tfrac14 \omega_0(\lambda_j)\, d(x/\lambda_j)$, where $d$ is the distance to the
nearest integer. Proved in `Funktor/Open/P57/Main.lean`; the construction is of Weierstrass type
and is probably known, but we know of no published reference.

[Ul77] prints condition (2) without the absolute value and with a plain limit; that version
fails for $\varphi(h) = |h|$ by the Denjoy–Young–Saks theorem, so we read it as an upper limit of
absolute values.
-/
@[category research solved, question, AMS 26]
theorem scottish_book_57 :
    ∀ ω φ : ℝ → ℝ, IsGauge ω → IsGauge φ →
      Tendsto (fun h ↦ ω h / |h|) (𝓝[≠] 0) atTop →
      Tendsto (fun h ↦ ω h / φ h) (𝓝[≠] 0) atTop →
      ∃ f : ℝ → ℝ, (∀ x h, h ≠ 0 → |f (x + h) - f x| < ω h) ∧
        ∀ x C, ∃ᶠ h in 𝓝[≠] 0, C < |f (x + h) - f x| / φ h := by
  sorry

/-- The hypotheses of the problem are satisfiable: $\omega(h) = \sqrt{|h|}$ and
$\varphi(h) = |h|$. -/
@[category test, AMS 26]
theorem scottish_book_57.variants.hypotheses :
    IsGauge (fun h ↦ √|h|) ∧ IsGauge (fun h ↦ |h|) ∧
      Tendsto (fun h ↦ √|h| / |h|) (𝓝[≠] 0) atTop := by
  sorry

end ScottishBook57
