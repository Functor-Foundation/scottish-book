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
# Scottish Book Problem 20 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 20.
- [Eg55] H. G. Eggleston, *A property of plane homeomorphisms*, Fund. Math. 42 (1955), 61–74.
- [Sz13] M. Szyszkowski, *Axial functions*, in *Traditional and present-day topics in real
  analysis*, Łódź University Press (2013), 253–264.
-/

@[expose] public section

open Filter Topology

namespace ScottishBook20

/-- An axial homeomorphism of the plane: `(x, y) ↦ (x, f(x, y))` or `(x, y) ↦ (g(x, y), y)`. -/
def IsAxial (τ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop :=
  (∀ p, (τ p).1 = p.1) ∨ (∀ p, (τ p).2 = p.2)

/-- The composition of a finite list of homeomorphisms. -/
def comp (l : List ((ℝ × ℝ) ≃ₜ (ℝ × ℝ))) : ℝ × ℝ → ℝ × ℝ :=
  (l.map (⇑)).foldr (· ∘ ·) id

/--
Consider the homeomorphisms of the plane of the form `x' = x, y' = f(x, y)` and
`y' = y, x' = g(x, y)`, and their finite compositions. Can every homeomorphism be approximated by
such? (Analogous problem in `n` dimensions.)

Eggleston [Eg55] settled the plane: uniform approximation on the whole plane is impossible in
general (stated here), while pointwise approximation is possible (`variants.pointwise`), and so is
uniform approximation of homeomorphisms of a closed square fixing its boundary (§§2–3 of [Eg55]).
Following [Eg55], the axial maps are taken here to be homeomorphisms onto the plane; the entry
speaks of one-to-one continuous maps, see `variants.injective`. The `n`-dimensional problem is,
according to [Sz13], only conjectured.
-/
@[category research solved, question, AMS 54 57]
theorem scottish_book_20 :
    ¬ ∀ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ ε > 0, ∃ l : List ((ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      (∀ τ ∈ l, IsAxial τ) ∧ ∀ p, dist (h p) (comp l p) < ε := by
  sorry

/-- The literal reading of the entry: the axial maps are one-to-one and continuous, not necessarily
onto the plane. The negative answer still holds (Eggleston's argument still applies; this
strengthens `scottish_book_20`). -/
@[category research solved, AMS 54 57]
theorem scottish_book_20.variants.injective :
    ¬ ∀ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ ε > 0, ∃ l : List (ℝ × ℝ → ℝ × ℝ),
      (∀ τ ∈ l, Continuous τ ∧ Function.Injective τ ∧
        ((∀ p, (τ p).1 = p.1) ∨ ∀ p, (τ p).2 = p.2)) ∧
      ∀ p, dist (h p) (l.foldr (· ∘ ·) id p) < ε := by
  sorry

/-- Pointwise approximation by finite compositions of axial homeomorphisms is possible [Eg55]. -/
@[category research solved, AMS 54 57]
theorem scottish_book_20.variants.pointwise (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) :
    ∃ ls : ℕ → List ((ℝ × ℝ) ≃ₜ (ℝ × ℝ)), (∀ n, ∀ τ ∈ ls n, IsAxial τ) ∧
      ∀ p, Tendsto (fun n ↦ comp (ls n) p) atTop (𝓝 (h p)) := by
  sorry

end ScottishBook20
