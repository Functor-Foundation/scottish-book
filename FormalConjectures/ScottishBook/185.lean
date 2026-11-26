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
# Scottish Book Problem 185 (Saks)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 185, pp. 273–274,
  with the commentary by R. O. Davies.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 185,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
- S. Saks, *Theory of the Integral*, Warsaw (1937), Chapter V (the area of a surface
  `z = F(x, y)`), p. 182.
- L. C. Young, *An expression connected with the area of a surface `z = F(x, y)`*, Duke Math. J. 11
  (1944), 43–57.

*The entry.* Is it true that for every continuous surface `z = f(x, y)`, `0 ≤ x ≤ 1`, `0 ≤ y ≤ 1`,
the surface area equals
`lim_{h → 0} ∫₀¹ ∫₀¹ √(((f(x + h, y) - f(x, y)) / h)² + ((f(x, y + h) - f(x, y)) / h)² + 1) dx dy`?
Saks remarks that the analogous statement holds for curves, and that for surfaces the theorem was
given by L. C. Young, but that the proof (in Saks's book) contains an error.

*Two versions.* Saks's book (formula on p. 182) states the theorem with two independent increments
`α, β → 0` (`f(x + α, y)` and `f(x, y + β)`); the entry uses a single increment `h` in both
directions, the "diagonal" `α = β = h`.

*Status.* According to the commentary by R. O. Davies (Mauldin 2015, pp. 273–274), the proof in
Saks's book rests on a false inequality, as pointed out by V. Jarník and by T. Radó and
P. V. Reichelderfer. Young (1944) showed that the correct part of the argument gives only that the
area is at most the limit of the integrals over `(α, β)`, and that the two-increment statement fails
for `F(x, y) = g(x + y)`, with `g` the Cantor function extended to the line in the same way
(constant on the translated complementary intervals, `g(x + 1) = g(x) + 1`); he also gave a
necessary and sufficient criterion for the two-increment equality. This settles Saks's version
negatively: the variant `two_increments`.

The entry's diagonal version is not settled by these sources: Davies writes that Young's criterion
is presumably not necessary for the equality with the diagonal limit, "with which Problem 185 is
concerned" (p. 274), and Young's surface itself does not refute it (for `F(x, y) = G(x + y)` the
diagonal integrals converge to `1 + √2`, the upper bound for its area; that this is the area is
expected but has not been checked). It is nevertheless false: for the reflected surface
`f(x, y) = G(x - y)` the diagonal integrals along `h = 2 / 3 ^ n` stay above `1 + √2 + c` for a
constant `c > 0`, while the area is at most `1 + √2`. This counterexample is formalised in
`Funktor/Open/P185/Main.lean` (in this repository); its novelty has not been checked against
Young (1944), which we have not read, and since it is a reflection of Young's example he may have
noted it. The main statement below is therefore recorded as a negation.

*Formalisation.*
- "Surface area" is the Lebesgue area of the nonparametric surface, the notion used by Saks:
  `MeasureTheory.lebesgueGraphArea` (the infimum of `liminf ∫ √(1 + ‖∇φₙ‖²)` over sequences of
  Lipschitz functions `φₙ` converging to `f` uniformly on the square). Lebesgue's original definition
  uses polyhedral approximants; over a square the two agree (see the library file). The area may be
  infinite, so it takes values in `ℝ≥0∞`, and so do the integrals.
- The difference quotients need the values of `f` slightly outside the square. We take `f`
  continuous on the whole plane; every continuous function on the square has such an extension,
  and the limit (if it exists) does not depend on the extension: the integrand differs from the one
  of another extension only on two strips of width `|h|`, where it is at most
  `2 ω(|h|) / |h| + 1` with `ω` a modulus of continuity, so these strips contribute `O(ω(|h|) + |h|)`.
  Taking `f` merely continuous on the square with arbitrary values outside would make the question
  trivially false.
- `h → 0` runs over `h ≠ 0` of both signs, as in the entry; likewise `α, β ≠ 0` in the variant.
  Young works over a square `[0, a]²`; the transfer to `[0, 1]²` by `f(x, y) = F(ax, ay) / a` (both the
  integrals and the area scale by `a⁻²`) is routine and not formalised.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace ScottishBook185

/-- The unit square `[0, 1]²` in the Euclidean plane. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Icc 0 1 ∧ p 1 ∈ Icc 0 1}

/-- Saks's integral with two increments,
`∫₀¹ ∫₀¹ √(((f(x + α, y) - f(x, y)) / α)² + ((f(x, y + β) - f(x, y)) / β)² + 1) dx dy`,
with values in `ℝ≥0∞`. -/
noncomputable def sakIntegral₂ (f : ℝ → ℝ → ℝ) (α β : ℝ) : ENNReal :=
  ∫⁻ y in Icc (0 : ℝ) 1, ∫⁻ x in Icc (0 : ℝ) 1,
    ENNReal.ofReal √(((f (x + α) y - f x y) / α) ^ 2 + ((f x (y + β) - f x y) / β) ^ 2 + 1)

/-- The integral of the entry, with one increment `h` in both directions. -/
noncomputable def sakIntegral (f : ℝ → ℝ → ℝ) (h : ℝ) : ENNReal := sakIntegral₂ f h h

/--
The diagonal version of the entry fails: it is not true that for every continuous surface
`z = f(x, y)` over the unit square the integrals with one increment `h` tend, as `h → 0`, to the
Lebesgue area of the surface.

A proof (the surface `G(x - y)`, Young's surface reflected in `y`) is in
`Funktor/Open/P185/Main.lean`; novelty not checked against Young (1944).
-/
@[category research solved, AMS 26 28]
theorem scottish_book_185 :
    ¬ ∀ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) →
      Tendsto (sakIntegral f) (𝓝[≠] 0)
        (𝓝 (lebesgueGraphArea unitSquare (fun p ↦ f (p 0) (p 1)))) := by
  sorry

/--
Saks's version with two independent increments fails (Young 1944; Mauldin 2015, pp. 273–274): it is
not true that for every continuous surface `z = f(x, y)` over the unit square the integrals tend, as
`(α, β) → (0, 0)`, to the Lebesgue area of the surface.

A proof (Young's surface `G(x + y)`, `G` the Cantor function extended by `G(t + 1) = G(t) + 1`: its
area is at most `1 + √2`, while along suitable `(α, β)` with `β ≪ α` the integrals tend to at least
`3`) is in `Funktor/ScottishBook185.lean`.
-/
@[category research solved, AMS 26 28]
theorem scottish_book_185.variants.two_increments :
    ¬ ∀ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) →
      Tendsto (fun αβ : ℝ × ℝ ↦ sakIntegral₂ f αβ.1 αβ.2) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0)
        (𝓝 (lebesgueGraphArea unitSquare (fun p ↦ f (p 0) (p 1)))) := by
  sorry

/-- Sanity check: the unit square has area `1`. -/
@[category test, AMS 28]
theorem scottish_book_185.test_volume_unitSquare : volume unitSquare = 1 := by
  have hs : unitSquare = (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
      Icc (fun _ ↦ 0) (fun _ ↦ 1) := by
    ext p
    simp only [unitSquare, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_two]
    tauto
  rw [hs, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp

/-- Sanity check: the properties in both statements hold for horizontal planes `z = c`, so they are
not false for a trivial reason (the integrals are `1` for all increments, and so is the area). -/
@[category test, AMS 26 28]
theorem scottish_book_185.test_const (c : ℝ) :
    Tendsto (sakIntegral fun _ _ ↦ c) (𝓝[≠] 0)
        (𝓝 (lebesgueGraphArea unitSquare (fun _ ↦ c))) ∧
      Tendsto (fun αβ : ℝ × ℝ ↦ sakIntegral₂ (fun _ _ ↦ c) αβ.1 αβ.2) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0)
        (𝓝 (lebesgueGraphArea unitSquare (fun _ ↦ c))) := by
  have h1 : ∀ α β, sakIntegral₂ (fun _ _ ↦ c) α β = 1 := by
    intro α β
    simp [sakIntegral₂]
  rw [lebesgueGraphArea_const, scottish_book_185.test_volume_unitSquare]
  have hd : sakIntegral (fun _ _ ↦ c) = fun _ ↦ 1 := funext fun h ↦ h1 h h
  have h2 : (fun αβ : ℝ × ℝ ↦ sakIntegral₂ (fun _ _ ↦ c) αβ.1 αβ.2) = fun _ ↦ 1 :=
    funext fun αβ ↦ h1 αβ.1 αβ.2
  rw [hd, h2]
  exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

end ScottishBook185
