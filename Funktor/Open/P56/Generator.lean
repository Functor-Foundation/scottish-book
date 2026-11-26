/-
Copyright 2026 Functor Foundation.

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
import Funktor.Open.P56.WeakDegreeTwo

/-!
# Scottish Book Problem 56: quadratic functionals on a normed space, generator sequences

Let `F x = c + G x + b x x / 2` on a real normed space, with `G` additive and `b` symmetric and
biadditive. For `r : ℝ` and `v : E` put `w = r • v` and

* `dGen = b w w - 2 r b v w + r² b v v`,
* `ellGen y = r b v y - b w y`,
* `piGen y = r G v - G w + ellGen y`.

For rational `p ≈ N r`, rational `s` and `x = p • v - N • w + s • θ` we have
`F (x + y) = N² / 2 · dGen + N (piGen y + s · ellGen θ) + O(1)` (`expand`, `key_bound`).
If `dGen ≠ 0` or `piGen` is not identically zero, this gives a blow-up sequence
(`strong_of_generator`).
-/

namespace Funktor.Open.P56

open ScottishBook56 Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `dGen`: the leading coefficient attached to the generator `(r, v)`. -/
def dGen (b : E → E → ℝ) (r : ℝ) (v : E) : ℝ :=
  b (r • v) (r • v) - 2 * r * b v (r • v) + r ^ 2 * b v v

/-- `ellGen`: the additive functional attached to the generator `(r, v)`. -/
def ellGen (b : E → E → ℝ) (r : ℝ) (v y : E) : ℝ := r * b v y - b (r • v) y

/-- `piGen`: the first-order coefficient attached to the generator `(r, v)`. -/
def piGen (G : E →+ ℝ) (b : E → E → ℝ) (r : ℝ) (v y : E) : ℝ :=
  r * G v - G (r • v) + ellGen b r v y

theorem hom_comb (f : E →+ ℝ) (p s : ℚ) (N : ℕ) (v w θ : E) :
    f ((p : ℝ) • v - (N : ℝ) • w + (s : ℝ) • θ) = p * f v - N * f w + s * f θ := by
  rw [map_add, map_sub, map_ratCast_smul f ℝ ℝ p v, map_ratCast_smul f ℝ ℝ s θ,
    map_natCast_smul f ℝ ℝ N w]
  simp

section

variable (b : E → E → ℝ) (hsymm : ∀ u v, b u v = b v u)
  (hadd : ∀ u u' v, b (u + u') v = b u v + b u' v)

include hadd in
theorem b_comb (p s : ℚ) (N : ℕ) (v w θ z : E) :
    b ((p : ℝ) • v - (N : ℝ) • w + (s : ℝ) • θ) z = p * b v z - N * b w z + s * b θ z :=
  hom_comb (AddMonoidHom.mk' (fun u ↦ b u z) fun u u' ↦ hadd u u' z) p s N v w θ

include hsymm hadd in
theorem expand (F : E → ℝ) (c : ℝ) (G : E →+ ℝ) (hF : ∀ x, F x = c + G x + b x x / 2)
    (r : ℝ) (v θ y : E) (N : ℕ) (p s : ℚ) :
    F ((p : ℝ) • v - (N : ℝ) • (r • v) + (s : ℝ) • θ + y) =
      (N : ℝ) ^ 2 / 2 * dGen b r v + N * (piGen G b r v y + s * ellGen b r v θ) +
        (N * ((p : ℝ) - N * r)) * (r * b v v - b v (r • v)) +
        (F y + ((p : ℝ) - N * r) * G v + s * G θ + ((p : ℝ) - N * r) * b v y + s * b θ y +
          ((((p : ℝ) - N * r) * ((p : ℝ) - N * r)) * b v v +
            2 * ((((p : ℝ) - N * r) * s) * b v θ) + ((s : ℝ) * s) * b θ θ) / 2) := by
  obtain ⟨x, hx⟩ : ∃ x : E, x = (p : ℝ) • v - (N : ℝ) • (r • v) + (s : ℝ) • θ := ⟨_, rfl⟩
  rw [← hx]
  have hbadd : b (x + y) (x + y) = b x x + 2 * b x y + b y y := by
    rw [hadd, hsymm x (x + y), hsymm y (x + y), hadd, hadd, hsymm y x]
    ring
  have hxz : ∀ z, b x z = p * b v z - N * b (r • v) z + s * b θ z := fun z ↦ by
    rw [hx]; exact b_comb b hadd p s N v (r • v) θ z
  have hGx : G x = p * G v - N * G (r • v) + s * G θ := by
    rw [hx]; exact hom_comb G p s N v (r • v) θ
  have hxx : b x x = p * (p * b v v - N * b v (r • v) + s * b v θ) -
      N * (p * b v (r • v) - N * b (r • v) (r • v) + s * b (r • v) θ) +
      s * (p * b v θ - N * b (r • v) θ + s * b θ θ) := by
    rw [hxz x, hsymm v x, hsymm (r • v) x, hsymm θ x, hxz v, hxz (r • v), hxz θ,
      hsymm (r • v) v, hsymm θ v, hsymm θ (r • v)]
  rw [hF (x + y), hF y, map_add, hbadd, hGx, hxz y, hxx]
  unfold dGen piGen ellGen
  ring

include hsymm hadd in
/-- The remainder in `expand` is bounded when `|p - N r| ≤ 1 / (N + 1)` and `|s| ≤ 1`. -/
theorem key_bound (F : E → ℝ) (c : ℝ) (G : E →+ ℝ) (hF : ∀ x, F x = c + G x + b x x / 2)
    (r : ℝ) (v θ y : E) (N : ℕ) (p s : ℚ) (hp : |(p : ℝ) - N * r| ≤ 1 / ((N : ℝ) + 1))
    (hs : |(s : ℝ)| ≤ 1) :
    |F ((p : ℝ) • v - (N : ℝ) • (r • v) + (s : ℝ) • θ + y) -
        ((N : ℝ) ^ 2 / 2 * dGen b r v + N * (piGen G b r v y + s * ellGen b r v θ))| ≤
      |r * b v v - b v (r • v)| + |F y| + |G v| + |G θ| + |b v y| + |b θ y| +
        (|b v v| + 2 * |b v θ| + |b θ θ|) / 2 := by
  rw [expand b hsymm hadd F c G hF r v θ y N p s]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (p : ℝ) - N * r := ⟨_, rfl⟩
  rw [← hδ] at hp ⊢
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hδ1 : |δ| ≤ 1 := by
    have h1 : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact hp.trans h1
  have hNδ : |(N : ℝ) * δ| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hN0]
    have h1 : (N : ℝ) * (1 / ((N : ℝ) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_left hp hN0).trans h1
  have habs : ∀ a z : ℝ, |a| ≤ 1 → |a * z| ≤ |z| := fun a z ha ↦ by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha
  have hδδ : |δ * δ| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ hδ1 (abs_nonneg _) hδ1
  have hδs : |δ * (s : ℝ)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ hδ1 (abs_nonneg _) hs
  have hss : |(s : ℝ) * s| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ hs (abs_nonneg _) hs
  have k1 := abs_le.mp (habs _ (r * b v v - b v (r • v)) hNδ)
  have k2 := abs_le.mp (habs _ (G v) hδ1)
  have k3 := abs_le.mp (habs _ (G θ) hs)
  have k4 := abs_le.mp (habs _ (b v y) hδ1)
  have k5 := abs_le.mp (habs _ (b θ y) hs)
  have k6 := abs_le.mp (habs _ (b v v) hδδ)
  have k7 := abs_le.mp (habs _ (b v θ) hδs)
  have k8 := abs_le.mp (habs _ (b θ θ) hss)
  have k0 := abs_le.mp (le_refl |F y|)
  rw [abs_le]
  constructor <;> linarith

end

/-- If a lower bound `a k - C` with `a > 0` holds eventually, then `|u k| → ∞`. -/
theorem tendsto_of_eventually_linear {u : ℕ → ℝ} {a C : ℝ} (ha : 0 < a)
    (h : ∀ᶠ k : ℕ in atTop, a * (k : ℝ) - C ≤ |u k|) :
    Tendsto (fun k ↦ |u k|) atTop atTop :=
  tendsto_atTop_mono' atTop h
    (tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop))

end Funktor.Open.P56
