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
import Funktor.Open.P56.GeneratorSeq

/-!
# Scottish Book Problem 56: degree two in finite-dimensional spaces

Let `F` be a functional of degree two on a finite-dimensional real normed space, written as
`F x = F 0 + G x + b x x / 2`. If some generator `(r, v)` has `dGen ≠ 0` or `piGen ≢ 0`, then
`strong_of_generator` gives a blow-up sequence. Otherwise `G` is `ℝ`-linear and `b` is
`ℝ`-bilinear, hence `F` is continuous.
-/

namespace Funktor.Open.P56

open ScottishBook56 Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The representation `F x = F 0 + G x + b x x / 2` of a functional of degree two. -/
theorem exists_repr' {F : E → ℝ} (hF : IsOfDegree F 2) :
    ∃ (G : E →+ ℝ) (b : E → E → ℝ), (∀ u v, b u v = b v u) ∧
      (∀ u u' v, b (u + u') v = b u v + b u' v) ∧ ∀ x, F x = F 0 + G x + b x x / 2 := by
  have M3 := mixed_third_difference' (third_difference' hF)
  obtain ⟨b, hb⟩ : ∃ b : E → E → ℝ, ∀ u v, b u v = F (u + v) - F u - F v + F 0 :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hsymm : ∀ u v, b u v = b v u := fun u v ↦ by rw [hb, hb, add_comm u v]; ring
  have hadd : ∀ u u' v, b (u + u') v = b u v + b u' v := by
    intro u u' v
    have h := M3 0 u u' v
    simp only [zero_add] at h
    rw [hb, hb, hb]
    linarith
  have hGadd : ∀ x y, F (x + y) - b (x + y) (x + y) / 2 - F 0 =
      (F x - b x x / 2 - F 0) + (F y - b y y / 2 - F 0) := by
    intro x y
    have e : b (x + y) (x + y) = b x x + 2 * b x y + b y y := by
      rw [hadd, hsymm x (x + y), hsymm y (x + y), hadd, hadd, hsymm y x]
      ring
    rw [e, hb x y]
    ring
  refine ⟨AddMonoidHom.mk' (fun x ↦ F x - b x x / 2 - F 0) hGadd, b, hsymm, hadd, fun x ↦ ?_⟩
  simp

/-- If no generator works, then `F` is continuous (in finite dimension). -/
theorem continuous_of_no_generator [FiniteDimensional ℝ E] (b : E → E → ℝ)
    (hsymm : ∀ u v, b u v = b v u) (hadd : ∀ u u' v, b (u + u') v = b u v + b u' v)
    (F : E → ℝ) (c : ℝ) (G : E →+ ℝ) (hF : ∀ x, F x = c + G x + b x x / 2)
    (hno : ∀ (r : ℝ) (v y : E), piGen G b r v y = 0) : Continuous F := by
  have hb0 : ∀ u, b u 0 = 0 := by
    intro u
    have h := hadd 0 0 u
    rw [add_zero] at h
    rw [hsymm u 0]
    linarith
  have hGsmul : ∀ (r : ℝ) (v : E), G (r • v) = r * G v := by
    intro r v
    have h := hno r v 0
    unfold piGen ellGen at h
    rw [hb0, hb0] at h
    linarith
  have hbsmul : ∀ (r : ℝ) (v y : E), b (r • v) y = r * b v y := by
    intro r v y
    have h := hno r v y
    unfold piGen ellGen at h
    rw [hGsmul] at h
    linarith
  -- `G` and `u ↦ b u w` as linear maps
  let Gl : E →ₗ[ℝ] ℝ :=
    { toFun := G
      map_add' := map_add G
      map_smul' := fun r v ↦ by simp [hGsmul] }
  let L : E → E →ₗ[ℝ] ℝ := fun w ↦
    { toFun := fun u ↦ b u w
      map_add' := fun u u' ↦ hadd u u' w
      map_smul' := fun r u ↦ by simp [hbsmul] }
  have hGc : Continuous G := Gl.continuous_of_finiteDimensional
  let bs := Module.finBasis ℝ E
  have hQ : ∀ x, b x x = ∑ i, bs.repr x i * L (bs i) x := by
    intro x
    have h1 : b x x = L x x := rfl
    have h2 : L x x = L x (∑ i, bs.repr x i • bs i) := by rw [bs.sum_repr]
    rw [h1, h2, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    exact hsymm (bs i) x
  have hQc : Continuous fun x ↦ b x x := by
    have : (fun x ↦ b x x) = fun x ↦ ∑ i, bs.repr x i * L (bs i) x := funext hQ
    rw [this]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact ((bs.coord i).continuous_of_finiteDimensional).mul
      ((L (bs i)).continuous_of_finiteDimensional)
  have : F = fun x ↦ c + G x + b x x / 2 := funext hF
  rw [this]
  exact (continuous_const.add hGc).add (hQc.div_const 2)

/-- Scottish Book Problem 56, the strong property for `m = 2` in finite dimension, as stated in
`FormalConjectures/ScottishBook/56.lean`. -/
theorem finite_dimensional_degree_two :
    type_of% scottish_book_56.variants.finite_dimensional_degree_two := by
  intro E _ _ _ F hF hcont
  obtain ⟨G, b, hsymm, hadd, hrepr⟩ := exists_repr' hF
  by_cases hgen : ∃ (r : ℝ) (v : E), dGen b r v ≠ 0 ∨ ∃ y₀, piGen G b r v y₀ ≠ 0
  · obtain ⟨r, v, h⟩ := hgen
    exact strong_of_generator b hsymm hadd F (F 0) G hrepr r v h
  · exfalso
    apply hcont
    push Not at hgen
    exact continuous_of_no_generator b hsymm hadd F (F 0) G hrepr fun r v y ↦ (hgen r v).2 y

end Funktor.Open.P56

#print axioms Funktor.Open.P56.finite_dimensional_degree_two
