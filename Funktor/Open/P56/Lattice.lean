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
import Funktor.Open.P56.Transfer

/-!
# Scottish Book Problem 56: the lattice representation

For a functional `F` of degree `m` and vectors `v`, `u`, put
`latD F v u i j y = (Δ_v)^i (Δ_u)^j F (y)`. Then for all natural numbers `a`, `n`

`F (y + a • v + n • u) = ∑_{j ≤ m} C(n, j) * ∑_{i ≤ m} C(a, i) * latD F v u i j y`

(`lattice_repr`): two applications of the Gregory–Newton formula, and the vanishing of mixed
differences of order `> m`. Moreover `latD F v u i j` is again a functional of degree `m`
(`isOfDegree_latD`).
-/

namespace Funktor.Open.P56

open ScottishBook56 Finset

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The iterated difference `(Δ_v)^i (Δ_u)^j F`. -/
def latD (F : E → ℝ) (v u : E) (i j : ℕ) : E → ℝ :=
  (fwdDiff v)^[i] ((fwdDiff u)^[j] F)

theorem latD_eq_zero {F : E → ℝ} {m : ℕ} (hF : IsOfDegree F m) (v u : E) {i j : ℕ}
    (hij : m < i + j) (y : E) : latD F v u i j y = 0 := by
  have h1 : (fwdDiff u)^[j] F = mixedDiff j (extTuple 0 (fun _ ↦ (0 : E)) u) F := by
    funext x
    have h := fwdDiff_iter_AS 0 (fun _ ↦ (0 : E)) u F j x
    have e0 : mixedDiff 0 (fun _ ↦ (0 : E)) F = F := funext fun z ↦ mixedDiff_zero _ F z
    rw [zero_add, e0] at h
    exact h
  unfold latD
  rw [h1, fwdDiff_iter_AS]
  exact AS_vanish hF _ (by omega) _ _

theorem sum_choose_cut (T : ℕ → ℝ) (m a : ℕ) (hT : ∀ i, m < i → T i = 0) :
    ∑ i ∈ range (a + 1), (a.choose i : ℝ) * T i = ∑ i ∈ range (m + 1), (a.choose i : ℝ) * T i := by
  have h1 : ∑ i ∈ range (a + 1), (a.choose i : ℝ) * T i =
      ∑ i ∈ range (a + m + 1), (a.choose i : ℝ) * T i := by
    refine sum_subset (range_subset_range.mpr (by omega)) fun i _ hi ↦ ?_
    rw [mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have h2 : ∑ i ∈ range (m + 1), (a.choose i : ℝ) * T i =
      ∑ i ∈ range (a + m + 1), (a.choose i : ℝ) * T i := by
    refine sum_subset (range_subset_range.mpr (by omega)) fun i _ hi ↦ ?_
    rw [mem_range] at hi
    rw [hT i (by omega), mul_zero]
  rw [h1, h2]

/-- The lattice representation. -/
theorem lattice_repr {F : E → ℝ} {m : ℕ} (hF : IsOfDegree F m) (v u y : E) (a n : ℕ) :
    F (y + a • v + n • u) =
      ∑ j ∈ range (m + 1), (n.choose j : ℝ) *
        ∑ i ∈ range (m + 1), (a.choose i : ℝ) * latD F v u i j y := by
  have h1 := shift_eq_sum_fwdDiff_iter u F n (y + a • v)
  have h2 : ∀ j, (fwdDiff u)^[j] F (y + a • v) =
      ∑ i ∈ range (m + 1), (a.choose i : ℝ) * latD F v u i j y := by
    intro j
    have h3 := shift_eq_sum_fwdDiff_iter v ((fwdDiff u)^[j] F) a y
    rw [h3]
    simp only [nsmul_eq_mul]
    exact sum_choose_cut (fun i ↦ latD F v u i j y) m a
      (fun i hi ↦ latD_eq_zero hF v u (by omega) y)
  rw [h1]
  simp only [nsmul_eq_mul, h2]
  exact sum_choose_cut (fun j ↦ ∑ i ∈ range (m + 1), (a.choose i : ℝ) * latD F v u i j y) m n
    (fun j hj ↦ sum_eq_zero fun i _ ↦ by rw [latD_eq_zero hF v u (by omega) y, mul_zero])

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem isOfDegree_fwdDiff [AddCommGroup E] [Module ℝ E] {G : E → ℝ} {m : ℕ}
    (hG : IsOfDegree G m) (h : E) : IsOfDegree (fwdDiff h G) m := by
  intro x k
  obtain ⟨a, ha⟩ := hG (x + h) k
  obtain ⟨b, hb⟩ := hG x k
  refine ⟨fun j ↦ a j - b j, fun t ↦ ?_⟩
  have e : x + (t : ℝ) • k + h = x + h + (t : ℝ) • k := by abel
  change G (x + (t : ℝ) • k + h) - G (x + (t : ℝ) • k) = _
  rw [e, ha t, hb t, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem isOfDegree_fwdDiff_iter [AddCommGroup E] [Module ℝ E] {G : E → ℝ} {m : ℕ}
    (hG : IsOfDegree G m) (h : E) (i : ℕ) : IsOfDegree ((fwdDiff h)^[i] G) m := by
  induction i with
  | zero => exact hG
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact isOfDegree_fwdDiff ih h

theorem isOfDegree_latD {F : E → ℝ} {m : ℕ} (hF : IsOfDegree F m) (v u : E) (i j : ℕ) :
    IsOfDegree (latD F v u i j) m :=
  isOfDegree_fwdDiff_iter (isOfDegree_fwdDiff_iter hF u j) v i

end Funktor.Open.P56
