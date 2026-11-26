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
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max

/-!
# Rigidity of a configuration with distinct areas

Problem 41, finite-dimensional variant, step R (the vertex permutation is `± id`).

Let `d k l` be numbers (the determinants `det (V k, V l)` of a planar configuration) whose absolute
values are positive off the diagonal and pairwise separated by `γ` on distinct unordered pairs. If
an injective `π` and signs `f k = ±1` satisfy `|f k * f l * a * d (π k) (π l) - d k l| ≤ e` for all
`k, l` (this is what a linear map `T` with `det T = a` and `T W (π k) ≈ f k • V k` gives), with `e`
small, then `π = id` and all signs are equal. The proof compares the largest value `|d p q|` with
its
preimage to get `|a| ≈ 1`, then matches the unordered pairs one by one.
-/

namespace ScottishBook41.Fin

/-- **Rigidity.** Separated areas force an almost-determinant-preserving matching of a planar
configuration to be the identity, with a common sign. -/
theorem rigid {ι : Type*} [Finite ι] (d : ι → ι → ℝ) (π : ι → ι) (hπ : Function.Injective π)
    (f : ι → ℝ) (hf : ∀ k, |f k| = 1) (a : ℝ) {γ e : ℝ}
    (h3 : ∀ k : ι, ∃ l j : ι, l ≠ k ∧ j ≠ k ∧ l ≠ j)
    (hpos : ∀ k l : ι, k ≠ l → e < |d k l|)
    (hsep : ∀ k l p q : ι, k ≠ l → p ≠ q → ¬ ((k = p ∧ l = q) ∨ (k = q ∧ l = p)) →
      γ ≤ |(|d k l| - |d p q|)|)
    (he : 2 * e < γ)
    (hrel : ∀ k l, |f k * f l * a * d (π k) (π l) - d k l| ≤ e) :
    π = id ∧ ∀ k l, f k = f l := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨k₀⟩⟩
  · exact ⟨funext fun k => isEmptyElim k, fun k => isEmptyElim k⟩
  have he0 : 0 ≤ e := (abs_nonneg _).trans (hrel k₀ k₀)
  -- `|a| * |d (π k) (π l)|` is `e`-close to `|d k l|`
  have habs : ∀ k l, |(|a| * |d (π k) (π l)| - |d k l|)| ≤ e := by
    intro k l
    have h := abs_abs_sub_abs_le_abs_sub (f k * f l * a * d (π k) (π l)) (d k l)
    rw [abs_mul, abs_mul, abs_mul, hf, hf, one_mul, one_mul] at h
    exact h.trans (hrel k l)
  -- the largest value gives `|a| ≈ 1`
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image (Finset.univ : Finset (ι × ι))
    (fun x => |d x.1 x.2|) ⟨(k₀, k₀), Finset.mem_univ _⟩
  set Dm := |d x.1 x.2| with hDm
  have hmax : ∀ k l, |d k l| ≤ Dm := fun k l => hx (k, l) (Finset.mem_univ _)
  obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.1 hπ) x.1
  obtain ⟨l, hl⟩ := (Finite.injective_iff_surjective.1 hπ) x.2
  have hup : |a| * Dm ≤ Dm + e := by
    have h := habs k l
    rw [hk, hl] at h
    linarith [(abs_le.1 h).2, hmax k l]
  have hlow : Dm ≤ |a| * Dm + e := by
    have h := (abs_le.1 (habs x.1 x.2)).1
    have h2 : |a| * |d (π x.1) (π x.2)| ≤ |a| * Dm :=
      mul_le_mul_of_nonneg_left (hmax _ _) (abs_nonneg a)
    linarith
  have hclose : ∀ k l, |(|d (π k) (π l)| - |d k l|)| ≤ 2 * e := by
    intro k l
    have h := abs_le.1 (habs k l)
    have hm := hmax (π k) (π l)
    have h0 := abs_nonneg (d (π k) (π l))
    rw [abs_le]
    rcases le_total |a| 1 with ha | ha
    · have h1 : (1 - |a|) * |d (π k) (π l)| ≤ (1 - |a|) * Dm :=
        mul_le_mul_of_nonneg_left hm (by linarith)
      have h2 : 0 ≤ (1 - |a|) * |d (π k) (π l)| := mul_nonneg (by linarith) h0
      constructor <;> nlinarith
    · have h1 : (|a| - 1) * |d (π k) (π l)| ≤ (|a| - 1) * Dm :=
        mul_le_mul_of_nonneg_left hm (by linarith)
      have h2 : 0 ≤ (|a| - 1) * |d (π k) (π l)| := mul_nonneg (by linarith) h0
      constructor <;> nlinarith
  -- unordered pairs are fixed
  have hpair : ∀ k l, k ≠ l → (π k = k ∧ π l = l) ∨ (π k = l ∧ π l = k) := by
    intro k l hkl
    by_contra hn
    have := hsep (π k) (π l) k l (hπ.ne hkl) hkl hn
    linarith [hclose k l]
  have hid : π = id := by
    funext k
    obtain ⟨l, j, hl, hj, hlj⟩ := h3 k
    rcases hpair k l (Ne.symm hl) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · rcases hpair k j (Ne.symm hj) with ⟨h2, -⟩ | ⟨h2, -⟩
      · exact h2
      · exact absurd (h1.symm.trans h2) hlj
  refine ⟨hid, ?_⟩
  -- the signs
  have hsign : ∀ k l, k ≠ l → 0 < f k * f l * a := by
    intro k l hkl
    have h := hrel k l
    rw [hid] at h
    simp only [id] at h
    refine lt_of_not_ge fun hneg => ?_
    have : |d k l| ≤ |f k * f l * a * d k l - d k l| := by
      rw [show f k * f l * a * d k l - d k l = (f k * f l * a - 1) * d k l by ring, abs_mul]
      refine le_mul_of_one_le_left (abs_nonneg _) ?_
      rw [abs_of_neg (by linarith)]
      linarith
    linarith [hpos k l hkl]
  have hf' : ∀ k, f k = 1 ∨ f k = -1 := fun k => (abs_eq zero_le_one).1 (hf k)
  intro k l
  by_cases hkl : k = l
  · rw [hkl]
  obtain ⟨u, v, hu, hv, huv⟩ := h3 k
  obtain ⟨j, hjk, hjl⟩ : ∃ j, j ≠ k ∧ j ≠ l := by
    by_cases hul : u = l
    · exact ⟨v, hv, fun h => huv (hul.trans h.symm)⟩
    · exact ⟨u, hu, hul⟩
  have h1 := hsign k j (Ne.symm hjk)
  have h2 := hsign l j (Ne.symm hjl)
  have hprod := mul_pos h1 h2
  rcases hf' k with h | h <;> rcases hf' l with h' | h' <;> rcases hf' j with h'' | h'' <;>
    rw [h, h'] <;> rw [h, h', h''] at hprod <;> nlinarith [sq_nonneg a]

end ScottishBook41.Fin
