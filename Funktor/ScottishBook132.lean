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
import FormalConjectures.ScottishBook.«132»
import FormalConjecturesForMathlib.MeasureTheory.MeasurableSpace.Find
import FormalConjecturesForMathlib.SetTheory.Cardinal.AlephOneToType

/-!
# Scottish Book Problem 132: a Borel universal function under CH

Proof of `ScottishBook132.scottish_book_132` (Sierpiński's theorem; our own write-up of
a direct coding argument). Under the continuum hypothesis `ℝ` carries a well-order `≼` all of whose
initial segments are countable. Fix a Borel isomorphism `dec : ℝ ≃ᵐ (ℕ → ℝ)`. Given `f`, the code
`φ x` of a real `x` lists `x` itself and, for an enumeration `e x` of `{y | y ≼ x}`, the triples
`(e x n, f x (e x n), f (e x n) x)`. The Borel function `decode` reads two codes, looks for the
name of the second real in the list of the first (and otherwise the other way round), and returns
the stored value; for `y ≼ x` the first search succeeds with `f x y`, otherwise `x ≺ y` and the
second one does. Reading the value at the first index of a match is a Borel function
(`measurable_dite_find`).
-/

open Cardinal Set

namespace Funktor.ScottishBook132

open Classical in
/-- The decoder: look for the second name in the list of the first, then the other way round. -/
noncomputable def decode (z : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ :=
  if h : ∃ n, z.1 (3 * n + 1) = z.2 0 then z.1 (3 * Nat.find h + 2)
  else if h' : ∃ n, z.2 (3 * n + 1) = z.1 0 then z.2 (3 * Nat.find h' + 3) else 0

/-- The decoder is Borel. -/
lemma measurable_decode : Measurable decode := by
  unfold decode
  exact measurable_dite_find (p := fun n (z : (ℕ → ℝ) × (ℕ → ℝ)) ↦ z.1 (3 * n + 1) = z.2 0)
    (g := fun n z ↦ z.1 (3 * n + 2)) (fun _ ↦ measurableSet_eq_fun (by fun_prop) (by fun_prop))
    (fun _ ↦ by fun_prop)
    (measurable_dite_find (p := fun n (z : (ℕ → ℝ) × (ℕ → ℝ)) ↦ z.2 (3 * n + 1) = z.1 0)
      (g := fun n z ↦ z.2 (3 * n + 3)) (fun _ ↦ measurableSet_eq_fun (by fun_prop) (by fun_prop))
      (fun _ ↦ by fun_prop) measurable_const)

/-- **Main statement** (Sierpiński): under the continuum hypothesis a Borel universal function
exists. -/
theorem scottish_book_132 : type_of% _root_.ScottishBook132.scottish_book_132 := by
  intro hCH
  obtain ⟨ψ⟩ := Cardinal.eq.1 (show #ℝ = #(ℵ_ 1).ord.ToType by rw [mk_ord_toType, hCH, mk_real])
  have hcount (t : ℝ) : {s : ℝ | ψ s ≤ ψ t}.Countable :=
    (countable_Iic_ord_aleph_one _).preimage ψ.injective
  set dec : ℝ ≃ᵐ (ℕ → ℝ) := PolishSpace.measurableEquivOfNotCountable not_countable
    fun _ ↦ not_countable (α := ℝ) (Function.const_injective (α := ℕ)).countable
  refine ⟨fun u v ↦ decode (dec u, dec v),
    measurable_decode.comp (dec.measurable.prodMap dec.measurable), fun f ↦ ?_⟩
  choose e he using fun x : ℝ ↦ (hcount x).exists_eq_range ⟨x, show ψ x ≤ ψ x from le_rfl⟩
  set sq : ℝ → ℕ → ℝ := fun x i ↦ if i = 0 then x else if (i - 1) % 3 = 0 then e x ((i - 1) / 3)
    else if (i - 1) % 3 = 1 then f x (e x ((i - 1) / 3)) else f (e x ((i - 1) / 3)) x
  have s0 (x) : sq x 0 = x := by simp [sq]
  have s1 (x n) : sq x (3 * n + 1) = e x n := by simp [sq]
  have s2 (x n) : sq x (3 * n + 2) = f x (e x n) := by
    simp [sq, show (3 * n + 1) / 3 = n by omega, show (3 * n + 1) % 3 = 1 by omega]
  have s3 (x n) : sq x (3 * n + 3) = f (e x n) x := by
    simp [sq, show (3 * n + 2) / 3 = n by omega, show (3 * n + 2) % 3 = 2 by omega]
  refine ⟨fun x ↦ dec.symm (sq x), fun x y ↦ ?_⟩
  simp only [MeasurableEquiv.apply_symm_apply]
  unfold decode
  by_cases hxy : ψ y ≤ ψ x
  · obtain ⟨n, hn⟩ : y ∈ range (e x) := he x ▸ hxy
    have hm : ∃ n, sq x (3 * n + 1) = sq y 0 := ⟨n, by rw [s1, s0, hn]⟩
    rw [dif_pos hm]
    dsimp only
    rw [s2, ← s1, Nat.find_spec hm, s0]
  · have hm : ¬ ∃ n, sq x (3 * n + 1) = sq y 0 := by
      rintro ⟨n, hn⟩
      rw [s1, s0] at hn
      exact hxy (hn ▸ (he x).ge (mem_range_self n))
    obtain ⟨n, hn⟩ : x ∈ range (e y) := he y ▸ (not_le.1 hxy).le
    have hm' : ∃ n, sq y (3 * n + 1) = sq x 0 := ⟨n, by rw [s1, s0, hn]⟩
    rw [dif_neg hm, dif_pos hm']
    dsimp only
    rw [s3, ← s1, Nat.find_spec hm', s0]

example : type_of% scottish_book_132 = type_of% _root_.ScottishBook132.scottish_book_132 := rfl

end Funktor.ScottishBook132
