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
import FormalConjectures.ScottishBook.«147»

/-!
# Scottish Book entry 147: the billiard theorem

Proofs of `ScottishBook147.scottish_book_147` and its variants. Write `a / b = r / s` in lowest
terms and let `t = s a = r b`. At time `t` the unfolded coordinates are `s a` and `r b`, i.e. `0` or
`a` according to the parity of `s`, and `0` or `b` according to the parity of `r`; `r` and `s` are
not both even, so the ball is at a corner other than `(0, 0)`. The ball is at a wall of each pair
only at integer multiples of the side, so at a corner at time `u = k a = m b > 0` we get
`a / b = m / k`: hence `s ∣ k` and `u ≥ t` (`variants.first_corner`), and the ratio is rational
(`variants.irrational`).
-/

open ScottishBook147

namespace Funktor.ScottishBook147

lemma tri_nat_mul {c : ℝ} (hc : 0 < c) (k : ℕ) : tri c (k * c) = if Even k then 0 else c := by
  unfold tri
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hk : Even (j + j) := ⟨j, rfl⟩
    rw [if_pos hk]
    have : ((j + j : ℕ) : ℝ) * c / (2 * c) = (j : ℝ) := by
      push_cast
      field_simp
      ring
    rw [this, round_natCast]
    push_cast
    simp only [abs_eq_zero]
    ring
  · have hk : ¬ Even (2 * j + 1) := Nat.not_even_iff_odd.2 ⟨j, rfl⟩
    rw [if_neg hk]
    have h1 : ((2 * j + 1 : ℕ) : ℝ) * c / (2 * c) = (j : ℝ) + 1 / 2 := by
      push_cast
      field_simp
    have h2 : round ((j : ℝ) + 1 / 2) = (j : ℤ) + 1 := by
      rw [round_eq, show (j : ℝ) + 1 / 2 + 1 / 2 = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
        Int.floor_natCast]
      push_cast
      ring
    rw [h1, h2]
    push_cast
    rw [show (2 * (j : ℝ) + 1) * c - 2 * c * ((j : ℝ) + 1) = -c by ring, abs_neg, abs_of_pos hc]

/-- The unfolded coordinate is at a wall only at integer multiples of the side. -/
lemma exists_int_of_tri {c t : ℝ} (h : tri c t = 0 ∨ tri c t = c) : ∃ k : ℤ, t = k * c := by
  unfold tri at h
  set n := round (t / (2 * c))
  rcases h with h | h
  · refine ⟨2 * n, ?_⟩
    have := abs_eq_zero.1 h
    push_cast
    linear_combination this
  · rcases (abs_eq (h ▸ abs_nonneg _)).1 h with h' | h'
    · exact ⟨2 * n + 1, by push_cast; linear_combination h'⟩
    · exact ⟨2 * n - 1, by push_cast; linear_combination h'⟩

/-- At a corner both coordinates are at walls. -/
lemma tri_walls {a b t : ℝ}
    (hmem : (tri a t, tri b t) ∈ ({(0, 0), (a, 0), (0, b), (a, b)} : Set (ℝ × ℝ))) :
    (tri a t = 0 ∨ tri a t = a) ∧ (tri b t = 0 ∨ tri b t = b) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']

/-- With `a / b = q`, at time `a * q.den` the ball is at a corner other than `(0, 0)`. -/
lemma corner_at {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {q : ℚ} (hq : (q : ℝ) = a / b) :
    (tri a (a * q.den), tri b (a * q.den)) ∈ ({(a, 0), (0, b), (a, b)} : Set (ℝ × ℝ)) := by
  have hqpos : (0 : ℝ) < q := by rw [hq]; positivity
  have hnum : 0 < q.num := Rat.num_pos.2 (by exact_mod_cast hqpos)
  set r : ℕ := q.num.natAbs
  set s : ℕ := q.den
  have hr : (r : ℝ) = q.num := by
    simp only [r]
    rw [Nat.cast_natAbs, abs_of_pos (by exact_mod_cast hnum)]
  have hqrs : (q : ℝ) = r / s := by rw [hr]; exact_mod_cast (Rat.num_div_den q).symm
  have hcop : Nat.Coprime r s := q.reduced
  have hab : a * s = b * r := by
    rw [hq] at hqrs
    have hs' : (s : ℝ) ≠ 0 := by positivity
    field_simp at hqrs
    linarith
  have e1 : tri a (a * s) = if Even s then 0 else a := by rw [mul_comm]; exact tri_nat_mul ha s
  have e2 : tri b (a * s) = if Even r then 0 else b := by rw [hab, mul_comm]; exact tri_nat_mul hb r
  rw [e1, e2]
  by_cases hse : Even s <;> by_cases hre : Even r <;> simp only [hse, hre, if_true, if_false]
  · exact (Nat.not_coprime_of_dvd_of_dvd one_lt_two (even_iff_two_dvd.1 hre)
      (even_iff_two_dvd.1 hse) hcop).elim
  all_goals simp

/-- With `a / b = q`, no corner is reached at a positive time before `a * q.den`. -/
lemma not_corner_of_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {q : ℚ} (hq : (q : ℝ) = a / b)
    {u : ℝ} (hu : 0 < u) (hut : u < a * q.den) :
    (tri a u, tri b u) ∉ ({(0, 0), (a, 0), (0, b), (a, b)} : Set (ℝ × ℝ)) := by
  intro hmem
  obtain ⟨hA, hB⟩ := tri_walls hmem
  obtain ⟨k, rfl⟩ := exists_int_of_tri hA
  obtain ⟨m, hm⟩ := exists_int_of_tri hB
  have hk : 0 < k := by exact_mod_cast pos_of_mul_pos_left hu ha.le
  have hk' : (k : ℝ) < q.den := lt_of_mul_lt_mul_left (by linarith) ha.le
  have hqmk : (q : ℝ) = m / k := by
    rw [hq, div_eq_div_iff hb.ne' (by positivity)]
    linarith
  have hqmk' : q = (m / k : ℚ) := by exact_mod_cast hqmk
  have hd : (q.den : ℤ) ∣ k := by
    rw [hqmk']
    have := Rat.den_dvd m k
    rw [Rat.divInt_eq_div] at this
    exact_mod_cast this
  have : (q.den : ℝ) ≤ k := by exact_mod_cast Int.le_of_dvd hk hd
  linarith

theorem scottish_book_147_variants_first_corner :
    type_of% ScottishBook147.scottish_book_147.variants.first_corner := by
  rintro a b ha hb ⟨q, hq⟩
  exact ⟨a * q.den, by positivity, corner_at ha hb hq,
    fun u hu ↦ not_corner_of_lt ha hb hq hu.1 hu.2⟩

/-- Scottish Book entry 147 (Auerbach, Mazur). -/
theorem scottish_book_147 : type_of% ScottishBook147.scottish_book_147 := by
  intro a b ha hb hrat
  obtain ⟨t, ht, hc, -⟩ := scottish_book_147_variants_first_corner a b ha hb hrat
  exact ⟨t, ht, hc⟩

/-- The converse of entry 147: with an irrational ratio the ball never reaches a corner. -/
theorem scottish_book_147_variants_irrational :
    type_of% ScottishBook147.scottish_book_147.variants.irrational := by
  intro a b _ hb hirr t ht hmem
  obtain ⟨hA, hB⟩ := tri_walls hmem
  obtain ⟨k, hk⟩ := exists_int_of_tri hA
  obtain ⟨m, hm⟩ := exists_int_of_tri hB
  have hk0 : (k : ℝ) ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hk
    linarith
  refine hirr ⟨(m / k : ℚ), ?_⟩
  push_cast
  rw [div_eq_div_iff hk0 hb.ne']
  linear_combination hk - hm

end Funktor.ScottishBook147
