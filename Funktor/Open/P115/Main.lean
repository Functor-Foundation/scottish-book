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
import FormalConjectures.ScottishBook.«115»

/-!
# Scottish Book Problem 115, second question: the forward-orbit reading

Ulam asks for a homeomorphism of `ℝⁿ` such that the sequence `hᵏ(p)` is dense for every point `p`
except one. If the sequence is read as the positive semiorbit `k = 0, 1, 2, …` (this is how
`ScottishBook115.DenseOrbit` is defined), the answer is negative in every dimension `n ≥ 1`.
This is a known result, not a new one: a locally compact non-compact space has no homeomorphism
all of whose positive semiorbits are dense (W. H. Gottschalk, *Orbit-closure decompositions and
almost periodic properties*, Bull. Amer. Math. Soc. 50 (1944), 915–919, Theorem B), and see
Y. N. Dowker, Ann. of Math. (2) 58 (1953), 123–133; both are quoted in the commentary to the
problem in R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 207–208.
The question that is open for `n ≥ 3` according to that commentary concerns full orbits
(`k ∈ ℤ`); it is not addressed here.

The argument (written without consulting the proofs in the papers above): if every point of a
compact set `K` returns to the interior of `K`, the return time is bounded on `K`, so finitely
many images of `K` form a compact forward invariant set; a dense positive semiorbit starting in
`K` would make the whole space compact.

* `exists_isCompact_mapsTo`: the compact forward invariant set.
* `not_forward`: no homeomorphism of `ℝⁿ`, `n ≥ 1`, has all positive semiorbits dense except
  for one point.
* `not_parts_ii`: the statement `scottish_book_115.parts.ii` (the negative answer with positive
  semiorbits).
* `plane`: the statement `scottish_book_115.variants.plane`, without the theorem of Le Calvez and
  Yoccoz (which is needed only for full orbits).
-/

open Set Function Metric

namespace Funktor.Open.P115

open ScottishBook115

/-- If every point of a compact set `K` returns to the interior of `K` at some positive time under
a continuous map `f`, then `K` lies in a compact forward invariant set. -/
theorem exists_isCompact_mapsTo {X : Type*} [TopologicalSpace X] (f : X → X) (hf : Continuous f)
    (K : Set X) (hK : IsCompact K) (hret : ∀ x ∈ K, ∃ k, 1 ≤ k ∧ f^[k] x ∈ interior K) :
    ∃ L, IsCompact L ∧ K ⊆ L ∧ MapsTo f L L := by
  have hcov : K ⊆ ⋃ k : {k : ℕ // 1 ≤ k}, (f^[k.1]) ⁻¹' interior K := by
    intro x hx
    obtain ⟨k, hk, hkx⟩ := hret x hx
    exact mem_iUnion.2 ⟨⟨k, hk⟩, hkx⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun k : {k : ℕ // 1 ≤ k} ↦ (f^[k.1]) ⁻¹' interior K)
    (fun k ↦ isOpen_interior.preimage (hf.iterate k.1)) hcov
  set N := t.sup (fun k ↦ k.1) with hN
  refine ⟨⋃ j ∈ Finset.range (N + 1), f^[j] '' K, ?_, ?_, ?_⟩
  · exact (Finset.range (N + 1)).isCompact_biUnion fun j _ ↦ hK.image (hf.iterate j)
  · intro x hx
    exact mem_biUnion (Finset.mem_range.2 (Nat.succ_pos N)) ⟨x, hx, rfl⟩
  · rintro y hy
    obtain ⟨j, hj, x, hx, rfl⟩ := mem_iUnion₂.1 hy
    have hj' : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rcases hj'.lt_or_eq with hlt | rfl
    · refine mem_biUnion (Finset.mem_range.2 (Nat.succ_lt_succ hlt)) ⟨x, hx, ?_⟩
      exact iterate_succ_apply' f j x
    · obtain ⟨k, hkt, hkx⟩ := mem_iUnion₂.1 (ht hx)
      have hkN : k.1 ≤ N := Finset.le_sup (f := fun k : {k : ℕ // 1 ≤ k} ↦ k.1) hkt
      have hk1 : 1 ≤ k.1 := k.2
      refine mem_iUnion₂.2 ⟨N + 1 - k.1, Finset.mem_range.2 (by omega),
        f^[k.1] x, interior_subset hkx, ?_⟩
      rw [← iterate_add_apply, ← iterate_succ_apply' f]
      congr 2
      omega

/-- The forward-orbit form of 115 (ii) fails in every dimension `n ≥ 1`. -/
theorem not_forward (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ (h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
      (q : EuclideanSpace ℝ (Fin n)), ∀ p ≠ q, DenseOrbit h p := by
  rintro ⟨h, q, hq⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  obtain ⟨c, hc⟩ := exists_ne q
  have hr : 0 < dist c q / 2 := half_pos (dist_pos.2 hc)
  have hqK : ∀ x ∈ closedBall c (dist c q / 2), x ≠ q := by
    rintro x hx rfl
    rw [mem_closedBall, dist_comm] at hx
    linarith
  have hret : ∀ x ∈ closedBall c (dist c q / 2),
      ∃ k, 1 ≤ k ∧ (⇑h)^[k] x ∈ interior (closedBall c (dist c q / 2)) := by
    intro x hx
    have hd : Dense (Set.range (fun k : ℕ ↦ (⇑h)^[k] x) \ {x}) := (hq x (hqK x hx)).sdiff_singleton x
    obtain ⟨y, ⟨⟨k, rfl⟩, hne⟩, hy⟩ := hd.exists_mem_open isOpen_ball ⟨c, mem_ball_self hr⟩
    refine ⟨k, ?_, ball_subset_interior_closedBall hy⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd rfl hne
    · exact hk
  obtain ⟨L, hL, hKL, hinv⟩ := exists_isCompact_mapsTo h h.continuous _ (isCompact_closedBall c _) hret
  have hcL : ∀ k : ℕ, (⇑h)^[k] c ∈ L := fun k ↦ hinv.iterate k (hKL (mem_closedBall_self hr.le))
  have hc' : DenseOrbit h c := hq c hc
  have hLuniv : L = univ := by
    apply eq_univ_of_univ_subset
    rw [← hc'.closure_eq]
    exact closure_minimal (range_subset_iff.2 hcL) hL.isClosed
  exact noncompact_univ (EuclideanSpace ℝ (Fin n)) (hLuniv ▸ hL)

/-- In particular the statement `scottish_book_115.parts.ii` (the negative answer with positive
semiorbits; recorded as an open question with a positive answer until 2026-11-19). -/
theorem not_parts_ii (n : ℕ) (hn : 3 ≤ n) : type_of% (scottish_book_115.parts.ii n hn) :=
  not_forward n (by omega)

/-- The plane variant holds for the same elementary reason, without Le Calvez-Yoccoz. -/
theorem plane : type_of% scottish_book_115.variants.plane :=
  not_forward 2 (by norm_num)

end Funktor.Open.P115
