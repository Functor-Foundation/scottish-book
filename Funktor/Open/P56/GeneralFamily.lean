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
import Funktor.Open.P56.General
import Funktor.Open.P56.CounterFamily

/-!
# Scottish Book Problem 56: a coloured family of functionals

If the space `E` has at most continuum many elements and a Hamel basis `b` with at least
continuum many elements, there are a colouring `col` of the index set and a family `Λ` satisfying
`HypU3` and `HypS` (`exists_family3`). The index set is identified with `(ℝ × ℝ) × Fin 3`; the
first coordinate codes a pair (independent sequence, targets), the last one is the colour.
-/

namespace Funktor.Open.P56

open Cardinal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type}
  (b : Module.Basis ι ℝ E)

theorem exists_family3 (hE : #E ≤ 𝔠) (hι : 𝔠 ≤ #ι) :
    ∃ (col : ι → Fin 3) (Λ : ι → E →ₗ[ℝ] ℝ), HypU3 col Λ ∧ HypS b Λ := by
  classical
  have hι' : #ι = 𝔠 := le_antisymm ((mk_le_of_injective b.injective).trans hE) hι
  obtain ⟨e⟩ : Nonempty (ι ≃ (ℝ × ℝ) × Fin 3) := by
    apply Cardinal.eq.mp
    rw [hι', mk_prod, mk_prod, lift_id, lift_id, lift_id, mk_real, mk_fin, continuum_mul_self]
    exact (mul_eq_left aleph0_le_continuum (nat_lt_continuum 3).le (by norm_num)).symm
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp (mk_pairs_le hE)
  choose Λf hΛ1 hΛ2 using fun p : Pairs E ↦ exists_functional b p.1.1 p.1.2 p.2
  refine ⟨fun h ↦ (e h).2,
    fun h ↦ if hx : ∃ p : Pairs E, j p = (e h).1.1 then Λf hx.choose else 0, ?_, ?_⟩
  · intro a ha t T hT k
    obtain ⟨s, hs⟩ : ∃ s : ℝ, e.symm ((j (⟨a, ha⟩, t), s), k) ∉ T := by
      by_contra hcon
      push Not at hcon
      have hinj : Function.Injective fun s : ℝ ↦ e.symm ((j (⟨a, ha⟩, t), s), k) :=
        fun s s' h ↦ by simpa using e.symm.injective h
      have hc := hT.preimage_of_injOn (f := fun s : ℝ ↦ e.symm ((j (⟨a, ha⟩, t), s), k))
        hinj.injOn
      have huniv : (fun s : ℝ ↦ e.symm ((j (⟨a, ha⟩, t), s), k)) ⁻¹' T = Set.univ :=
        Set.eq_univ_of_forall hcon
      rw [huniv] at hc
      exact Cardinal.not_countable_real hc
    refine ⟨_, hs, by simp, fun n ↦ ?_⟩
    have hx : ∃ p : Pairs E, j p = (e (e.symm ((j (⟨a, ha⟩, t), s), k))).1.1 :=
      ⟨(⟨a, ha⟩, t), by simp⟩
    have hp : hx.choose = (⟨a, ha⟩, t) := j.injective (hx.choose_spec.trans (by simp))
    simp only [dif_pos hx]
    rw [hp]
    exact hΛ1 _ n
  · intro h
    dsimp only
    split_ifs with hx
    · exact hΛ2 _
    · simp

end Funktor.Open.P56
