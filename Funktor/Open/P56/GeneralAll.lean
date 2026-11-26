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
import Funktor.Open.P56.GeneralMain
import Funktor.Open.P56.CardBanach

/-!
# Scottish Book Problem 56: counterexamples in every infinite-dimensional Banach space

* `exists_family3'`: the coloured family of functionals exists whenever the space has as many
  sequences as points and the Hamel basis has at least continuum many elements.
* `banach_counterexample`: every infinite-dimensional Banach space carries a discontinuous
  functional of degree `2` without a blow-up sequence.
* `iff_finite_dimensional`: the strong question of Problem 56 has a positive answer in a Banach
  space exactly when the space is finite-dimensional.
-/

namespace Funktor.Open.P56

open ScottishBook56 Cardinal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type}
  (b : Module.Basis ι ℝ E)

theorem exists_family3' (hseq : #(ℕ → E) ≤ #E) (hι : 𝔠 ≤ #ι) :
    ∃ (col : ι → Fin 3) (Λ : ι → E →ₗ[ℝ] ℝ), HypU3 col Λ ∧ HypS b Λ := by
  classical
  have hinf : ℵ₀ ≤ #ι := aleph0_le_continuum.trans hι
  have : Infinite ι := Cardinal.infinite_iff.mpr hinf
  have hE : #E = #ι := by
    rw [Cardinal.mk_congr b.repr.toEquiv, mk_finsupp_of_infinite, mk_real, max_eq_left hι]
  obtain ⟨e⟩ : Nonempty (ι ≃ (ι × ℝ) × Fin 3) := by
    apply Cardinal.eq.mp
    have h3 : #ι * 𝔠 = #ι :=
      mul_eq_left hinf hι (ne_of_gt (aleph0_pos.trans_le aleph0_le_continuum))
    have h4 : #ι * ((3 : ℕ) : Cardinal) = #ι :=
      mul_eq_left hinf ((nat_lt_continuum 3).le.trans hι) (by norm_num)
    simp only [mk_prod, mk_real, mk_fin, lift_id]
    rw [h3, h4]
  have hP : #(Pairs E) ≤ #ι := by
    have h1 : #(Pairs E) ≤ #((ℕ → E) × (ℕ → ℝ)) :=
      mk_le_of_injective (f := fun p : Pairs E ↦ ((p.1 : ℕ → E), p.2)) (by
        rintro ⟨⟨a, ha⟩, t⟩ ⟨⟨a', ha'⟩, t'⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    refine h1.trans ?_
    rw [mk_prod, lift_id, lift_id, ← power_def ℝ ℕ, mk_real, mk_nat, continuum_power_aleph0]
    calc #(ℕ → E) * 𝔠 ≤ #ι * 𝔠 := mul_le_mul' (hseq.trans hE.le) le_rfl
      _ = #ι := mul_eq_left hinf hι (ne_of_gt (aleph0_pos.trans_le aleph0_le_continuum))
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp hP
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

theorem banach_counterexample :
    type_of% scottish_book_56.variants.infinite_dimensional_banach := by
  intro E _ _ _ hE
  have hι : 𝔠 ≤ #(Module.Basis.ofVectorSpaceIndex ℝ E) := by
    rw [(Module.Basis.ofVectorSpace ℝ E).mk_eq_rank'']
    exact continuum_le_rank_of_not_finiteDimensional hE
  obtain ⟨col, Λ, hU, hS⟩ := exists_family3' (Module.Basis.ofVectorSpace ℝ E) mk_seq_le hι
  have : Infinite (Module.Basis.ofVectorSpaceIndex ℝ E) :=
    Cardinal.infinite_iff.mpr (aleph0_le_continuum.trans hι)
  exact ⟨cycG _ col Λ, isOfDegree_cycG _ col Λ, cycG_not_continuous hU, cycG_not_blowUp hU hS⟩

theorem iff_finite_dimensional :
    type_of% scottish_book_56.variants.iff_finite_dimensional := by
  intro E _ _ _
  constructor
  · intro h
    by_contra hE
    obtain ⟨F, hd, hc, hb⟩ := banach_counterexample E hE
    exact hb (h 2 F hd hc)
  · intro hfd m F hF hc
    exact finite_dimensional_all E m F hF hc

end Funktor.Open.P56
