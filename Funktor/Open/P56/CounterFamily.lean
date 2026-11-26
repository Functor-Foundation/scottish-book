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
import Funktor.Open.P56.CounterMain
import Mathlib.Analysis.Real.Cardinality

/-!
# Scottish Book Problem 56: a family of functionals with `(U)` and `(S)`

If the space `G` has at most continuum many elements and a Hamel basis `b` with at least continuum
many elements, there is a family `Λ` satisfying the hypotheses `(U)` and `(S)`.

The pairs (linearly independent sequence, sequence of targets) are injected into `ℝ`, and the
index set is identified with `ℝ × ℝ`; the index `h` carries the functional of the pair coded by
its first coordinate, so every pair is carried by uncountably many indices.
-/

namespace Funktor.Open.P56

open Cardinal

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type}
  (b : Module.Basis ι ℝ G)

/-- Two functionals that agree on the basis vectors in the support of `x` agree at `x`. -/
theorem eq_of_basis_support (L₁ L₂ : G →ₗ[ℝ] ℝ) (x : G)
    (h : ∀ h' ∈ (b.repr x).support, L₁ (b h') = L₂ (b h')) : L₁ x = L₂ x := by
  have hx := b.linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hx
  rw [← hx, map_sum, map_sum]
  exact Finset.sum_congr rfl fun h' hh' ↦ by rw [map_smul, map_smul, h h' hh']

/-- A functional with prescribed values on a linearly independent sequence that vanishes on all
but countably many basis vectors. -/
theorem exists_functional (a : ℕ → G) (ha : LinearIndependent ℝ a) (t : ℕ → ℝ) :
    ∃ L : G →ₗ[ℝ] ℝ, (∀ n, L (a n) = t n) ∧ {h' | L (b h') ≠ 0}.Countable := by
  classical
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Finsupp.linearCombination ℝ t).comp ha.repr)
  have hφa : ∀ n, φ (a n) = t n := by
    intro n
    have h1 := LinearMap.congr_fun hφ ⟨a n, Submodule.subset_span (Set.mem_range_self n)⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
    rw [h1, ha.repr_eq_single n _ rfl]
    simp
  have hS : (⋃ n, ((b.repr (a n)).support : Set ι)).Countable :=
    Set.countable_iUnion fun n ↦ Finset.countable_toSet _
  refine ⟨b.constr ℝ fun h' ↦ if h' ∈ ⋃ n, ((b.repr (a n)).support : Set ι) then φ (b h') else 0,
    fun n ↦ ?_, hS.mono fun h' hh' ↦ ?_⟩
  · rw [← hφa n]
    refine eq_of_basis_support b _ _ _ fun h' hh' ↦ ?_
    rw [Module.Basis.constr_basis, if_pos (Set.mem_iUnion.mpr ⟨n, hh'⟩)]
  · by_contra hn
    exact hh' (by rw [Module.Basis.constr_basis, if_neg hn])

/-- Pairs (linearly independent sequence, sequence of targets). -/
abbrev Pairs (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] : Type :=
  {a : ℕ → G // LinearIndependent ℝ a} × (ℕ → ℝ)

theorem mk_pairs_le (hG : #G ≤ 𝔠) : #(Pairs G) ≤ #ℝ := by
  have h1 : #(Pairs G) ≤ #((ℕ → G) × (ℕ → ℝ)) :=
    mk_le_of_injective (f := fun p : Pairs G ↦ ((p.1 : ℕ → G), p.2)) (by
      rintro ⟨⟨a, ha⟩, t⟩ ⟨⟨a', ha'⟩, t'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)
  refine h1.trans ?_
  rw [mk_prod, lift_id, lift_id, ← power_def, ← power_def, mk_real, mk_nat, continuum_power_aleph0]
  calc #G ^ ℵ₀ * 𝔠 ≤ 𝔠 ^ ℵ₀ * 𝔠 := mul_le_mul' (power_le_power_right hG) le_rfl
    _ = 𝔠 := by rw [continuum_power_aleph0, continuum_mul_self]

theorem exists_family (hG : #G ≤ 𝔠) (hι : 𝔠 ≤ #ι) :
    ∃ Λ : ι → G →ₗ[ℝ] ℝ, HypU Λ ∧ HypS b Λ := by
  classical
  have hι' : #ι = 𝔠 := le_antisymm ((mk_le_of_injective b.injective).trans hG) hι
  obtain ⟨e⟩ : Nonempty (ι ≃ ℝ × ℝ) := by
    apply Cardinal.eq.mp
    rw [hι', mk_prod, lift_id, mk_real, continuum_mul_self]
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp (mk_pairs_le hG)
  choose Λf hΛ1 hΛ2 using fun p : Pairs G ↦ exists_functional b p.1.1 p.1.2 p.2
  refine ⟨fun h ↦ if hx : ∃ p : Pairs G, j p = (e h).1 then Λf hx.choose else 0, ?_, ?_⟩
  · intro a ha t T hT
    obtain ⟨s, hs⟩ : ∃ s : ℝ, e.symm (j (⟨a, ha⟩, t), s) ∉ T := by
      by_contra hcon
      push Not at hcon
      have hinj : Function.Injective fun s : ℝ ↦ e.symm (j (⟨a, ha⟩, t), s) := fun s s' h ↦ by
        simpa using e.symm.injective h
      have hc := hT.preimage_of_injOn (f := fun s : ℝ ↦ e.symm (j (⟨a, ha⟩, t), s)) hinj.injOn
      have huniv : (fun s : ℝ ↦ e.symm (j (⟨a, ha⟩, t), s)) ⁻¹' T = Set.univ :=
        Set.eq_univ_of_forall hcon
      rw [huniv] at hc
      exact Cardinal.not_countable_real hc
    refine ⟨_, hs, fun n ↦ ?_⟩
    have hx : ∃ p : Pairs G, j p = (e (e.symm (j (⟨a, ha⟩, t), s))).1 :=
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
