/-
Copyright 2026 The Formal Conjectures Authors.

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
module

public import FormalConjecturesForMathlib.RingTheory.MvPolynomial.Bertini.AffinePencil
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
/-!
# Bertini-type theorem, step 6: the chart and the linear hyperplane step

Let `f` be monic in `y` over `K[x', x₂, x₃, x₁]` (variables indexed by `(κ ⊕ Unit) ⊕ Unit`; the
last one is `x₁`, the one before it is `x₃`, and `x₂` is a distinguished variable `a₀ : κ`). The
substitution `x₁ ↦ s₁ x₂`, `x₃ ↦ s₃ x₂` (`chartHom`) turns the pencil of linear hyperplanes
`x₁ + c x₃ = t₀ x₂` into the pencil of parallel hyperplanes `s₁ + c s₃ = t₀`. It preserves
irreducibility (`irreducible_map_chartRingHom`), and the affine pencil theorem gives a linear
hyperplane `x₁ = t₀ x₂ - c x₃` on which `f` stays irreducible (`exists_irreducible_hyperplane`).
-/

@[expose] public section

namespace Bertini

open Polynomial

variable {K : Type*} [Field K] {κ : Type*} (a₀ : κ)

/-- The chart `x₁ ↦ s₁ x₂`, `x₃ ↦ s₃ x₂`. -/
noncomputable def chartHom :
    MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K →ₐ[K] MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K :=
  MvPolynomial.aeval (Sum.elim
    (Sum.elim (fun i ↦ MvPolynomial.X (Sum.inl (Sum.inl i)))
      fun _ ↦ MvPolynomial.X (Sum.inl (Sum.inr ())) * MvPolynomial.X (Sum.inl (Sum.inl a₀)))
    fun _ ↦ MvPolynomial.X (Sum.inr ()) * MvPolynomial.X (Sum.inl (Sum.inl a₀)))

/-- The inverse of the chart, with values in the fraction field. -/
noncomputable def chartInv : MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K →ₐ[K]
    FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) :=
  MvPolynomial.aeval (Sum.elim
    (Sum.elim (fun i ↦ algebraMap _ _ (MvPolynomial.X (Sum.inl (Sum.inl i)) :
        MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K))
      fun _ ↦ algebraMap _ _ (MvPolynomial.X (Sum.inl (Sum.inr ())) :
          MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) /
        algebraMap _ _ (MvPolynomial.X (Sum.inl (Sum.inl a₀)) :
          MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K))
    fun _ ↦ algebraMap _ _ (MvPolynomial.X (Sum.inr ()) : MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) /
      algebraMap _ _ (MvPolynomial.X (Sum.inl (Sum.inl a₀)) : MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K))

theorem chartInv_comp_chartHom :
    (chartInv (K := K) a₀).comp (chartHom a₀) =
      IsScalarTower.toAlgHom K (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)
        (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)) := by
  have hx : algebraMap (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)
      (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K))
      (MvPolynomial.X (Sum.inl (Sum.inl a₀))) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero _)
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  rcases i with (i | u) | u
  · simp [chartHom, chartInv]
  · simp [chartHom, chartInv, div_mul_cancel₀ _ hx]
  · simp [chartHom, chartInv, div_mul_cancel₀ _ hx]

/-- The chart as a ring homomorphism. -/
noncomputable def chartRingHom : MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K →+* MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K :=
  (chartHom a₀).toRingHom

/-- The inverse of the chart as a ring homomorphism. -/
noncomputable def chartInvRingHom : MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K →+* FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) :=
  (chartInv a₀).toRingHom

theorem chartInvRingHom_comp_chartRingHom :
    (chartInvRingHom (K := K) a₀).comp (chartRingHom a₀) =
      algebraMap (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)) :=
  RingHom.ext fun p ↦ congrArg (fun φ : MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K →ₐ[K] FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) ↦ φ p)
    (chartInv_comp_chartHom a₀)

/-- The chart preserves irreducibility of monic polynomials. -/
theorem irreducible_map_chartRingHom (f : (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)[X]) (hm : f.Monic) (hf : Irreducible f) :
    Irreducible (f.map (chartRingHom a₀)) := by
  rw [(hm.map _).irreducible_iff_natDegree]
  refine ⟨fun h1 ↦ hf.not_isUnit ?_, fun A B hA hB hAB ↦ ?_⟩
  · have h2 := hm.natDegree_map (chartRingHom a₀)
    rw [h1, natDegree_one] at h2
    rw [hm.natDegree_eq_zero.mp h2.symm]
    exact isUnit_one
  · have hprod : A.map (chartInvRingHom (K := K) a₀) * B.map (chartInvRingHom (K := K) a₀) =
        f.map (algebraMap (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K))) := by
      rw [← Polynomial.map_mul, hAB, Polynomial.map_map, chartInvRingHom_comp_chartRingHom]
    rcases (irreducible_map_fractionRing hm hf).isUnit_or_isUnit hprod.symm with hu | hu
    · left
      rw [← hA.natDegree_map (chartInvRingHom (K := K) a₀)]
      exact natDegree_eq_zero_of_isUnit hu
    · right
      rw [← hB.natDegree_map (chartInvRingHom (K := K) a₀)]
      exact natDegree_eq_zero_of_isUnit hu

/-- Restriction to the linear hyperplane `x₁ = t₀ x₂ - c x₃`. -/
noncomputable def hyperHom (c t₀ : K) : MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K →+* MvPolynomial (κ ⊕ Unit) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim MvPolynomial.X fun _ ↦
      MvPolynomial.C t₀ * MvPolynomial.X (Sum.inl a₀) -
        MvPolynomial.C c * MvPolynomial.X (Sum.inr ()))

/-- The chart `x₃ ↦ s₃ x₂` on the hyperplane. -/
noncomputable def chartRingHom' : MvPolynomial (κ ⊕ Unit) K →+* MvPolynomial (κ ⊕ Unit) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim (fun i ↦ MvPolynomial.X (Sum.inl i))
      fun _ ↦ MvPolynomial.X (Sum.inr ()) * MvPolynomial.X (Sum.inl a₀))

/-- The fibre of the affine pencil in the chart is the chart of the linear hyperplane section. -/
theorem substHom_comp_chartRingHom (c t₀ : K) :
    (substHom (κ := κ) (RingHom.id K) t₀ c).comp (chartRingHom a₀) =
      (chartRingHom' a₀).comp (hyperHom a₀ c t₀) := by
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
  · simp [chartRingHom, chartHom, hyperHom, chartRingHom']
  · rcases i with (i | u) | u
    · simp [chartRingHom, chartHom, hyperHom, chartRingHom']
    · simp [chartRingHom, chartHom, hyperHom, chartRingHom']
    · simp [chartRingHom, chartHom, hyperHom, chartRingHom']
      ring

/-- **The linear hyperplane step.** Let `K` be algebraically closed of characteristic zero and let
`f` be monic in `y` over `K[x', x₂, x₃, x₁]` and irreducible. Then for suitable `c`, `t₀` (which can
be taken in any given infinite sets) the restriction of `f` to the linear hyperplane
`x₁ = t₀ x₂ - c x₃` is irreducible. -/
theorem exists_irreducible_hyperplane [IsAlgClosed K] [CharZero K] [Finite κ]
    (f : (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)[X]) (hm : f.Monic) (hf : Irreducible f) (S₁ S₂ : Set K) (hS₁ : S₁.Infinite)
    (hS₂ : S₂.Infinite) :
    ∃ c ∈ S₁, ∃ t₀ ∈ S₂, Irreducible (f.map (hyperHom a₀ c t₀)) := by
  have hpencil := affine_pencil (f.map (chartRingHom a₀)) (hm.map _)
    (irreducible_map_chartRingHom a₀ f hm hf)
  obtain ⟨c, hcS, hc⟩ := (hS₁.sdiff hpencil).nonempty
  have hfin : {t₀ : K | ¬ Irreducible ((f.map (chartRingHom a₀)).map
      (substHom (RingHom.id K) t₀ c))}.Finite := not_not.mp hc
  obtain ⟨t₀, htS, ht⟩ := (hS₂.sdiff hfin).nonempty
  have hirr : Irreducible ((f.map (chartRingHom a₀)).map (substHom (RingHom.id K) t₀ c)) :=
    not_not.mp ht
  rw [Polynomial.map_map, substHom_comp_chartRingHom, ← Polynomial.map_map] at hirr
  exact ⟨c, hcS, t₀, htS, (hm.map _).irreducible_of_irreducible_map _ _ hirr⟩

/-- **The linear hyperplane step, cofinite form.** For all but finitely many `c`, the restriction
of `f` to the linear hyperplane `x₁ = t₀ x₂ - c x₃` is irreducible for all but finitely many
`t₀`. -/
theorem finite_bad_hyperplane [IsAlgClosed K] [CharZero K] [Finite κ]
    (f : (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)[X]) (hm : f.Monic) (hf : Irreducible f) :
    {c : K | ¬ {t₀ : K | ¬ Irreducible (f.map (hyperHom a₀ c t₀))}.Finite}.Finite := by
  have hpencil := affine_pencil (f.map (chartRingHom a₀)) (hm.map _)
    (irreducible_map_chartRingHom a₀ f hm hf)
  refine hpencil.subset fun c hc hfin ↦ hc (hfin.subset fun t₀ ht hirr ↦ ht ?_)
  rw [Polynomial.map_map, substHom_comp_chartRingHom, ← Polynomial.map_map] at hirr
  exact (hm.map _).irreducible_of_irreducible_map _ _ hirr

end Bertini
