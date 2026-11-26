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

public import FormalConjecturesForMathlib.RingTheory.MvPolynomial.Bertini.Transcendental
public import Mathlib.Algebra.CharP.IntermediateField
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
/-!
# Bertini-type theorem, step 2: Zariski's lemma

Lemma Z of the Bertini argument. Let `K` be an algebraically closed field of
characteristic zero, `M` a field extension, and `s₁, s₂, z` an algebraically independent family
such that `M` is finite over `Q = K(s₁, s₂, z)`. Then for all but finitely many `c ∈ K` the field
`K(s₁ + c s₂)` is algebraically closed in `M` (`finite_bad`).

Proof: `M / Q` has finitely many intermediate fields. If `N_c` denotes the algebraic closure of
`K(s₁ + c s₂)` in `M`, then infinitely many bad `c` give `c ≠ c'` with `Q N_c = Q N_c'`. Then
`N_c' ⊆ N_c(s₁ + c' s₂, z)`, and by the descent lemmas of `Transcendental.lean` every element of
`N_c'` lies in `K(s₁ + c' s₂)`.
-/

@[expose] public section

namespace Bertini

open MvPolynomial IntermediateField

variable {K M : Type*} [Field K] [Field M] [Algebra K M] {κ : Type*}

/-- Algebraicity over an intermediate field passes to a larger intermediate field. -/
lemma isAlgebraic_mono {E₁ E₂ : IntermediateField K M} (h : E₁ ≤ E₂) {w : M}
    (hw : IsAlgebraic E₁ w) : IsAlgebraic E₂ w := by
  obtain ⟨P, hP, hPw⟩ := hw
  refine ⟨P.map (IntermediateField.inclusion h : E₁ →+* E₂),
    (Polynomial.map_ne_zero_iff (IntermediateField.inclusion h).injective).mpr hP, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hPw

/-- The family `(z, s₂, s₁)` indexed by `(κ ⊕ Unit) ⊕ Unit`. -/
def fam (z : κ → M) (s₂ s₁ : M) : (κ ⊕ Unit) ⊕ Unit → M :=
  Sum.elim (Sum.elim z fun _ ↦ s₂) fun _ ↦ s₁

/-- The substitution `s₁ ↦ s₁ + c s₂`, `s₂ ↦ s₁ + c' s₂` on polynomials. -/
noncomputable def chg (c c' : K) :
    (κ ⊕ Unit) ⊕ Unit → MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K
  | Sum.inr _ => X (Sum.inr ()) + C c * X (Sum.inl (Sum.inr ()))
  | Sum.inl (Sum.inr _) => X (Sum.inr ()) + C c' * X (Sum.inl (Sum.inr ()))
  | Sum.inl (Sum.inl i) => X (Sum.inl (Sum.inl i))

/-- The inverse substitution. -/
noncomputable def chgInv (c c' : K) :
    (κ ⊕ Unit) ⊕ Unit → MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K
  | Sum.inr _ => C (c' - c)⁻¹ * (C c' * X (Sum.inr ()) - C c * X (Sum.inl (Sum.inr ())))
  | Sum.inl (Sum.inr _) => C (c' - c)⁻¹ * (X (Sum.inl (Sum.inr ())) - X (Sum.inr ()))
  | Sum.inl (Sum.inl i) => X (Sum.inl (Sum.inl i))

lemma chgInv_comp_chg {c c' : K} (hcc : c ≠ c') :
    (aeval (chgInv (κ := κ) c c')).comp (aeval (chg c c')) =
      AlgHom.id K (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) := by
  have hd : (C (c' - c)⁻¹ : MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) * (C c' - C c) = 1 := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hcc.symm), C_1]
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  rcases i with (i | ⟨⟩) | ⟨⟩
  · simp [chg, chgInv]
  · simp only [AlgHom.comp_apply, aeval_X, chg, map_add, map_mul, aeval_C, chgInv, AlgHom.id_apply,
      MvPolynomial.algebraMap_eq]
    linear_combination (X (Sum.inl (Sum.inr ()))) * hd
  · simp only [AlgHom.comp_apply, aeval_X, chg, map_add, map_mul, aeval_C, chgInv, AlgHom.id_apply,
      MvPolynomial.algebraMap_eq]
    linear_combination (X (Sum.inr ())) * hd

/-- Algebraic independence is preserved by the change of variables
`(s₁, s₂) ↦ (s₁ + c s₂, s₁ + c' s₂)` for `c ≠ c'`. -/
theorem algebraicIndependent_change (s₁ s₂ : M) (z : κ → M) {c c' : K} (hcc : c ≠ c')
    (h : AlgebraicIndependent K (fam z s₂ s₁)) :
    AlgebraicIndependent K (fam z (s₁ + c' • s₂) (s₁ + c • s₂)) := by
  have hcomp : aeval (fam z (s₁ + c' • s₂) (s₁ + c • s₂)) =
      (aeval (fam z s₂ s₁)).comp (aeval (chg c c')) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    rcases i with (i | ⟨⟩) | ⟨⟩ <;>
      simp [chg, fam, Algebra.smul_def]
  have hinj : Function.Injective (aeval (R := K) (chg (κ := κ) c c')) := by
    intro a b hab
    have := congrArg (aeval (R := K) (chgInv (κ := κ) c c')) hab
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, chgInv_comp_chg hcc] at this
    exact this
  unfold AlgebraicIndependent
  rw [hcomp, AlgHom.coe_comp]
  exact Function.Injective.comp h hinj

/-- Over an algebraically closed field every algebraic element lies in the image of `algebraMap`. -/
lemma mem_range_of_isAlgebraic_of_isAlgClosed [IsAlgClosed K] {A : Type*} [Field A] [Algebra K A]
    {x : A} (hx : IsAlgebraic K x) : x ∈ (algebraMap K A).range :=
  minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hx.isIntegral))

/-- A subfield containing `K` and the elements `s₁ + c s₂`, `s₁ + c' s₂` with `c ≠ c'` contains
`s₂`. -/
lemma mem_of_add_smul_mem_right {S : Subfield M} (hK : ∀ a : K, algebraMap K M a ∈ S)
    {s₁ s₂ : M} {c c' : K} (hcc : c ≠ c') (hu : s₁ + c • s₂ ∈ S) (hu' : s₁ + c' • s₂ ∈ S) :
    s₂ ∈ S := by
  have hne : algebraMap K M (c' - c) ≠ 0 := by
    rw [Ne, map_eq_zero]; exact sub_ne_zero.mpr hcc.symm
  have hs₂ : s₂ = (algebraMap K M (c' - c))⁻¹ * (s₁ + c' • s₂ - (s₁ + c • s₂)) := by
    have hne' : algebraMap K M c' - algebraMap K M c ≠ 0 := by rw [← map_sub]; exact hne
    rw [Algebra.smul_def, Algebra.smul_def, map_sub]
    field_simp
    ring
  rw [hs₂]; exact S.mul_mem (S.inv_mem (hK _)) (S.sub_mem hu' hu)

/-- A subfield containing `K` and the elements `s₁ + c s₂`, `s₁ + c' s₂` with `c ≠ c'` contains
`s₁`. -/
lemma mem_of_add_smul_mem_left {S : Subfield M} (hK : ∀ a : K, algebraMap K M a ∈ S)
    {s₁ s₂ : M} {c c' : K} (hcc : c ≠ c') (hu : s₁ + c • s₂ ∈ S) (hu' : s₁ + c' • s₂ ∈ S) :
    s₁ ∈ S := by
  have : s₁ = s₁ + c • s₂ - algebraMap K M c * s₂ := by rw [Algebra.smul_def]; ring
  rw [this]
  exact S.sub_mem hu (S.mul_mem (hK _) (mem_of_add_smul_mem_right hK hcc hu hu'))

/-- A subfield containing `K`, the family `z` and the elements `s₁ + c s₂`, `s₁ + c' s₂` with
`c ≠ c'` contains `K(z, s₂, s₁)`. -/
lemma adjoin_range_fam_le {S : Subfield M} (hK : ∀ a : K, algebraMap K M a ∈ S)
    {s₁ s₂ : M} {z : κ → M} {c c' : K} (hcc : c ≠ c') (hz : ∀ i, z i ∈ S)
    (hu : s₁ + c • s₂ ∈ S) (hu' : s₁ + c' • s₂ ∈ S) :
    (IntermediateField.adjoin K (Set.range (fam z s₂ s₁))).toSubfield ≤ S := by
  change Subfield.closure (Set.range (algebraMap K M) ∪ Set.range (fam z s₂ s₁)) ≤ S
  rw [Subfield.closure_le]
  rintro y (⟨a, rfl⟩ | ⟨(i | ⟨⟩) | ⟨⟩, rfl⟩)
  · exact hK a
  · exact hz i
  · exact mem_of_add_smul_mem_right hK hcc hu hu'
  · exact mem_of_add_smul_mem_left hK hcc hu hu'

/-- Generation step of Zariski's lemma. Let `c ≠ c'`, `u = s₁ + c s₂`, `u' = s₁ + c' s₂`, and let
`F` be the algebraic closure in `M` of a field `E ⊇ K(u)`. Every element of the field generated by
`Q = K(z, s₂, s₁)` and the elements algebraic over `K(u)` lies in `F(z, u')`. -/
theorem mem_adjoin_algebraicClosure (s₁ s₂ : M) (z : κ → M) {c c' : K} (hcc : c ≠ c')
    {E : IntermediateField K M} (hE : K⟮s₁ + c • s₂⟯ ≤ E) {w : M}
    (hmem : w ∈ IntermediateField.adjoin (IntermediateField.adjoin K (Set.range (fam z s₂ s₁)))
      {x : M | IsAlgebraic K⟮s₁ + c • s₂⟯ x}) :
    w ∈ IntermediateField.adjoin ((algebraicClosure E M).restrictScalars K)
      (Set.range (Sum.elim z fun _ : Unit ↦ s₁ + c' • s₂)) := by
  set F : IntermediateField K M := (algebraicClosure E M).restrictScalars K
  set T := IntermediateField.adjoin F (Set.range (Sum.elim z fun _ : Unit ↦ s₁ + c' • s₂))
  have hKT : ∀ a : K, algebraMap K M a ∈ T.toSubfield := fun a ↦ by
    rw [IsScalarTower.algebraMap_apply K F M]; exact T.algebraMap_mem _
  have hFT : ∀ x : M, IsAlgebraic K⟮s₁ + c • s₂⟯ x → x ∈ T.toSubfield := fun x hx ↦
    T.algebraMap_mem ⟨x, mem_algebraicClosure_iff.mpr (isAlgebraic_mono hE hx)⟩
  have hQT := adjoin_range_fam_le hKT hcc
    (fun i ↦ IntermediateField.subset_adjoin F _ ⟨Sum.inl i, rfl⟩)
    (hFT _ (isAlgebraic_algebraMap
      (⟨_, IntermediateField.mem_adjoin_simple_self K _⟩ : K⟮s₁ + c • s₂⟯)))
    (IntermediateField.subset_adjoin F _ ⟨Sum.inr (), rfl⟩)
  change w ∈ T.toSubfield
  refine (Subfield.closure_le.mpr ?_ : Subfield.closure (Set.range (algebraMap
    (IntermediateField.adjoin K (Set.range (fam z s₂ s₁))) M) ∪
    {x : M | IsAlgebraic K⟮s₁ + c • s₂⟯ x}) ≤ T.toSubfield) hmem
  rintro y (⟨a, rfl⟩ | hy)
  · exact hQT a.2
  · exact hFT y hy

open IntermediateField.algebraAdjoinAdjoin in
/-- Descent step of Zariski's lemma. If `(z, v)` is algebraically independent over an infinite
field `K`, then every element of `K(z, v)` algebraic over `K(v)` lies in `K(v)`. -/
theorem mem_adjoin_simple_of_isAlgebraic [Infinite K] {z : κ → M} {v w : M}
    (h : AlgebraicIndependent K (Sum.elim z fun _ : Unit ↦ v))
    (hw : w ∈ IntermediateField.adjoin K (Set.range (Sum.elim z fun _ : Unit ↦ v)))
    (halg : IsAlgebraic K⟮v⟯ w) : w ∈ K⟮v⟯ := by
  have hv : IntermediateField.adjoin K (Set.range fun _ : Unit ↦ v) = K⟮v⟯ := by
    rw [Set.range_const]
  have hz : AlgebraicIndependent (IntermediateField.adjoin K (Set.range fun _ : Unit ↦ v)) z :=
    (AlgebraicIndependent.sumElim_iff.mp h).2.extendScalars _
  have hwz : w ∈ IntermediateField.adjoin
      (IntermediateField.adjoin K (Set.range fun _ : Unit ↦ v)) (Set.range z) := by
    change w ∈ (IntermediateField.adjoin
      (IntermediateField.adjoin K (Set.range fun _ : Unit ↦ v)) (Set.range z)).restrictScalars K
    rw [IntermediateField.adjoin_adjoin_left, Set.union_comm, ← Set.Sum.elim_range]
    exact hw
  have : Infinite (IntermediateField.adjoin K (Set.range fun _ : Unit ↦ v)) :=
    Infinite.of_injective _ (algebraMap K _).injective
  obtain ⟨y, rfl⟩ := mem_range_of_isAlgebraic z hz w hwz (isAlgebraic_mono hv.ge halg)
  exact hv.le y.2

open IntermediateField.algebraAdjoinAdjoin in
/-- **Key step of Zariski's lemma.** Let `c ≠ c'`, `u = s₁ + c s₂`, `u' = s₁ + c' s₂`. If `w` is
algebraic over `K(u')` and lies in the field generated by `Q = K(s₁, s₂, z)` and the elements
algebraic over `K(u)`, then `w ∈ K(u')`. -/
theorem key_step [IsAlgClosed K] (s₁ s₂ : M) (z : κ → M)
    (hind : AlgebraicIndependent K (fam z s₂ s₁)) {c c' : K} (hcc : c ≠ c') (w : M)
    (hw : IsAlgebraic K⟮s₁ + c' • s₂⟯ w)
    (hmem : w ∈ IntermediateField.adjoin (IntermediateField.adjoin K (Set.range (fam z s₂ s₁)))
      {x : M | IsAlgebraic K⟮s₁ + c • s₂⟯ x}) :
    w ∈ K⟮s₁ + c' • s₂⟯ := by
  set E := IntermediateField.adjoin K (Set.range fun _ : Unit ↦ s₁ + c • s₂)
  set τ : κ ⊕ Unit → M := Sum.elim z fun _ : Unit ↦ s₁ + c' • s₂
  have hτ : AlgebraicIndependent ((algebraicClosure E M).restrictScalars K) τ :=
    (((AlgebraicIndependent.sumElim_iff.mp
      (algebraicIndependent_change s₁ s₂ z hcc hind)).2.extendScalars E).extendScalars
      (algebraicClosure E M) : AlgebraicIndependent (algebraicClosure E M) τ)
  have hu'τ : K⟮s₁ + c' • s₂⟯ ≤ IntermediateField.adjoin K (Set.range τ) := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin K _ ⟨Sum.inr (), rfl⟩
  refine mem_adjoin_simple_of_isAlgebraic (hτ.restrictScalars (algebraMap K _).injective) ?_ hw
  exact mem_adjoin_of_isAlgebraic _ (fun _ ↦ mem_range_of_isAlgebraic_of_isAlgClosed) τ hτ w
    (mem_adjoin_algebraicClosure s₁ s₂ z hcc (by unfold E; rw [Set.range_const]) hmem)
    (isAlgebraic_mono hu'τ hw)

/-- **Zariski's lemma.** Let `K` be algebraically closed of characteristic zero, let `(z, s₂, s₁)`
be algebraically independent over `K` in the field `M`, and let `M` be finite over
`Q = K(z, s₂, s₁)`. Then for all but finitely many `c ∈ K` the field `K(s₁ + c s₂)` is
algebraically closed in `M`. -/
theorem finite_bad [IsAlgClosed K] [CharZero K] (s₁ s₂ : M) (z : κ → M)
    (hind : AlgebraicIndependent K (fam z s₂ s₁))
    [FiniteDimensional (IntermediateField.adjoin K (Set.range (fam z s₂ s₁))) M] :
    {c : K | ∃ w : M, IsAlgebraic K⟮s₁ + c • s₂⟯ w ∧ w ∉ K⟮s₁ + c • s₂⟯}.Finite := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have hfin : Finite (IntermediateField
      (IntermediateField.adjoin K (Set.range (fam z s₂ s₁))) M) :=
    Field.finite_intermediateField_of_exists_primitive_element _ M
      (Field.exists_primitive_element _ M)
  by_contra hinf
  have hinf' : Set.Infinite {c : K | ∃ w : M, IsAlgebraic K⟮s₁ + c • s₂⟯ w ∧
      w ∉ K⟮s₁ + c • s₂⟯} := hinf
  obtain ⟨c, -, c', hc', hne, heq⟩ := hinf'.exists_ne_map_eq_of_mapsTo
    (f := fun c : K ↦ IntermediateField.adjoin
      (IntermediateField.adjoin K (Set.range (fam z s₂ s₁)))
      {x : M | IsAlgebraic K⟮s₁ + c • s₂⟯ x})
    (t := Set.univ) (fun _ _ ↦ Set.mem_univ _) Set.finite_univ
  obtain ⟨w, hw, hwn⟩ := hc'
  have heq' : IntermediateField.adjoin (IntermediateField.adjoin K (Set.range (fam z s₂ s₁)))
      {x : M | IsAlgebraic K⟮s₁ + c • s₂⟯ x} =
      IntermediateField.adjoin (IntermediateField.adjoin K (Set.range (fam z s₂ s₁)))
      {x : M | IsAlgebraic K⟮s₁ + c' • s₂⟯ x} := heq
  refine hwn (key_step s₁ s₂ z hind hne w hw ?_)
  rw [heq']
  exact IntermediateField.subset_adjoin _ _ hw

end Bertini
