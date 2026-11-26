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

public import FormalConjecturesForMathlib.RingTheory.MvPolynomial.Bertini.Pencil
/-!
# Bertini-type theorem, step 5: the affine pencil

Let `h` be a monic polynomial in `y` over `K[z, s₂, s₁]` (variables indexed by
`(κ ⊕ Unit) ⊕ Unit`, the last one being `s₁`). The fibre of the pencil `s₁ + c s₂ = t₀` is
obtained by the substitution `s₁ ↦ t₀ - c s₂` (`substHom`). This file sets up the substitution
with coefficients in an arbitrary ring `A` (the parameter ring `K[t]`, the field `K(s₁ + c s₂)`,
or `K` itself) and proves that `s₁ + c s₂` is transcendental over `K`.

The proof of `finite_reducible_fibres` is split into three steps: specialising the generic fibre
over `K[t]` at `t = t₀` (`map_evalRingHom_comp_substHom`), mapping it to `k = K(s₁ + c s₂)`
(`map_paramHom_comp_substHom`), and transferring absolute irreducibility from `k[z, s₂]` to the
generic fibre over `K[t]` (`irreducible_map_paramAlgebraClosure`).

Absolute irreducibility of the fibre over `k` (`irreducible_substHom_algebraicClosure`) applies
`irreducible_map_of_algClosedIn_functionField` to the function field of `h`, whose degree is
computed by `finrank_funField` and in which the root of `h` is a root of the fibre
(`eval₂_root_map_substHom`).
-/

@[expose] public section

namespace Bertini

open Polynomial

variable {K : Type*} [Field K] {κ : Type*}

/-- The substitution `s₁ ↦ t - c' s₂` with coefficients moved along `j : K →+* A`. -/
noncomputable def substHom {A : Type*} [CommRing A] (j : K →+* A) (t c' : A) :
    MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K →+* MvPolynomial (κ ⊕ Unit) A :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp j)
    (Sum.elim MvPolynomial.X fun _ ↦
      MvPolynomial.C t - MvPolynomial.C c' * MvPolynomial.X (Sum.inr ()))

@[simp]
lemma substHom_C {A : Type*} [CommRing A] (j : K →+* A) (t c' : A) (a : K) :
    substHom (κ := κ) j t c' (MvPolynomial.C a) = MvPolynomial.C (j a) := by
  simp [substHom]

@[simp]
lemma substHom_X_inl {A : Type*} [CommRing A] (j : K →+* A) (t c' : A) (i : κ ⊕ Unit) :
    substHom j t c' (MvPolynomial.X (Sum.inl i)) = MvPolynomial.X i := by
  simp [substHom]

@[simp]
lemma substHom_X_inr {A : Type*} [CommRing A] (j : K →+* A) (t c' : A) (u : Unit) :
    substHom (κ := κ) j t c' (MvPolynomial.X (Sum.inr u)) =
      MvPolynomial.C t - MvPolynomial.C c' * MvPolynomial.X (Sum.inr ()) := by
  simp [substHom]

/-- The substitution is natural in the coefficient ring. -/
theorem map_comp_substHom {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (j : K →+* A)
    (t c' : A) :
    (MvPolynomial.map f).comp (substHom (κ := κ) j t c') = substHom (f.comp j) (f t) (f c') := by
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
  · simp
  · rcases i with i | u <;> simp

/-- Specialising the generic substitution `s₁ ↦ t - c s₂` over `K[t]` at `t = t₀` gives the
substitution `s₁ ↦ t₀ - c s₂` over `K`. -/
theorem map_evalRingHom_comp_substHom (t₀ c : K) :
    (MvPolynomial.map (Polynomial.evalRingHom t₀)).comp
      (substHom (κ := κ) (Polynomial.C : K →+* K[X]) Polynomial.X (Polynomial.C c)) =
      substHom (RingHom.id K) t₀ c := by
  have f1 : (Polynomial.evalRingHom t₀).comp (Polynomial.C : K →+* K[X]) = RingHom.id K :=
    RingHom.ext fun a ↦ Polynomial.eval_C
  rw [map_comp_substHom, f1, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C]

/-- The element `s₁ + c s₂` of the polynomial ring. -/
noncomputable def pencilElt (c : K) : MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K :=
  MvPolynomial.X (Sum.inr ()) + MvPolynomial.C c * MvPolynomial.X (Sum.inl (Sum.inr ()))

/-- `s₁ + c s₂` is transcendental over `K`. -/
theorem aeval_pencilElt_injective (c : K) :
    Function.Injective (Polynomial.aeval (pencilElt (κ := κ) c) :
      K[X] →ₐ[K] MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) := by
  let lam : MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K →ₐ[K] K[X] :=
    MvPolynomial.aeval (Sum.elim (fun _ ↦ 0) fun _ ↦ Polynomial.X)
  have hcomp : lam.comp (Polynomial.aeval (pencilElt (κ := κ) c)) = AlgHom.id K K[X] := by
    refine Polynomial.algHom_ext ?_
    simp [lam, pencilElt]
  intro p q hpq
  have := congrArg lam hpq
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, hcomp] at this
  exact this

section paramField

open IntermediateField

variable (c : K)

/-- The element `s₁ + c s₂` of the fraction field `Q` of `K[z, s₂, s₁]`. -/
noncomputable def pencilQ : FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) :=
  algebraMap (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) _ (pencilElt c)

/-- The field `k = K(s₁ + c s₂)` inside `Q`. -/
noncomputable abbrev pencilField :
    IntermediateField K (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)) :=
  K⟮pencilQ (κ := κ) c⟯

/-- The generator `s₁ + c s₂` of `k`. -/
noncomputable def pencilGen : pencilField (κ := κ) c :=
  ⟨pencilQ c, mem_adjoin_simple_self K _⟩

/-- The map `K[t] → k`, `t ↦ s₁ + c s₂`. -/
noncomputable def paramHom : K[X] →ₐ[K] pencilField (κ := κ) c :=
  Polynomial.aeval (pencilGen c)

lemma val_paramHom (p : K[X]) :
    (pencilField (κ := κ) c).val (paramHom (κ := κ) c p) =
      Polynomial.aeval (pencilQ (κ := κ) c) p :=
  (Polynomial.aeval_algHom_apply (pencilField (κ := κ) c).val (pencilGen c) p).symm

lemma paramHom_injective : Function.Injective (paramHom (κ := κ) c) := by
  intro p q hpq
  have h1 := congrArg (pencilField (κ := κ) c).val hpq
  rw [val_paramHom, val_paramHom, pencilQ, Polynomial.aeval_algebraMap_apply,
    Polynomial.aeval_algebraMap_apply] at h1
  exact aeval_pencilElt_injective c
    (IsFractionRing.injective (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) _ h1)

/-- Every element of `k = K(s₁ + c s₂)` is algebraic over `K[t]`. -/
lemma exists_eval₂_paramHom_eq_zero (x : pencilField (κ := κ) c) :
    ∃ P : K[X][X], P ≠ 0 ∧
      P.eval₂ (paramHom (κ := κ) c : K[X] →+* pencilField (κ := κ) c) x = 0 := by
  obtain ⟨r, s, hx⟩ := (mem_adjoin_simple_iff K _).mp x.2
  have hx' : (pencilField (κ := κ) c).val x =
      Polynomial.aeval (pencilQ (κ := κ) c) r / Polynomial.aeval (pencilQ (κ := κ) c) s := hx
  have hvinj : Function.Injective (pencilField (κ := κ) c).val :=
    (pencilField (κ := κ) c).val.toRingHom.injective
  by_cases hs : Polynomial.aeval (pencilQ (κ := κ) c) s = 0
  · refine ⟨Polynomial.X, Polynomial.X_ne_zero, ?_⟩
    rw [eval₂_X]
    apply hvinj
    rw [hx', hs, div_zero, map_zero]
  · have hs0 : s ≠ 0 := fun h0 ↦ hs (by rw [h0, map_zero])
    refine ⟨Polynomial.C s * Polynomial.X - Polynomial.C r, fun h0 ↦ hs0 ?_, ?_⟩
    · have := congrArg (fun P : K[X][X] ↦ P.coeff 1) h0
      simpa using this
    · rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_C, eval₂_X]
      apply hvinj
      rw [map_sub, map_mul, map_zero, RingHom.coe_coe, val_paramHom, val_paramHom, hx']
      field_simp
      ring

end paramField

/- ### The degree of the function field -/

/-- The function field `M = Q[y]/(g)` of a monic `g` has degree `deg_y g` over `Q`. -/
theorem finrank_funField {ι : Type*} (g : (MvPolynomial ι K)[X])
    [Fact (Irreducible (g.map (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)))))]
    (hm : g.Monic) :
    Module.finrank (FractionRing (MvPolynomial ι K)) (FunField g) = g.natDegree := by
  rw [(AdjoinRoot.powerBasis (Fact.out : Irreducible _).ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, hm.natDegree_map]

section main

open IntermediateField

variable (c : K)

/-- The evaluation `k[z, s₂] → Q`, where `k = K(s₁ + c s₂) ⊆ Q`. -/
noncomputable def evQ : MvPolynomial (κ ⊕ Unit) (pencilField (κ := κ) c) →+*
    FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) :=
  MvPolynomial.eval₂Hom (algebraMap (pencilField (κ := κ) c) (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)))
    fun j ↦ algebraMap (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)) (MvPolynomial.X (Sum.inl j))

/-- Substituting `s₁ ↦ (s₁ + c s₂) - c s₂` and evaluating in `Q` is the canonical map. -/
theorem evQ_comp_substHom :
    (evQ (κ := κ) c).comp (substHom (algebraMap K (pencilField (κ := κ) c)) (pencilGen c)
      (algebraMap K (pencilField (κ := κ) c) c)) =
      algebraMap (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)) := by
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
  · rw [RingHom.comp_apply, substHom_C, evQ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
      ← IsScalarTower.algebraMap_apply, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
  · rcases i with i | u
    · rw [RingHom.comp_apply, substHom_X_inl, evQ, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X]
    · rw [RingHom.comp_apply, substHom_X_inr, evQ, map_sub, map_mul, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
        ← IsScalarTower.algebraMap_apply]
      change pencilQ c - _ = _
      rw [pencilQ, pencilElt, map_add, map_mul, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply]
      ring

variable (h : (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)[X])
  [Fact (Irreducible (h.map (algebraMap (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)))))]

/-- For a good `c`, the field `k = K(s₁ + c s₂) ⊆ Q` is algebraically closed in the function
field of `h`. -/
theorem algClosedIn_pencilField
    (hgood : ∀ w : FunField h,
      IsAlgebraic K⟮varM h (Sum.inr ()) + c • varM h (Sum.inl (Sum.inr ()))⟯ w →
        w ∈ K⟮varM h (Sum.inr ()) + c • varM h (Sum.inl (Sum.inr ()))⟯) :
    ∀ w : FunField h, IsAlgebraic (pencilField (κ := κ) c) w →
      w ∈ (algebraMap (pencilField (κ := κ) c) (FunField h)).range := by
  apply algClosedIn_of_map
  have helt : IsScalarTower.toAlgHom K (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)) (FunField h) (pencilQ c) =
      varM h (Sum.inr ()) + c • varM h (Sum.inl (Sum.inr ())) := by
    change toFunField h (pencilElt c) = _
    rw [pencilElt, map_add, MvPolynomial.C_mul', map_smul]
    rfl
  have hE : (pencilField (κ := κ) c).map
      (IsScalarTower.toAlgHom K (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)) (FunField h)) =
      K⟮varM h (Sum.inr ()) + c • varM h (Sum.inl (Sum.inr ()))⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton, helt]
  rw [hE]
  exact hgood

/-- The algebra structure `k[z, s₂] → Q` given by `evQ`. -/
@[instance_reducible]
noncomputable def evQAlgebra :
    Algebra (MvPolynomial (κ ⊕ Unit) (pencilField (κ := κ) c)) (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)) :=
  (evQ (κ := κ) c).toAlgebra

/-- The scalar action of `k[z, s₂]` on `Q` (a shortcut for instance search). -/
@[instance_reducible]
noncomputable def evQSMul :
    SMul (MvPolynomial (κ ⊕ Unit) (pencilField (κ := κ) c)) (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)) :=
  (evQAlgebra (κ := κ) c).toSMul

attribute [local instance 100000] evQAlgebra evQSMul

lemma evQ_isScalarTower :
    IsScalarTower (pencilField (κ := κ) c) (MvPolynomial (κ ⊕ Unit) (pencilField (κ := κ) c)) (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)) :=
  IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap (pencilField (κ := κ) c) (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)) a = evQ (κ := κ) c (MvPolynomial.C a)
    rw [evQ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]

attribute [local instance] evQ_isScalarTower

/-- The root `y` of `g` in its function field `M` is a root of the fibre
`g(z, s₂, (s₁ + c s₂) - c s₂, y)` over `k = K(s₁ + c s₂)`, mapped into `Q` along `evQ`. -/
theorem eval₂_root_map_substHom (g : (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)[X]) :
    ((g.map (substHom (algebraMap K (pencilField (κ := κ) c)) (pencilGen c)
      (algebraMap K (pencilField (κ := κ) c) c))).map
      (algebraMap (MvPolynomial (κ ⊕ Unit) (pencilField (κ := κ) c))
        (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)))).eval₂
      (algebraMap (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)) (FunField g))
      (AdjoinRoot.root _ : FunField g) = 0 := by
  rw [Polynomial.map_map]
  change (g.map ((evQ (κ := κ) c).comp _)).eval₂ _ _ = 0
  rw [evQ_comp_substHom, AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.eval₂_root _

/-- **Absolute irreducibility for a good `c`.** If `K(s₁ + c s₂)` is algebraically closed in the
function field of the monic polynomial `h`, then `h`, rewritten over `k = K(s₁ + c s₂)` in the
variables `z, s₂, y`, is irreducible over the algebraic closure of `k`. -/
theorem irreducible_substHom_algebraicClosure [CharZero K] (hm : h.Monic)
    (hgood : ∀ w : FunField h,
      IsAlgebraic K⟮varM h (Sum.inr ()) + c • varM h (Sum.inl (Sum.inr ()))⟯ w →
        w ∈ K⟮varM h (Sum.inr ()) + c • varM h (Sum.inl (Sum.inr ()))⟯) :
    Irreducible ((h.map (substHom (algebraMap K (pencilField (κ := κ) c)) (pencilGen c)
      (algebraMap K (pencilField (κ := κ) c) c))).map (MvPolynomial.map (algebraMap (pencilField (κ := κ) c) (AlgebraicClosure (pencilField (κ := κ) c))))) := by
  have : CharZero (pencilField (κ := κ) c) :=
    charZero_of_injective_algebraMap (algebraMap K (pencilField (κ := κ) c)).injective
  have := (hm.map (algebraMap (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)
    (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)))).finite_adjoinRoot
  exact irreducible_map_of_algClosedIn_functionField _ (hm.map _) _
    (IntermediateField.adjoin_root_eq_top _) (eval₂_root_map_substHom c h)
    ((finrank_funField h hm).trans (hm.natDegree_map _).symm) (algClosedIn_pencilField c h hgood)

/-- The algebra structure `K[t] → k`, `t ↦ s₁ + c s₂`. -/
@[instance_reducible]
noncomputable def paramAlgebra : Algebra K[X] (pencilField (κ := κ) c) :=
  (paramHom (κ := κ) c : K[X] →+* pencilField (κ := κ) c).toAlgebra

/-- The algebra structure `K[t] → k → Ω` on the algebraic closure of `k`. -/
@[instance_reducible]
noncomputable def paramAlgebraClosure : Algebra K[X] (AlgebraicClosure (pencilField (κ := κ) c)) :=
  ((algebraMap (pencilField (κ := κ) c) (AlgebraicClosure (pencilField (κ := κ) c))).comp (paramHom (κ := κ) c : K[X] →+* pencilField (κ := κ) c)).toAlgebra

/-- The scalar action of `K[t]` on `k` (a shortcut for instance search). -/
@[instance_reducible]
noncomputable def paramSMul : SMul K[X] (pencilField (κ := κ) c) := (paramAlgebra (κ := κ) c).toSMul

/-- The scalar action of `K[t]` on `Ω` (a shortcut for instance search). -/
@[instance_reducible]
noncomputable def paramSMulClosure : SMul K[X] (AlgebraicClosure (pencilField (κ := κ) c)) := (paramAlgebraClosure (κ := κ) c).toSMul

attribute [local instance 100000] paramAlgebra paramAlgebraClosure paramSMul paramSMulClosure

lemma param_isScalarTower : IsScalarTower K[X] (pencilField (κ := κ) c) (AlgebraicClosure (pencilField (κ := κ) c)) :=
  IsScalarTower.of_algebraMap_eq (R := K[X]) (S := pencilField (κ := κ) c)
    (A := AlgebraicClosure (pencilField (κ := κ) c)) fun _ ↦ rfl

attribute [local instance] param_isScalarTower

lemma isAlgebraic_paramAlgebraClosure : Algebra.IsAlgebraic K[X] (AlgebraicClosure (pencilField (κ := κ) c)) := by
  have halgk : Algebra.IsAlgebraic K[X] (pencilField (κ := κ) c) := ⟨fun x ↦ by
    obtain ⟨P, hP, hPx⟩ := exists_eval₂_paramHom_eq_zero (κ := κ) c x
    exact ⟨P, hP, hPx⟩⟩
  exact Algebra.IsAlgebraic.trans K[X] (pencilField (κ := κ) c) (AlgebraicClosure (pencilField (κ := κ) c))

lemma injective_paramAlgebraClosure : Function.Injective (algebraMap K[X] (AlgebraicClosure (pencilField (κ := κ) c))) :=
  (algebraMap (pencilField (κ := κ) c) (AlgebraicClosure (pencilField (κ := κ) c))).injective.comp (paramHom_injective (κ := κ) c)

/-- Mapping the generic substitution `s₁ ↦ t - c s₂` over `K[t]` along `K[t] → k`,
`t ↦ s₁ + c s₂`, gives the substitution `s₁ ↦ (s₁ + c s₂) - c s₂` over `k`. -/
theorem map_paramHom_comp_substHom :
    (MvPolynomial.map (paramHom (κ := κ) c : K[X] →+* pencilField (κ := κ) c)).comp
      (substHom (κ := κ) (Polynomial.C : K →+* K[X]) Polynomial.X (Polynomial.C c)) =
      substHom (algebraMap K (pencilField (κ := κ) c)) (pencilGen c)
        (algebraMap K (pencilField (κ := κ) c) c) := by
  have e1 : (paramHom (κ := κ) c : K[X] →+* pencilField (κ := κ) c).comp
      (Polynomial.C : K →+* K[X]) = algebraMap K (pencilField (κ := κ) c) :=
    RingHom.ext fun a ↦ Polynomial.aeval_C _ a
  rw [map_comp_substHom, e1, RingHom.coe_coe, paramHom, Polynomial.aeval_X,
    Polynomial.aeval_C]

/-- If the fibre `g(z, s₂, (s₁ + c s₂) - c s₂, y)` is irreducible over the algebraic closure `Ω`
of `k = K(s₁ + c s₂)`, then so is the generic fibre `g(z, s₂, t - c s₂, y)` over `K[t]`, viewed
as a polynomial in `y, z, s₂` and mapped along `K[t] → k → Ω`. -/
theorem irreducible_map_paramAlgebraClosure (g : (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)[X])
    (hirr : Irreducible ((g.map (substHom (algebraMap K (pencilField (κ := κ) c)) (pencilGen c)
      (algebraMap K (pencilField (κ := κ) c) c))).map (MvPolynomial.map
        (algebraMap (pencilField (κ := κ) c) (AlgebraicClosure (pencilField (κ := κ) c)))))) :
    Irreducible (MvPolynomial.map
      (algebraMap K[X] (AlgebraicClosure (pencilField (κ := κ) c)))
      ((MvPolynomial.optionEquivLeft K[X] (κ ⊕ Unit)).symm
        (g.map (substHom (κ := κ) (Polynomial.C : K →+* K[X]) Polynomial.X
          (Polynomial.C c))))) := by
  have hmapΩ : MvPolynomial.map (σ := κ ⊕ Unit)
      (algebraMap K[X] (AlgebraicClosure (pencilField (κ := κ) c))) =
      (MvPolynomial.map (algebraMap (pencilField (κ := κ) c)
        (AlgebraicClosure (pencilField (κ := κ) c)))).comp
        (MvPolynomial.map (paramHom (κ := κ) c : K[X] →+* pencilField (κ := κ) c)) := by
    refine RingHom.ext fun q ↦ ?_
    rw [RingHom.comp_apply, MvPolynomial.map_map]
    rfl
  rw [map_optionEquivLeft_symm, MulEquiv.irreducible_iff, hmapΩ, ← Polynomial.map_map,
    Polynomial.map_map (substHom (κ := κ) (Polynomial.C : K →+* K[X]) Polynomial.X
      (Polynomial.C c)), map_paramHom_comp_substHom]
  exact hirr

/-- **Fibres of the pencil for a good `c`.** Let `h` be monic in `y` over `K[z, s₂, s₁]` and
irreducible over the fraction field. If `K(s₁ + c s₂)` is algebraically closed in the function
field of `h`, then the fibre `h(z, s₂, t₀ - c s₂, y)` is irreducible for all but finitely many
`t₀ ∈ K`. -/
theorem finite_reducible_fibres [CharZero K] [Finite κ] (hm : h.Monic)
    (hgood : ∀ w : FunField h,
      IsAlgebraic K⟮varM h (Sum.inr ()) + c • varM h (Sum.inl (Sum.inr ()))⟯ w →
        w ∈ K⟮varM h (Sum.inr ()) + c • varM h (Sum.inl (Sum.inr ()))⟯) :
    {t₀ : K | ¬ Irreducible (h.map (substHom (RingHom.id K) t₀ c))}.Finite := by
  have hirr' := irreducible_map_paramAlgebraClosure c h
    (irreducible_substHom_algebraicClosure c h hm hgood)
  have halg := isAlgebraic_paramAlgebraClosure (κ := κ) c
  refine (finite_not_irreducible _ (AlgebraicClosure (pencilField (κ := κ) c))
    (injective_paramAlgebraClosure (κ := κ) c) hirr').subset fun t₀ ht hirr ↦ ht ?_
  rwa [map_optionEquivLeft_symm, MulEquiv.irreducible_iff, Polynomial.map_map,
    map_evalRingHom_comp_substHom] at hirr

end main

/-- **The affine pencil theorem.** Let `K` be algebraically closed of characteristic zero and let
`h` be a polynomial in `y` over `K[z, s₂, s₁]`, monic in `y` and irreducible. Then for all but
finitely many `c ∈ K`, the fibre `h(z, s₂, t₀ - c s₂, y)` is irreducible for all but finitely many
`t₀ ∈ K`. -/
theorem affine_pencil [IsAlgClosed K] [CharZero K] [Finite κ]
    (h : (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)[X]) (hm : h.Monic) (hirr : Irreducible h) :
    {c : K | ¬ {t₀ : K | ¬ Irreducible (h.map (substHom (RingHom.id K) t₀ c))}.Finite}.Finite := by
  have : Fact (Irreducible (h.map (algebraMap (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)
      (FractionRing (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K))))) :=
    ⟨irreducible_map_fractionRing hm hirr⟩
  refine (finite_bad_varM h).subset fun c hc ↦ ?_
  by_contra hgood
  exact hc (finite_reducible_fibres c h hm fun w hw ↦ by_contra fun hn ↦ hgood ⟨w, hw, hn⟩)

end Bertini
