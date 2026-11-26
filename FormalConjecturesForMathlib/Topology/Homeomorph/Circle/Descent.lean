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

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Descending lifts to the circle `S¹ ⊆ ℝ²`, isotopies and lifting

`Desc.p`: the covering `x ↦ exp(2πix)`, `ℝ → S¹` (through `Circle.exp` and the isometry
`ℂ ≃ ℝ²`), with `p x = p y ↔ y - x ∈ ℤ`. `Desc.desc`: the homeomorphism of `S¹` induced by a lift
`F` (`F(x + 1) = F(x) + 1`), multiplicative, trivial on integer translations. `Desc.iso_desc`: it is
isotopic to the identity (the isotopy descends through `p` by `Desc.exists_continuous_descend`, and
each stage is again induced by a lift: `Desc.IsLift.exists_isLift_one_sub_mul_add_mul`, through
`Desc.one_sub_mul_add_mul_add_one`, and `Desc.bijective_of_comp_p_eq`). `Desc.exists_lift`:
conversely every homeomorphism isotopic to the identity is induced by a lift: homotopy lifting for
the covering `p` gives a continuous `f` with `f (x + 1) = f x + 1` covering it
(`Desc.Iso.exists_continuous_lift`, through `Desc.sub_eq_sub_of_p_eq`), which is injective
(`Desc.injective_of_p_comp_eq`) and hence a lift (`Desc.exists_isLift_coe_eq`). The constancy of
integer-valued continuous paths (`Desc.int_valued_const`) is the special case of
`PreconnectedSpace.eq_of_continuous_of_forall_exists_int`, through
`Continuous.exists_continuous_intCast_comp_eq`.
-/

@[expose] public section

/- ### Integer-valued continuous real functions -/

/-- A continuous real function taking only integer values factors through a continuous map to
`ℤ`. -/
theorem Continuous.exists_continuous_intCast_comp_eq {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) (hint : ∀ x, ∃ m : ℤ, f x = m) :
    ∃ g : X → ℤ, Continuous g ∧ ((↑) : ℤ → ℝ) ∘ g = f := by
  choose g hg using hint
  have hfg : ((↑) : ℤ → ℝ) ∘ g = f := funext fun x ↦ (hg x).symm
  exact ⟨g, Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 (hfg ▸ hf), hfg⟩

/-- On a preconnected space, a continuous real function taking only integer values is
constant. -/
theorem PreconnectedSpace.eq_of_continuous_of_forall_exists_int {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {f : X → ℝ} (hf : Continuous f) (hint : ∀ x, ∃ m : ℤ, f x = m)
    (a b : X) : f a = f b := by
  obtain ⟨g, hg, rfl⟩ := hf.exists_continuous_intCast_comp_eq hint
  exact congrArg ((↑) : ℤ → ℝ) (PreconnectedSpace.constant inferInstance hg)

namespace HomeoCircle

open Real

namespace Desc

/-- The unit circle `S¹ ⊆ ℝ²`. -/
abbrev Sph1 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- `Circle ≃ₜ S¹` through the isometry `ℂ ≃ ℝ²`. -/
noncomputable def circleSph : Circle ≃ₜ Sph1 :=
  (Complex.orthonormalBasisOneI.repr.toHomeomorph).subtype (fun z ↦ by
    simp [Submonoid.unitSphere])

/-- The covering `p(x) = exp(2πix)`, `ℝ → S¹`. -/
noncomputable def p (x : ℝ) : Sph1 := circleSph (Circle.exp (2 * π * x))

lemma isCoveringMap_p : IsCoveringMap p := by
  have h1 : IsCoveringMap (Circle.exp ∘ fun x : ℝ ↦ 2 * π * x) :=
    Circle.isCoveringMap_exp.comp_homeomorph (Homeomorph.mulLeft₀ (2 * π) (by positivity))
  exact h1.homeomorph_comp circleSph

lemma continuous_p : Continuous p := isCoveringMap_p.continuous

lemma p_eq_p {x y : ℝ} : p x = p y ↔ ∃ m : ℤ, x = y + m := by
  rw [p, p, circleSph.injective.eq_iff, Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have : (2 * π) * x = (2 * π) * (y + m) := by rw [hm]; ring
    exact mul_left_cancel₀ (by positivity) this
  · rintro ⟨m, rfl⟩
    exact ⟨m, by ring⟩

lemma p_add_int (x : ℝ) (m : ℤ) : p (x + m) = p x := p_eq_p.2 ⟨m, rfl⟩

lemma surjective_p : Function.Surjective p := by
  intro y
  obtain ⟨t, ht⟩ := Circle.exp_surjective (circleSph.symm y)
  refine ⟨t / (2 * π), ?_⟩
  rw [p, show 2 * π * (t / (2 * π)) = t by field_simp, ht]
  simp

lemma isQuotientMap_p : Topology.IsQuotientMap p := isCoveringMap_p.isQuotientMap surjective_p

/-- A lift: an order automorphism of `ℝ` commuting with `x ↦ x + 1`. -/
def IsLift (F : ℝ ≃o ℝ) : Prop := ∀ x, F (x + 1) = F x + 1

lemma IsLift.add_int {F : ℝ ≃o ℝ} (hF : IsLift F) (x : ℝ) (k : ℤ) : F (x + k) = F x + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := hF (x + n)
    push_cast at *
    rw [← add_assoc, this, ih]; ring
  | pred n ih =>
    have := hF (x + (-(n : ℤ) - 1))
    push_cast at *
    rw [show x + (-(n : ℝ) - 1) + 1 = x + -(n : ℝ) by ring, ih] at this
    linarith

/-- The descended map `p x ↦ p (F x)`. -/
noncomputable def descFun (F : ℝ ≃o ℝ) (y : Sph1) : Sph1 :=
  p (F (Function.surjInv surjective_p y))

lemma descFun_p {F : ℝ ≃o ℝ} (hF : IsLift F) (x : ℝ) : descFun F (p x) = p (F x) := by
  rw [descFun]
  obtain ⟨m, hm⟩ := p_eq_p.1 (Function.surjInv_eq surjective_p (p x))
  rw [hm, hF.add_int, p_add_int]

lemma continuous_descFun {F : ℝ ≃o ℝ} (hF : IsLift F) : Continuous (descFun F) := by
  rw [isQuotientMap_p.continuous_iff]
  have : descFun F ∘ p = p ∘ F := funext fun x ↦ descFun_p hF x
  rw [this]
  exact continuous_p.comp F.continuous

lemma IsLift.inv {F : ℝ ≃o ℝ} (hF : IsLift F) : IsLift F⁻¹ := fun x ↦ by
  apply F.injective
  rw [RelIso.apply_inv_self, hF, RelIso.apply_inv_self]

/-- The homeomorphism of `S¹` induced by a lift. -/
noncomputable def desc {F : ℝ ≃o ℝ} (hF : IsLift F) : Sph1 ≃ₜ Sph1 where
  toFun := descFun F
  invFun := descFun F⁻¹
  left_inv y := by
    obtain ⟨x, rfl⟩ := surjective_p y
    rw [descFun_p hF, descFun_p hF.inv, RelIso.inv_apply_self]
  right_inv y := by
    obtain ⟨x, rfl⟩ := surjective_p y
    rw [descFun_p hF.inv, descFun_p hF, RelIso.apply_inv_self]
  continuous_toFun := continuous_descFun hF
  continuous_invFun := continuous_descFun hF.inv

lemma desc_p {F : ℝ ≃o ℝ} (hF : IsLift F) (x : ℝ) : desc hF (p x) = p (F x) := descFun_p hF x

lemma desc_mul {F G : ℝ ≃o ℝ} (hF : IsLift F) (hG : IsLift G) (hFG : IsLift (F * G)) :
    desc hFG = desc hF * desc hG := by
  refine Homeomorph.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := surjective_p y
  simp only [Homeomorph.mul_apply, desc_p, RelIso.mul_apply]

lemma desc_inv {F : ℝ ≃o ℝ} (hF : IsLift F) : desc hF.inv = (desc hF)⁻¹ := by
  refine Homeomorph.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := surjective_p y
  rw [desc_p]
  apply (desc hF).injective
  rw [show (desc hF) ((desc hF)⁻¹ (p x)) = p x from (desc hF).apply_symm_apply _, desc_p,
    RelIso.apply_inv_self]

lemma desc_int (m : ℤ) (h : IsLift (OrderIso.addRight (m : ℝ))) : desc h = 1 := by
  refine Homeomorph.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := surjective_p y
  rw [desc_p, OrderIso.addRight_apply, p_add_int]
  rfl

/-- An integer-valued continuous function on `[0, 1]` is constant. -/
lemma int_valued_const {f : unitInterval → ℝ} (hf : Continuous f)
    (hint : ∀ t, ∃ m : ℤ, f t = m) : f 1 = f 0 :=
  PreconnectedSpace.eq_of_continuous_of_forall_exists_int hf hint 1 0

lemma add_int_of_periodic {f : ℝ → ℝ} (hp : ∀ x, f (x + 1) = f x + 1) :
    ∀ (k : ℤ) x, f (x + k) = f x + k := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro x
      have := hp (x + n)
      push_cast at *
      rw [← add_assoc, this, ih]; ring
    | pred n ih =>
      intro x
      have := hp (x + (-(n : ℤ) - 1))
      push_cast at *
      rw [show x + (-(n : ℝ) - 1) + 1 = x + -(n : ℝ) by ring, ih] at this
      linarith

/-- A continuous `f : ℝ → ℝ` with `f (x + 1) = f x + 1` is surjective. -/
lemma surjective_of_periodic {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ x, f (x + 1) = f x + 1) :
    Function.Surjective f := by
  have hpk := add_int_of_periodic hp
  intro z
  set n := ⌊z - f 0⌋
  have h1 : f n ≤ z := by
    have := hpk n 0
    rw [zero_add] at this
    rw [this]; linarith [Int.floor_le (z - f 0)]
  have h2 : z ≤ f (n + 1) := by
    have := hpk (n + 1) 0
    rw [zero_add] at this
    push_cast at this
    rw [this]; linarith [Int.lt_floor_add_one (z - f 0)]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show (n : ℝ) ≤ n + 1 by linarith)
    hf.continuousOn ⟨h1, h2⟩
  exact ⟨x, hx⟩

/-- Isotopic to the identity: joined to it by a continuous path of homeomorphisms of `S¹`. -/
def Iso (h : Sph1 ≃ₜ Sph1) : Prop :=
  ∃ H : C(unitInterval × Sph1, Sph1), (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = h x) ∧
    ∀ t, Function.Bijective fun x ↦ H (t, x)

/-- Two continuous paths in `ℝ` with the same image under `p` at every time differ by the same
constant at both ends of `[0, 1]`. -/
lemma sub_eq_sub_of_p_eq {g₁ g₂ : unitInterval → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (h : ∀ t, p (g₁ t) = p (g₂ t)) : g₁ 1 - g₂ 1 = g₁ 0 - g₂ 0 :=
  int_valued_const (hg₁.sub hg₂) fun t ↦ by
    obtain ⟨m, hm⟩ := p_eq_p.1 (h t)
    exact ⟨m, by rw [Pi.sub_apply, hm]; ring⟩

/-- A map `f : ℝ → ℝ` with `f (x + 1) = f x + 1` covering an injective map `h` of `S¹`
(`p (f x) = h (p x)`) is injective. -/
lemma injective_of_p_comp_eq {f : ℝ → ℝ} (hper : ∀ x, f (x + 1) = f x + 1) {h : Sph1 → Sph1}
    (hh : Function.Injective h) (hpf : ∀ x, p (f x) = h (p x)) : Function.Injective f := by
  intro x y hxy
  have : p x = p y := hh (by rw [← hpf, ← hpf, hxy])
  obtain ⟨m, hm⟩ := p_eq_p.1 this
  rw [hm, add_int_of_periodic hper] at hxy
  have hm0 : (m : ℝ) = 0 := by linarith
  rw [hm, hm0, add_zero]

/-- A continuous injective `f : ℝ → ℝ` with `f (x + 1) = f x + 1` is (the coercion of) a lift. -/
lemma exists_isLift_coe_eq {f : ℝ → ℝ} (hf : Continuous f) (hinj : Function.Injective f)
    (hper : ∀ x, f (x + 1) = f x + 1) : ∃ F : ℝ ≃o ℝ, IsLift F ∧ ⇑F = f := by
  have hmono : StrictMono f := (hf.strictMono_of_inj hinj).resolve_right fun ha ↦ by
    have := ha (show (0 : ℝ) < 0 + 1 by norm_num)
    rw [hper] at this
    linarith
  exact ⟨hmono.orderIsoOfSurjective f (surjective_of_periodic hf hper), hper, rfl⟩

/-- **Homotopy lifting.** A homeomorphism `h` of `S¹` isotopic to the identity is covered by a
continuous `f : ℝ → ℝ` with `f (x + 1) = f x + 1`, namely the end of the lifted isotopy. -/
lemma Iso.exists_continuous_lift {h : Sph1 ≃ₜ Sph1} (hh : Iso h) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f (x + 1) = f x + 1) ∧ ∀ x, p (f x) = h (p x) := by
  obtain ⟨H, h0, h1, -⟩ := hh
  let H' : C(unitInterval × ℝ, Sph1) :=
    H.comp (ContinuousMap.fst.prodMk ((⟨p, continuous_p⟩ : C(ℝ, Sph1)).comp ContinuousMap.snd))
  have H_0 : ∀ a, H' (0, a) = p (ContinuousMap.id ℝ a) := fun a ↦ h0 (p a)
  set Lh := isCoveringMap_p.liftHomotopy H' (ContinuousMap.id ℝ) H_0
  have hlifts : ∀ t x, p (Lh (t, x)) = H (t, p x) := fun t x ↦
    congrFun (isCoveringMap_p.liftHomotopy_lifts H' (ContinuousMap.id ℝ) H_0) (t, x)
  have hzero : ∀ a, Lh (0, a) = a := isCoveringMap_p.liftHomotopy_zero H' (ContinuousMap.id ℝ) H_0
  have hc : ∀ x, Continuous fun t ↦ Lh (t, x) := fun x ↦
    Lh.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨fun x ↦ Lh (1, x), Lh.continuous.comp (continuous_const.prodMk continuous_id),
    fun x ↦ ?_, fun x ↦ by rw [hlifts, h1]⟩
  have := sub_eq_sub_of_p_eq (hc (x + 1)) (hc x) fun t ↦ by
    rw [hlifts, hlifts, show x + 1 = x + ((1 : ℤ) : ℝ) by simp, p_add_int]
  simp only [hzero] at this
  show Lh (1, x + 1) = Lh (1, x) + 1
  linarith

/-- **Lifting.** A homeomorphism of `S¹` isotopic to the identity is induced by a lift. -/
theorem exists_lift {h : Sph1 ≃ₜ Sph1} (hh : Iso h) :
    ∃ F : ℝ ≃o ℝ, ∃ hF : IsLift F, desc hF = h := by
  obtain ⟨f, hfc, hper, hpf⟩ := hh.exists_continuous_lift
  obtain ⟨F, hF, rfl⟩ :=
    exists_isLift_coe_eq hfc (injective_of_p_comp_eq hper h.injective hpf) hper
  refine ⟨F, hF, Homeomorph.ext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := surjective_p y
  rw [desc_p]
  exact hpf x

/-- A continuous map on `X × ℝ` invariant under integer translations of the second variable
descends through `p` to a continuous map on `X × S¹`. -/
lemma exists_continuous_descend {X : Type*} [TopologicalSpace X] {G : X × ℝ → Sph1}
    (hG : Continuous G) (hGper : ∀ t x (m : ℤ), G (t, x + m) = G (t, x)) :
    ∃ H : X × Sph1 → Sph1, Continuous H ∧ ∀ t x, H (t, p x) = G (t, x) := by
  let H : X × Sph1 → Sph1 := fun q ↦ G (q.1, Function.surjInv surjective_p q.2)
  have hHG : ∀ t x, H (t, p x) = G (t, x) := fun t x ↦ by
    simp only [H]
    obtain ⟨m, hm⟩ := p_eq_p.1 (Function.surjInv_eq surjective_p (p x))
    rw [hm, hGper]
  have hq : IsOpenQuotientMap (Prod.map (id : X → X) p) :=
    IsOpenQuotientMap.prodMap .id (.of_isOpenMap_isQuotientMap isCoveringMap_p.isOpenMap
      isQuotientMap_p)
  refine ⟨H, ?_, hHG⟩
  rw [← hq.continuous_comp_iff]
  have : H ∘ Prod.map id p = G := funext fun q ↦ hHG q.1 q.2
  rw [this]
  exact hG

/-- For `t ∈ [0, 1]` and strictly monotone `F`, the map `x ↦ (1 - t) x + t F x` is strictly
monotone. -/
lemma strictMono_one_sub_mul_add_mul {F : ℝ → ℝ} (hF : StrictMono F) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : StrictMono fun x ↦ (1 - t) * x + t * F x := fun a b hab ↦ by
  have hF' := hF hab
  rcases h1.lt_or_eq with h1 | h1
  · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hab), mul_nonneg h0 (sub_nonneg.2 hF'.le)]
  · rw [h1]; simp only [sub_self, zero_mul, zero_add, one_mul]; exact hF'

/-- If `F (x + 1) = F x + 1`, the same holds for `x ↦ (1 - t) x + t F x`. -/
lemma one_sub_mul_add_mul_add_one {F : ℝ → ℝ} (hF : ∀ x, F (x + 1) = F x + 1) (t x : ℝ) :
    (1 - t) * (x + 1) + t * F (x + 1) = (1 - t) * x + t * F x + 1 := by
  rw [hF]; ring

/-- For a lift `F` and `t ∈ [0, 1]`, the map `x ↦ (1 - t) x + t F x` is again (the coercion of) a
lift. -/
lemma IsLift.exists_isLift_one_sub_mul_add_mul {F : ℝ ≃o ℝ} (hF : IsLift F) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : ∃ G : ℝ ≃o ℝ, IsLift G ∧ ⇑G = fun x ↦ (1 - t) * x + t * F x :=
  exists_isLift_coe_eq (by fun_prop) (strictMono_one_sub_mul_add_mul F.strictMono h0 h1).injective
    (one_sub_mul_add_mul_add_one hF t)

/-- A map of `S¹` covered by a lift `G` (`H (p x) = p (G x)`) is bijective: it is `desc hG`. -/
lemma bijective_of_comp_p_eq {G : ℝ ≃o ℝ} (hG : IsLift G) {H : Sph1 → Sph1}
    (h : ∀ x, H (p x) = p (G x)) : Function.Bijective H := by
  have hE : H = desc hG := funext fun y ↦ by
    obtain ⟨x, rfl⟩ := surjective_p y
    rw [desc_p, h]
  exact hE ▸ (desc hG).bijective

/-- **Isotopy.** The homeomorphism induced by a lift is isotopic to the identity (through
`(1 - t) x + t F x`). -/
theorem iso_desc {F : ℝ ≃o ℝ} (hF : IsLift F) : Iso (desc hF) := by
  let Ft : ℝ → ℝ → ℝ := fun t x ↦ (1 - t) * x + t * F x
  have hFt_per : ∀ t x, Ft t (x + 1) = Ft t x + 1 := one_sub_mul_add_mul_add_one hF
  obtain ⟨H, hHc, hHG⟩ := exists_continuous_descend (X := unitInterval)
    (G := fun q ↦ p (Ft q.1 q.2)) (continuous_p.comp (by
      simp only [Ft]
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        continuous_snd).add
        ((continuous_subtype_val.comp continuous_fst).mul (F.continuous.comp continuous_snd))))
    fun t x m ↦ by simp only; rw [add_int_of_periodic (hFt_per t) m x, p_add_int]
  refine ⟨⟨H, hHc⟩, fun y ↦ ?_, fun y ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := surjective_p y
    show H (0, p x) = p x
    rw [hHG]; simp [Ft]
  · obtain ⟨x, rfl⟩ := surjective_p y
    show H (1, p x) = desc hF (p x)
    rw [hHG, desc_p]; simp [Ft]
  · obtain ⟨G, hG, hGF⟩ := hF.exists_isLift_one_sub_mul_add_mul t.2.1 t.2.2
    exact bijective_of_comp_p_eq hG fun x ↦ by rw [hGF]; exact hHG t x

end Desc

end HomeoCircle
