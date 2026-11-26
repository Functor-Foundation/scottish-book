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
import FormalConjectures.ScottishBook.«135»
import FormalConjecturesForMathlib.Topology.Homotopy.SphereLift

/-!
# Scottish Book Problem 135: non-unicoherence and local homeomorphisms

Proof of `ScottishBook135.scottish_book_135` (no, after Marty 1937: a sphere and an ellipsoid
touching it at the poles, with antipodal points identified). Our own realization and proof.

* `X ⊆ ℝ³` is the unit sphere together with the ellipsoid `ψ(S²)`, `ψ = diag(2, 2, 1)`; they meet
  exactly at the poles `±N` (`eq_pole`). `X` is a compact, connected, locally connected (a quotient
  of two spheres) continuum, and it is not unicoherent: the two surfaces meet in two points.
* `f = F|X`, where `F(v) = (vᵢ vⱼ)ᵢⱼ` is the Veronese map: `F v = F w ↔ w = ±v`. `f` is a local
  homeomorphism (injective on `{v : ⟪v, x⟫ > 0}`; the image of an open `W` is the complement of the
  image of the compact set of `v` with `v, -v ∉ W`). Its image `Y` is two projective planes with a
  common point.
* `lift_Y`: every map `Y → S¹` lifts to `ℝ`. On each sphere the composed map is even, it has an even
  lift (library `SphereLift.exists_even_lift`), the two lifts are matched at the pole, and the lift
  descends along the quotient map from two spheres to `Y`.
* `unicoherent_of_lifts`: a connected metric space all of whose maps to the circle lift is
  unicoherent (library `SphereLift`, the argument of Problem 46 in general).
-/

open Set Metric Topology

namespace Funktor.ScottishBook135

open SphereLift

open _root_.ScottishBook135 in
/-- **Unicoherence from lifting** (library `SphereLift.isConnected_inter_of_lifts`). -/
theorem unicoherent_of_lifts {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
    (hlift : ∀ h : C(Y, Circle), ∃ g : Y → ℝ, Continuous g ∧ ∀ y, Circle.exp (g y) = h y) :
    IsUnicoherent (univ : Set Y) :=
  ⟨isConnected_univ, fun _ _ hAc hBc hA hB hAB ↦ isConnected_inter_of_lifts hlift hAc hBc hA hB hAB⟩


/-- Euclidean `ℝ³`. -/
abbrev V := EuclideanSpace ℝ (Fin 3)

lemma rank_V : 3 ≤ Module.rank ℝ V := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; simp

lemma norm_sq_V (v : V) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp

lemma mem_S1 {v : V} : v ∈ sphere (0 : V) 1 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← norm_sq_V]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have h0 := norm_nonneg v
    nlinarith [sq_nonneg (‖v‖ - 1), sq_nonneg (‖v‖ + 1)]

/-- The linear map `diag(2, 2, 1)`: the sphere goes to an ellipsoid touching it at the poles. -/
noncomputable def ψ (v : V) : V := !₂[2 * v 0, 2 * v 1, v 2]

lemma ψ_apply (v : V) : ψ v 0 = 2 * v 0 ∧ ψ v 1 = 2 * v 1 ∧ ψ v 2 = v 2 := by simp [ψ]

lemma continuous_ψ : Continuous ψ := by unfold ψ; fun_prop

lemma ψ_neg (v : V) : ψ (-v) = -ψ v := by
  ext i; fin_cases i <;> simp [ψ]

lemma ψ_injective : Function.Injective ψ := fun v w h ↦ by
  have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h; have h2 := congrArg (· 2) h
  simp only [ψ] at h0 h1 h2
  simp at h0 h1 h2
  ext i; fin_cases i <;> simp <;> linarith

/-- The north pole. -/
noncomputable def N : V := !₂[0, 0, 1]

lemma N_mem : N ∈ sphere (0 : V) 1 := by rw [mem_S1]; simp [N]

lemma ψ_N : ψ N = N := by ext i; fin_cases i <;> simp [ψ, N]

/-- The only points of the sphere sent by `ψ` into the sphere are the poles. -/
lemma eq_pole {x : V} (hx : x ∈ sphere (0 : V) 1) (hψ : ψ x ∈ sphere (0 : V) 1) :
    x = N ∨ x = -N := by
  rw [mem_S1] at hx hψ
  obtain ⟨a0, a1, a2⟩ := ψ_apply x
  rw [a0, a1, a2] at hψ
  have e0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have e1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have e2 : x 2 ^ 2 = 1 := by rw [e0, e1] at hx; linarith
  have e3 : (x 2 - 1) * (x 2 + 1) = 0 := by linear_combination e2
  rcases mul_eq_zero.1 e3 with h | h
  · replace h : x 2 = 1 := by linarith
    left; ext i; fin_cases i <;> simp [N, e0, e1, h]
  · replace h : x 2 = -1 := by linarith
    right; ext i; fin_cases i <;> simp [N, e0, e1, h]

/-- The Veronese map: `v ↦ (vᵢ vⱼ)`. -/
def F (v : V) : Fin 3 → Fin 3 → ℝ := fun i j ↦ v i * v j

lemma continuous_F : Continuous F := by unfold F; fun_prop

lemma F_neg (v : V) : F (-v) = F v := by
  funext i j; simp [F]

lemma F_eq {v w : V} (h : F v = F w) : w = v ∨ w = -v := by
  have hij : ∀ i j, v i * v j = w i * w j := fun i j ↦ congrFun (congrFun h i) j
  by_cases hv : v = 0
  · left
    subst hv
    ext i
    have := hij i i
    simp at this
    simpa using this
  · obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra hc; push Not at hc; exact hv (by ext i; simp [hc i])
    have hkk := hij k k
    have hsq : w k = v k ∨ w k = -v k := by
      rcases mul_self_eq_mul_self_iff.1 hkk.symm with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases hsq with hs | hs
    · left; ext j
      have := hij k j
      rw [hs] at this
      exact (mul_left_cancel₀ hk this).symm
    · right; ext j
      have := hij k j
      rw [hs] at this
      simp only [PiLp.neg_apply]
      have : v k * v j = v k * (-w j) := by rw [this]; ring
      have := mul_left_cancel₀ hk this
      linarith

/-- The two surfaces and their images. -/
def S2 : Set V := ψ '' sphere 0 1
def X : Set V := sphere 0 1 ∪ S2
def Y : Set (Fin 3 → Fin 3 → ℝ) := F '' X

/-- The parametrization of `Y` by two copies of the sphere. -/
noncomputable def π : Sph V ⊕ Sph V → ↥Y :=
  Sum.elim (fun x ↦ ⟨F x, x, Or.inl x.2, rfl⟩) (fun x ↦ ⟨F (ψ x), ψ x, Or.inr ⟨x, x.2, rfl⟩, rfl⟩)

lemma continuous_π : Continuous π :=
  Continuous.sumElim ((continuous_F.comp continuous_subtype_val).subtype_mk _)
    ((continuous_F.comp (continuous_ψ.comp continuous_subtype_val)).subtype_mk _)

lemma surjective_π : Function.Surjective π := by
  rintro ⟨y, v, hv, rfl⟩
  rcases hv with hv | ⟨u, hu, rfl⟩
  · exact ⟨Sum.inl ⟨v, hv⟩, rfl⟩
  · exact ⟨Sum.inr ⟨u, hu⟩, rfl⟩

lemma compact_Sph : CompactSpace (Sph V) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)

lemma isQuotientMap_π : Topology.IsQuotientMap π := by
  have := compact_Sph
  exact (continuous_π.isClosedMap).isQuotientMap continuous_π surjective_π

lemma eq_or_anti {x x' : Sph V} (h : (x' : V) = x ∨ (x' : V) = -x) : x' = x ∨ x' = anti x := by
  rcases h with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

lemma π_inl (x : Sph V) : (π (Sum.inl x) : Fin 3 → Fin 3 → ℝ) = F x := rfl
lemma π_inr (x : Sph V) : (π (Sum.inr x) : Fin 3 → Fin 3 → ℝ) = F (ψ x) := rfl

/-- **Every map from `Y` to the circle lifts to `ℝ`.** -/
lemma lift_Y (h : C(↥Y, Circle)) : ∃ g : ↥Y → ℝ, Continuous g ∧ ∀ y, Circle.exp (g y) = h y := by
  classical
  set h1 : C(Sph V, Circle) := h.comp ⟨π ∘ Sum.inl, continuous_π.comp continuous_inl⟩
  set h2 : C(Sph V, Circle) := h.comp ⟨π ∘ Sum.inr, continuous_π.comp continuous_inr⟩
  have he1 : ∀ x, h1 (anti x) = h1 x := fun x ↦ by
    show h (π (Sum.inl (anti x))) = h (π (Sum.inl x))
    congr 1; apply Subtype.ext; rw [π_inl, π_inl]; exact F_neg _
  have he2 : ∀ x, h2 (anti x) = h2 x := fun x ↦ by
    show h (π (Sum.inr (anti x))) = h (π (Sum.inr x))
    congr 1; apply Subtype.ext; rw [π_inr, π_inr]; show F (ψ (-(x : V))) = _
    rw [ψ_neg, F_neg]
  obtain ⟨H1, c1, l1, ev1⟩ := exists_even_lift rank_V h1 he1
  obtain ⟨H2, c2, l2, ev2⟩ := exists_even_lift rank_V h2 he2
  set n : Sph V := ⟨N, N_mem⟩
  have hπn : π (Sum.inl n) = π (Sum.inr n) := Subtype.ext (by rw [π_inl, π_inr]; simp [n, ψ_N])
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((l1 n).trans
    ((congrArg h hπn).trans (l2 n).symm))
  set e := (k : ℝ) * (2 * Real.pi)
  set G : Sph V ⊕ Sph V → ℝ := Sum.elim H1 (fun x ↦ H2 x + e)
  have hG : Continuous G := c1.sumElim (c2.add continuous_const)
  have pole : ∀ x x' : Sph V, F x = F (ψ x') → H1 x = H2 x' + e := fun x x' hF ↦ by
    have hψ : ψ x' = x ∨ ψ x' = -x := F_eq hF
    have hx'S : ψ x' ∈ sphere (0 : V) 1 := by
      rcases hψ with h' | h'
      · rw [h']; exact x.2
      · rw [h']; exact neg_mem_sphere x.2
    have hx' : x' = n ∨ x' = anti n := eq_or_anti (eq_pole x'.2 hx'S)
    have hx : x = n ∨ x = anti n := by
      apply eq_or_anti
      rcases hx' with rfl | rfl
      · rcases hψ with h' | h'
        · left; rw [← h']; exact ψ_N
        · right; rw [show (n : V) = N from rfl, ← ψ_N, h', neg_neg]
      · rcases hψ with h' | h'
        · right; show (x : V) = -N
          rw [← h']; show ψ (-N) = -N; rw [ψ_neg, ψ_N]
        · left; show (x : V) = N
          have : ψ (-N) = -(x : V) := h'
          rw [ψ_neg, ψ_N] at this; exact neg_inj.1 this.symm
    have a : H1 x = H1 n := by rcases hx with rfl | rfl; rfl; exact ev1 n
    have b : H2 x' = H2 n := by rcases hx' with rfl | rfl; rfl; exact ev2 n
    rw [a, b, hk]
  have hfib : ∀ z z', π z = π z' → G z = G z' := by
    intro z z' hzz
    have hF := congrArg Subtype.val hzz
    rcases z with x | x <;> rcases z' with x' | x' <;>
      simp only [π_inl, π_inr] at hF <;> simp only [G, Sum.elim_inl, Sum.elim_inr]
    · rcases eq_or_anti (F_eq hF) with rfl | rfl; rfl; exact (ev1 x).symm
    · exact pole x x' hF
    · exact (pole x' x hF.symm).symm
    · have h' := F_eq hF
      have : x' = x ∨ x' = anti x := by
        apply eq_or_anti
        rcases h' with h' | h'
        · exact Or.inl (ψ_injective h')
        · right; apply ψ_injective; rw [h', ψ_neg]
      rcases this with rfl | rfl; rfl; rw [ev2 x]
  set g : ↥Y → ℝ := fun y ↦ G (Function.surjInv surjective_π y)
  have hgπ : ∀ z, g (π z) = G z := fun z ↦ hfib _ _ (Function.surjInv_eq surjective_π (π z))
  refine ⟨g, ?_, fun y ↦ ?_⟩
  · rw [isQuotientMap_π.continuous_iff]
    convert hG using 1
    funext z; exact hgπ z
  · obtain ⟨z, rfl⟩ := surjective_π y
    rw [hgπ]
    rcases z with x | x
    · exact l1 x
    · show Circle.exp (H2 x + e) = _
      rw [Circle.exp_add, l2 x, Circle.exp_int_mul_two_pi, mul_one]; rfl

/- The surface `X` and the map `f`. -/

lemma S2_mem_neg {v : V} (hv : v ∈ S2) : -v ∈ S2 := by
  obtain ⟨u, hu, rfl⟩ := hv
  exact ⟨-u, neg_mem_sphere hu, ψ_neg u⟩

lemma X_mem_neg {v : V} (hv : v ∈ X) : -v ∈ X := by
  rcases hv with hv | hv
  · exact Or.inl (neg_mem_sphere hv)
  · exact Or.inr (S2_mem_neg hv)

lemma isCompact_S2 : IsCompact S2 := (isCompact_sphere 0 1).image continuous_ψ

lemma isCompact_X : IsCompact X := (isCompact_sphere 0 1).union isCompact_S2

instance : CompactSpace ↥X := isCompact_iff_compactSpace.1 isCompact_X

lemma isConnected_S2 : IsConnected S2 :=
  (isConnected_sphere rank_V).image ψ continuous_ψ.continuousOn

instance : ConnectedSpace ↥X := isConnected_iff_connectedSpace.1 <|
  (isConnected_sphere rank_V).union ⟨N, N_mem, N, N_mem, ψ_N⟩ isConnected_S2

/-- `X` as a quotient of two spheres. -/
noncomputable def σ : Sph V ⊕ Sph V → ↥X :=
  Sum.elim (fun x ↦ ⟨x, Or.inl x.2⟩) (fun x ↦ ⟨ψ x, Or.inr ⟨x, x.2, rfl⟩⟩)

lemma continuous_σ : Continuous σ :=
  Continuous.sumElim (continuous_subtype_val.subtype_mk _)
    ((continuous_ψ.comp continuous_subtype_val).subtype_mk _)

lemma surjective_σ : Function.Surjective σ := by
  rintro ⟨v, hv | ⟨u, hu, rfl⟩⟩
  · exact ⟨Sum.inl ⟨v, hv⟩, rfl⟩
  · exact ⟨Sum.inr ⟨u, hu⟩, rfl⟩

instance : LocallyConnectedSpace ↥X := by
  have := compact_Sph
  have : LocallyPathConnectedSpace ↥X :=
    ((continuous_σ.isClosedMap).isQuotientMap continuous_σ surjective_σ).locallyPathConnectedSpace
  infer_instance

open _root_.ScottishBook135 in
/-- `X` is not unicoherent: the sphere and the ellipsoid meet in the two poles. -/
lemma not_unicoherent_X : ¬ IsUnicoherent (univ : Set ↥X) := by
  rintro ⟨-, hU⟩
  set A : Set ↥X := (↑) ⁻¹' sphere (0 : V) 1
  set B : Set ↥X := (↑) ⁻¹' S2
  have hA : IsConnected A := by
    have : A = range (fun x : Sph V ↦ (⟨x, Or.inl x.2⟩ : ↥X)) := by
      ext v; constructor
      · intro hv; exact ⟨⟨v, hv⟩, rfl⟩
      · rintro ⟨x, rfl⟩; exact x.2
    rw [this]
    have : ConnectedSpace (Sph V) := isConnected_iff_connectedSpace.1 (isConnected_sphere rank_V)
    exact isConnected_range (continuous_subtype_val.subtype_mk _)
  have hB : IsConnected B := by
    have : B = range (fun x : Sph V ↦ (⟨ψ x, Or.inr ⟨x, x.2, rfl⟩⟩ : ↥X)) := by
      ext v; constructor
      · rintro ⟨u, hu, hv⟩; exact ⟨⟨u, hu⟩, Subtype.ext hv⟩
      · rintro ⟨x, rfl⟩; exact ⟨x, x.2, rfl⟩
    rw [this]
    have : ConnectedSpace (Sph V) := isConnected_iff_connectedSpace.1 (isConnected_sphere rank_V)
    exact isConnected_range ((continuous_ψ.comp continuous_subtype_val).subtype_mk _)
  have hAB : A ∪ B = univ := by
    ext v; simp only [mem_union, mem_univ, iff_true]; exact v.2
  have h := hU A B ((isClosed_sphere).preimage continuous_subtype_val)
    (isCompact_S2.isClosed.preimage continuous_subtype_val) hA hB hAB
  -- the third coordinate on `A ∩ B` takes exactly the values `±1`
  have hval : ∀ v ∈ A ∩ B, (v : V) 2 = 1 ∨ (v : V) 2 = -1 := by
    rintro v ⟨hvA, u, hu, hvu⟩
    have hψ : ψ u ∈ sphere (0 : V) 1 := hvu ▸ hvA
    rcases eq_pole hu hψ with rfl | rfl
    · left; rw [← hvu, ψ_N]; simp [N]
    · right; rw [← hvu, ψ_neg, ψ_N]; simp [N]
  have hN : (⟨N, Or.inl N_mem⟩ : ↥X) ∈ A ∩ B := ⟨N_mem, N, N_mem, ψ_N⟩
  have hmN : (⟨-N, Or.inl (neg_mem_sphere N_mem)⟩ : ↥X) ∈ A ∩ B :=
    ⟨neg_mem_sphere N_mem, -N, neg_mem_sphere N_mem,
      by rw [ψ_neg, ψ_N]⟩
  have hI := h.isPreconnected.image (fun v : ↥X ↦ (v : V) 2)
    ((continuous_apply 2).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).continuousOn
  obtain ⟨v, hv, hv0⟩ := hI.Icc_subset ⟨_, hmN, rfl⟩ ⟨_, hN, rfl⟩
    (show (0 : ℝ) ∈ Icc ((-N : V) 2) (N 2) by simp [N])
  rcases hval v hv with h' | h' <;> simp only [h'] at hv0 <;> norm_num at hv0

/-- The local homeomorphism `X → Y`. -/
def f : ↥X → ↥Y := fun v ↦ ⟨F v, v, v.2, rfl⟩

lemma continuous_f : Continuous f := (continuous_F.comp continuous_subtype_val).subtype_mk _

lemma surjective_f : Function.Surjective f := by
  rintro ⟨y, v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩

/-- Negation on `X`. -/
def negX : ↥X → ↥X := fun v ↦ ⟨-v, X_mem_neg v.2⟩

lemma continuous_negX : Continuous negX := (continuous_neg.comp continuous_subtype_val).subtype_mk _

lemma X_ne_zero (v : ↥X) : (v : V) ≠ 0 := by
  rcases v.2 with h | ⟨u, hu, hv⟩
  · intro h0; rw [h0] at h; simp at h
  · intro h0
    have : ψ u = ψ 0 := by rw [hv, h0]; ext i; fin_cases i <;> simp [ψ]
    rw [ψ_injective this] at hu; simp at hu

lemma f_eq {v w : ↥X} (h : f v = f w) : w = v ∨ w = negX v := by
  rcases F_eq (congrArg Subtype.val h) with h' | h'
  · exact Or.inl (Subtype.ext h')
  · exact Or.inr (Subtype.ext h')

/-- The image of an open set of `X` under `f` is open. -/
lemma isOpenMap_f : IsOpenMap f := by
  intro W hW
  set K : Set ↥X := {v | v ∉ W ∧ negX v ∉ W}
  have hK : IsClosed K := hW.isClosed_compl.inter (hW.preimage continuous_negX).isClosed_compl
  have hfK : IsClosed (f '' K) := (hK.isCompact.image continuous_f).isClosed
  have : f '' W = (f '' K)ᶜ := by
    ext y
    obtain ⟨v, rfl⟩ := surjective_f y
    constructor
    · rintro ⟨w, hw, hwv⟩ ⟨k, ⟨hk1, hk2⟩, hkv⟩
      rcases f_eq (hkv.trans hwv.symm) with h | h
      · exact hk1 (h ▸ hw)
      · exact hk2 (h ▸ hw)
    · intro hv
      by_contra hvW
      apply hv
      refine ⟨v, ⟨fun h ↦ hvW ⟨v, h, rfl⟩, fun h ↦ hvW ⟨negX v, h, ?_⟩⟩, rfl⟩
      exact Subtype.ext (by simp [f, negX, F_neg])
  rw [this]
  exact hfK.isOpen_compl

/-- `f` is a local homeomorphism: injective on the open half `⟪v, x⟫ > 0` around each `x`. -/
lemma isLocalHomeomorph_f : IsLocalHomeomorph f := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  set U : Set ↥X := {v | 0 < inner ℝ (v : V) (x : V)}
  have hUo : IsOpen U := isOpen_lt continuous_const
    ((continuous_subtype_val.inner continuous_const))
  have hxU : x ∈ U := by
    show 0 < inner ℝ (x : V) (x : V)
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 (X_ne_zero x)) 2
  refine ⟨U, hUo.mem_nhds hxU, ?_⟩
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_f.comp continuous_subtype_val) (fun a b hab ↦ ?_) ?_
  · rcases f_eq hab with h | h
    · exact (Subtype.ext h.symm)
    · exfalso
      have ha := a.2
      have hb := b.2
      simp only [U, mem_ofPred_eq] at ha hb
      rw [h] at hb
      simp only [negX, inner_neg_left] at hb
      linarith
  · intro W hW
    have : (U.domRestrict f) '' W = f '' ((↑) '' W) := by
      ext y; simp [Set.domRestrict]
    rw [this]
    exact isOpenMap_f _ (hUo.isOpenMap_subtype_val W hW)

instance : ConnectedSpace ↥Y := surjective_f.connectedSpace continuous_f

open _root_.ScottishBook135 in
/-- **Problem 135** (Marty's example): non-unicoherence is not preserved by local homeomorphisms. -/
theorem scottish_book_135 : type_of% ScottishBook135.scottish_book_135 := by
  intro H
  exact H ↥X ↥Y f isLocalHomeomorph_f surjective_f not_unicoherent_X (unicoherent_of_lifts lift_Y)

end Funktor.ScottishBook135
