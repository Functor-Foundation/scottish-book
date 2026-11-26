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
import FormalConjectures.ScottishBook.«142»

/-!
# Scottish Book Problem 142: every group is the automorphism group of a binary relation

Proof of `ScottishBook142.scottish_book_142` (Birkhoff's theorem, with our own construction). Take
the Cayley graph of `G` with an edge `x → x g` of colour `g`, and encode colours by one relation:
`Z` consists of vertices `v x`, labels `l g` and middle points `m x g`, with
`v x → v x` (loops mark the vertices), `v x → m x g → v (x g)`, `l g → m x g`, and `l g → l h` for
`g < h` in a well-order of `G`. A permutation carrying `X` into itself keeps the three kinds apart
(vertices have loops; `m x g` is a successor of `v x`, `l g` a predecessor of `m 1 g`; injectivity
excludes the remaining cases), induces a strictly monotone bijection of the well-ordered labels,
hence the identity (well-orders are rigid), so it maps `m x g` to `m (β x) g` with
`β (x g) = β x g`, i.e. it is left multiplication by `β 1`. Automorphisms are a special case, so
this gives both `scottish_book_142` and the variant `into`.
-/

open ScottishBook142

universe u

namespace Funktor.ScottishBook142

/-- Vertices, labels and middle points. -/
inductive Z (G : Type u) : Type u
  | v : G → Z G
  | l : G → Z G
  | m : G → G → Z G

variable {G : Type u} [Group G]

/-- The relation. -/
def R : Z G → Z G → Prop
  | .v x, .v y => x = y
  | .v x, .m y _ => y = x
  | .m x g, .v y => y = x * g
  | .l g, .m _ h => h = g
  | .l g, .l h => WellOrderingRel g h
  | _, _ => False

variable (G) in
/-- The relation as a set of pairs. -/
def X : Set (Z G × Z G) := {p | R p.1 p.2}

lemma mem_autRel {f : Equiv.Perm (Z G)} : f ∈ autRel (X G) ↔ ∀ z w, R (f z) (f w) ↔ R z w :=
  ⟨fun h z w ↦ h (z, w), fun h p ↦ h p.1 p.2⟩

/-- Left multiplication by `a`. -/
def act (a : G) : Z G → Z G
  | .v x => .v (a * x)
  | .l g => .l g
  | .m x g => .m (a * x) g

lemma act_mul (a b : G) (z : Z G) : act (a * b) z = act a (act b z) := by
  cases z <;> simp [act, mul_assoc]

lemma act_one (z : Z G) : act 1 z = z := by
  cases z <;> simp [act]

/-- Left multiplication as a permutation. -/
def actPerm (a : G) : Equiv.Perm (Z G) where
  toFun := act a
  invFun := act a⁻¹
  left_inv z := by rw [← act_mul, inv_mul_cancel, act_one]
  right_inv z := by rw [← act_mul, mul_inv_cancel, act_one]

lemma R_act (a : G) (z w : Z G) : R (act a z) (act a w) ↔ R z w := by
  cases z <;> cases w <;> simp [act, R, mul_assoc]

/-- The action of `G`. -/
def hom : G →* autRel (X G) where
  toFun a := ⟨actPerm a, mem_autRel.mpr fun z w ↦ R_act a z w⟩
  map_one' := Subtype.ext (Equiv.ext act_one)
  map_mul' a b := Subtype.ext (Equiv.ext (act_mul a b))

lemma not_R_l_l (g : G) : ¬ R (Z.l g) (Z.l g) := irrefl (r := WellOrderingRel) g

/- ### Permutations carrying `X` into itself are left multiplications -/

section Into

variable (f : Equiv.Perm (Z G)) (hf : ∀ z w, R z w → R (f z) (f w))
include hf

lemma into_maps_v (x : G) : ∃ y, f (.v x) = .v y := by
  have h0 := hf (.v x) (.v x) rfl
  rcases h : f (.v x) with y | g | ⟨y, g⟩
  · exact ⟨y, rfl⟩
  · rw [h] at h0
    exact absurd h0 (not_R_l_l g)
  · rw [h] at h0
    simp [R] at h0

lemma into_maps_m (x g y : G) (hy : f (.v x) = .v y) : ∃ h, f (.m x g) = .m y h := by
  have h0 := hf (.v x) (.m x g) rfl
  rw [hy] at h0
  rcases h : f (.m x g) with y' | g' | ⟨y', h'⟩
  · rw [h] at h0
    simp only [R] at h0
    subst h0
    exact absurd (f.injective (h.trans hy.symm)) (by simp)
  · rw [h] at h0
    exact h0.elim
  · rw [h] at h0
    simp only [R] at h0
    exact ⟨h', by rw [h0]⟩

lemma into_maps_l (g : G) : ∃ g', f (.l g) = .l g' := by
  obtain ⟨y, hy⟩ := into_maps_v f hf 1
  obtain ⟨h, hh⟩ := into_maps_m f hf 1 g y hy
  have h0 := hf (.l g) (.m 1 g) rfl
  rw [hh] at h0
  rcases hl : f (.l g) with a | g' | ⟨a, k⟩
  · rw [hl] at h0
    simp only [R] at h0
    subst h0
    exact absurd (f.injective (hl.trans hy.symm)) (by simp)
  · exact ⟨g', rfl⟩
  · rw [hl] at h0
    exact h0.elim

/-- A permutation carrying `X` into itself is a left multiplication. -/
lemma into_eq_act : ∃ a : G, ∀ z, f z = act a z := by
  choose β hβ using into_maps_v f hf
  choose τ hτ using fun x g ↦ into_maps_m f hf x g (β x) (hβ x)
  choose σ hσ using into_maps_l f hf
  have hσsurj : Function.Surjective σ := fun h ↦ by
    rcases hz : f.symm (.l h) with x | g | ⟨x, g⟩ <;>
      have := congrArg f hz <;> simp [hβ, hσ, hτ] at this
    exact ⟨g, this.symm⟩
  let e : (WellOrderingRel : G → G → Prop) ≃r WellOrderingRel :=
    .ofSurjective (.ofMonotone σ fun g h hgh ↦ by simpa [hσ, R] using hf (.l g) (.l h) hgh) hσsurj
  have hσid : ∀ g, σ g = g := InitialSeg.eq e.toInitialSeg (InitialSeg.refl _)
  have hτid : ∀ x g, τ x g = g := fun x g ↦ by
    simpa [hσ, hτ, hσid, R] using hf (.l g) (.m x g) rfl
  have hβmul : ∀ x g, β (x * g) = β x * g := fun x g ↦ by
    simpa [hτ, hτid, hβ, R, eq_comm] using hf (.m x g) (.v (x * g)) rfl
  refine ⟨β 1, fun z ↦ ?_⟩
  cases z with
  | v x => rw [hβ, act, ← hβmul, one_mul]
  | l g => rw [hσ, hσid, act]
  | m x g => rw [hτ, hτid, act, ← hβmul, one_mul]

end Into

lemma hom_injective : Function.Injective (hom (G := G)) := by
  refine (injective_iff_map_eq_one _).mpr fun a ha ↦ ?_
  have := congrArg (fun φ : autRel (X G) ↦ (φ : Equiv.Perm (Z G)) (.v 1)) ha
  simpa [hom, actPerm, act] using this

lemma hom_surjective : Function.Surjective (hom (G := G)) := by
  rintro ⟨f, hf⟩
  obtain ⟨a, ha⟩ := into_eq_act f fun z w ↦ (mem_autRel.mp hf z w).mpr
  exact ⟨a, Subtype.ext (Equiv.ext fun z ↦ (ha z).symm)⟩

theorem scottish_book_142 : type_of% ScottishBook142.scottish_book_142 := by
  intro G _
  exact ⟨Z G, X G, ⟨MulEquiv.ofBijective hom ⟨hom_injective, hom_surjective⟩⟩⟩

lemma into_iff (f : Equiv.Perm (Z G)) :
    (∀ p ∈ X G, (f p.1, f p.2) ∈ X G) ↔ f ∈ autRel (X G) := by
  refine ⟨fun hf ↦ ?_, fun hf p hp ↦ (hf p).mpr hp⟩
  obtain ⟨a, ha⟩ := into_eq_act f (fun z w h ↦ hf (z, w) h)
  exact mem_autRel.mpr fun z w ↦ by rw [ha, ha]; exact R_act a z w

theorem scottish_book_142_into : type_of% ScottishBook142.scottish_book_142.variants.into := by
  intro G _
  exact ⟨Z G, X G, Set.ext into_iff, ⟨MulEquiv.ofBijective hom ⟨hom_injective, hom_surjective⟩⟩⟩

end Funktor.ScottishBook142
