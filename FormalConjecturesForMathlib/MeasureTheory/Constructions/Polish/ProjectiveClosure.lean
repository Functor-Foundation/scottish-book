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

public import FormalConjecturesForMathlib.MeasureTheory.Constructions.Polish.Projective

/-!
# Closure properties of the projective classes

Each class `Σ¹ₙ` is closed under finite intersections and unions and under projections along
the Baire space; consequently projective sets in a pseudo-metrizable space form a Boolean algebra,
and the projection of a projective subset of `X × Y`, with `Y` Polish, is projective.

## Main statements

* `MeasureTheory.inter_union_mem_projectiveSigma`: `Σ¹ₙ` is closed under `∩` and `∪`; for `∩` two
  projections are merged into one (`MeasureTheory.NatSeqInterleave.image_fst_inter_image_fst`)
  along continuous maps (`MeasureTheory.NatSeqInterleave.continuous_prodMk_evenPart`,
  `MeasureTheory.NatSeqInterleave.continuous_prodMk_oddPart`).
* `MeasureTheory.image_fst_mem_projectiveSigma`: `Σ¹ₙ` is closed under projections along `ℕ → ℕ`.
* `MeasureTheory.IsProjective.inter`, `.union`, `.diff`, `.image_fst`, `.forall_snd`.

## References

* A. S. Kechris, *Classical descriptive set theory*, Springer (1995), 37.1.
-/

@[expose] public section

open Set

namespace MeasureTheory

universe u

namespace NatSeqInterleave

/-- The even coordinates of a point of the Baire space. -/
def evenPart (a : ℕ → ℕ) : ℕ → ℕ := fun k ↦ a (2 * k)

/-- The odd coordinates of a point of the Baire space. -/
def oddPart (a : ℕ → ℕ) : ℕ → ℕ := fun k ↦ a (2 * k + 1)

/-- Interleaving two points of the Baire space. -/
def interleave (b c : ℕ → ℕ) : ℕ → ℕ := fun k ↦ if k % 2 = 0 then b (k / 2) else c (k / 2)

theorem continuous_evenPart : Continuous evenPart := continuous_pi fun _ ↦ continuous_apply _

theorem continuous_oddPart : Continuous oddPart := continuous_pi fun _ ↦ continuous_apply _

@[simp] theorem evenPart_interleave (b c : ℕ → ℕ) : evenPart (interleave b c) = b := by
  funext k; simp [evenPart, interleave]

@[simp] theorem oddPart_interleave (b c : ℕ → ℕ) : oddPart (interleave b c) = c := by
  funext k
  simp only [oddPart, interleave]
  rw [if_neg (by omega)]
  congr 1; omega

/-- Pairing a point with the even coordinates of a point of the Baire space is continuous. -/
theorem continuous_prodMk_evenPart {X : Type*} [TopologicalSpace X] :
    Continuous fun p : X × (ℕ → ℕ) ↦ (p.1, evenPart p.2) :=
  continuous_fst.prodMk (continuous_evenPart.comp continuous_snd)

/-- Pairing a point with the odd coordinates of a point of the Baire space is continuous. -/
theorem continuous_prodMk_oddPart {X : Type*} [TopologicalSpace X] :
    Continuous fun p : X × (ℕ → ℕ) ↦ (p.1, oddPart p.2) :=
  continuous_fst.prodMk (continuous_oddPart.comp continuous_snd)

/-- The intersection of two projections along the Baire space is a single projection: the two
witnesses are coded into the even and the odd coordinates. -/
theorem image_fst_inter_image_fst {X : Type*} (t₁ t₂ : Set (X × (ℕ → ℕ))) :
    Prod.fst '' t₁ ∩ Prod.fst '' t₂ =
      Prod.fst '' ((fun p : X × (ℕ → ℕ) ↦ (p.1, evenPart p.2)) ⁻¹' t₁ ∩
        (fun p : X × (ℕ → ℕ) ↦ (p.1, oddPart p.2)) ⁻¹' t₂) := by
  ext x
  constructor
  · rintro ⟨⟨⟨x, b⟩, hb, rfl⟩, ⟨⟨x', c⟩, hc, hx'⟩⟩
    simp only at hx'
    subst hx'
    exact ⟨(x', interleave b c), ⟨by simpa using hb, by simpa using hc⟩, rfl⟩
  · rintro ⟨⟨x, a⟩, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩

end NatSeqInterleave

open NatSeqInterleave

/-- `Σ¹ₙ` is closed under binary intersections and unions. -/
theorem inter_union_mem_projectiveSigma (n : ℕ) :
    ∀ {X : Type u} [TopologicalSpace X] {s t : Set X}, s ∈ projectiveSigma n X →
      t ∈ projectiveSigma n X → s ∩ t ∈ projectiveSigma n X ∧ s ∪ t ∈ projectiveSigma n X := by
  induction n with
  | zero =>
    rintro X _ s t ⟨t₁, h₁, rfl⟩ ⟨t₂, h₂, rfl⟩
    refine ⟨⟨_, (h₁.preimage continuous_prodMk_evenPart).inter
      (h₂.preimage continuous_prodMk_oddPart), (image_fst_inter_image_fst t₁ t₂).symm⟩,
      ⟨t₁ ∪ t₂, h₁.union h₂, image_union _ _ _⟩⟩
  | succ n ih =>
    rintro X _ s t ⟨t₁, h₁, rfl⟩ ⟨t₂, h₂, rfl⟩
    refine ⟨⟨_, ?_, (image_fst_inter_image_fst t₁ t₂).symm⟩, ⟨t₁ ∪ t₂, ?_, image_union _ _ _⟩⟩
    · rw [compl_inter, ← preimage_compl, ← preimage_compl]
      exact (ih (preimage_mem_projectiveSigma n continuous_prodMk_evenPart h₁)
        (preimage_mem_projectiveSigma n continuous_prodMk_oddPart h₂)).2
    · rw [compl_union]
      exact (ih h₁ h₂).1

/-- The projection along the Baire space of a `Σ¹ₙ` set is `Σ¹ₙ`. -/
theorem image_fst_mem_projectiveSigma {X : Type u} [TopologicalSpace X] {n : ℕ}
    {s : Set (X × (ℕ → ℕ))} (hs : s ∈ projectiveSigma n (X × (ℕ → ℕ))) :
    Prod.fst '' s ∈ projectiveSigma n X := by
  set h : X × (ℕ → ℕ) → (X × (ℕ → ℕ)) × (ℕ → ℕ) := fun p ↦ ((p.1, evenPart p.2), oddPart p.2)
  have hh : Continuous h :=
    (continuous_fst.prodMk (continuous_evenPart.comp continuous_snd)).prodMk
      (continuous_oddPart.comp continuous_snd)
  have key : ∀ t : Set ((X × (ℕ → ℕ)) × (ℕ → ℕ)),
      Prod.fst '' (Prod.fst '' t) = Prod.fst '' (h ⁻¹' t) := by
    intro t
    ext x
    constructor
    · rintro ⟨_, ⟨⟨⟨x, b⟩, c⟩, hq, rfl⟩, rfl⟩
      exact ⟨(x, interleave b c), by simpa [h] using hq, rfl⟩
    · rintro ⟨⟨x, a⟩, ha, rfl⟩
      exact ⟨_, ⟨_, ha, rfl⟩, rfl⟩
  cases n with
  | zero =>
    obtain ⟨t, ht, rfl⟩ := hs
    exact ⟨_, ht.preimage hh, (key t).symm⟩
  | succ n =>
    obtain ⟨t, ht, rfl⟩ := hs
    refine ⟨h ⁻¹' t, ?_, (key t).symm⟩
    rw [← preimage_compl]
    exact preimage_mem_projectiveSigma n hh ht

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]

theorem IsProjective.inter {s t : Set X} (hs : IsProjective s) (ht : IsProjective t) :
    IsProjective (s ∩ t) :=
  let ⟨n, hn, hm⟩ := hs.exists_mem_projectiveSigma₂ ht
  ⟨n, (inter_union_mem_projectiveSigma n hn hm).1⟩

theorem IsProjective.union {s t : Set X} (hs : IsProjective s) (ht : IsProjective t) :
    IsProjective (s ∪ t) :=
  let ⟨n, hn, hm⟩ := hs.exists_mem_projectiveSigma₂ ht
  ⟨n, (inter_union_mem_projectiveSigma n hn hm).2⟩

theorem IsProjective.diff {s t : Set X} (hs : IsProjective s) (ht : IsProjective t) :
    IsProjective (s \ t) :=
  hs.inter ht.compl

omit [TopologicalSpace.PseudoMetrizableSpace X] in
/-- The projection of a projective subset of `X × Y`, with `Y` Polish, is projective. -/
theorem IsProjective.image_fst [TopologicalSpace Y] [PolishSpace Y] {s : Set (X × Y)}
    (hs : IsProjective s) : IsProjective (Prod.fst '' s) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · have : s = ∅ := eq_empty_of_forall_notMem fun p _ ↦ hY.elim p.2
    simp [this]
  obtain ⟨g, hg, hgs⟩ := PolishSpace.exists_nat_nat_continuous_surjective Y
  obtain ⟨n, hn⟩ := hs
  have hc : Continuous (Prod.map (id : X → X) g) := continuous_id.prodMap hg
  refine ⟨n, ?_⟩
  have : Prod.fst '' s = Prod.fst '' (Prod.map id g ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      obtain ⟨a, rfl⟩ := hgs y
      exact ⟨(x, a), hxy, rfl⟩
    · rintro ⟨⟨x, a⟩, ha, rfl⟩
      exact ⟨_, ha, rfl⟩
  rw [this]
  exact image_fst_mem_projectiveSigma (preimage_mem_projectiveSigma n hc hn)

omit [TopologicalSpace.PseudoMetrizableSpace X] in
/-- Universal quantification along a Polish space preserves projectivity. -/
theorem IsProjective.forall_snd [TopologicalSpace Y] [PolishSpace Y] {s : Set (X × Y)}
    (hs : IsProjective s) : IsProjective {x | ∀ y, (x, y) ∈ s} := by
  have : {x | ∀ y, (x, y) ∈ s} = (Prod.fst '' sᶜ)ᶜ := by
    ext x
    simp
  rw [this]
  exact hs.compl.image_fst.compl

end MeasureTheory
