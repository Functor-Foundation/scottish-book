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
import FormalConjectures.ScottishBook.«31»

/-!
# Scottish Book Problem 31: the literal reading

Proof of `ScottishBook31.scottish_book_31`: in the trivial group the conjugacy class of the
identity is the whole (nonempty, compact, hence Baire) space, which is not meagre.

Proof of `ScottishBook31.scottish_book_31.variants.perfect`: `O(2) = Circle ⋊ ℤ/2` (the maps
`x ↦ ±x + a` of the circle, the addendum's counterexample) has no isolated points, and
`(u, 0) (1, 1) (u, 0)⁻¹ = (u², 1)`, so the conjugacy class of a reflection is the open set of all
reflections.
-/

open ScottishBook31

namespace Funktor.ScottishBook31

/-- Scottish Book Problem 31 (Ulam), literal reading: the negative answer. -/
theorem scottish_book_31 :
    ¬ ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] (g : G),
      IsMeagre {h | IsConj g h} := by
  intro H
  have h := H Unit ()
  have huniv : {h : Unit | IsConj () h} = Set.univ := Set.eq_univ_of_forall fun h ↦ by
    rw [Subsingleton.elim h ()]; exact IsConj.refl _
  rw [huniv] at h
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty h

noncomputable section

/-- `act s w` is `w` for `s = 0` and `w⁻¹` for `s = 1`. -/
def act (s : Fin 2) (w : Circle) : Circle := if s = 0 then w else w⁻¹

lemma act_one_right (s : Fin 2) : act s 1 = 1 := by unfold act; split_ifs <;> simp

lemma act_mul (s : Fin 2) (a b : Circle) : act s (a * b) = act s a * act s b := by
  unfold act; split_ifs <;> simp [mul_comm]

lemma act_act (s t : Fin 2) (w : Circle) : act s (act t w) = act (s + t) w := by
  fin_cases s <;> fin_cases t <;> simp [act]

lemma continuous_act (s : Fin 2) : Continuous (act s) := by
  fin_cases s
  · exact continuous_id
  · exact continuous_inv

/-- `O(2)` as `Circle ⋊ ℤ/2`: the isometries `x ↦ ±x + a` of the circle. -/
def CircleIsom : Type := Circle × Fin 2

instance : TopologicalSpace CircleIsom := inferInstanceAs (TopologicalSpace (Circle × Fin 2))
instance : CompactSpace CircleIsom := inferInstanceAs (CompactSpace (Circle × Fin 2))
instance : TopologicalSpace.MetrizableSpace CircleIsom :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (Circle × Fin 2))

/-- The underlying pair (rotation, reflection bit). -/
def toProd (p : CircleIsom) : Circle × Fin 2 := p

/-- The isometry `x ↦ z * act s x`, from the rotation `z` and the reflection bit `s`. -/
def mkIsom (z : Circle) (s : Fin 2) : CircleIsom := ((z, s) : Circle × Fin 2)

instance : Mul CircleIsom :=
  ⟨fun p q ↦ mkIsom ((toProd p).1 * act (toProd p).2 (toProd q).1) ((toProd p).2 + (toProd q).2)⟩
instance : One CircleIsom := ⟨mkIsom 1 0⟩
instance : Inv CircleIsom := ⟨fun p ↦ mkIsom (act (toProd p).2 (toProd p).1⁻¹) (toProd p).2⟩

lemma mul_def (p q : CircleIsom) :
    p * q = mkIsom ((toProd p).1 * act (toProd p).2 (toProd q).1) ((toProd p).2 + (toProd q).2) :=
  rfl

lemma ext_toProd {p q : CircleIsom} (h1 : (toProd p).1 = (toProd q).1)
    (h2 : (toProd p).2 = (toProd q).2) : p = q :=
  Prod.ext h1 h2

instance : Group CircleIsom := Group.ofLeftAxioms
  (fun a b c ↦ by
    refine ext_toProd ?_ ?_
    · show (toProd a).1 * act (toProd a).2 (toProd b).1 *
          act ((toProd a).2 + (toProd b).2) (toProd c).1 =
        (toProd a).1 * act (toProd a).2 ((toProd b).1 * act (toProd b).2 (toProd c).1)
      rw [act_mul, act_act, mul_assoc]
    · show (toProd a).2 + (toProd b).2 + (toProd c).2 = (toProd a).2 + ((toProd b).2 + (toProd c).2)
      exact add_assoc _ _ _)
  (fun a ↦ by
    refine ext_toProd ?_ ?_
    · show 1 * act 0 (toProd a).1 = (toProd a).1
      simp [act]
    · show (0 : Fin 2) + (toProd a).2 = (toProd a).2
      exact zero_add _)
  (fun a ↦ by
    refine ext_toProd ?_ ?_
    · show act (toProd a).2 (toProd a).1⁻¹ * act (toProd a).2 (toProd a).1 = 1
      rw [← act_mul, inv_mul_cancel, act_one_right]
    · show (toProd a).2 + (toProd a).2 = 0
      generalize (toProd a).2 = s
      fin_cases s <;> decide)

lemma continuous_toProd : Continuous toProd := continuous_id

instance : ContinuousMul CircleIsom where
  continuous_mul := by
    have h1 :
        Continuous fun pq : (Circle × Circle) × (Fin 2 × Fin 2) ↦ pq.1.1 * act pq.2.1 pq.1.2 := by
      rw [continuous_prod_of_discrete_right]
      intro b
      exact continuous_fst.mul ((continuous_act b.1).comp continuous_snd)
    have h2 : Continuous fun pq : Fin 2 × Fin 2 ↦ pq.1 + pq.2 := continuous_of_discreteTopology
    have hr : Continuous fun pq : CircleIsom × CircleIsom ↦
        (((toProd pq.1).1, (toProd pq.2).1), ((toProd pq.1).2, (toProd pq.2).2)) := by
      unfold toProd; fun_prop
    exact (h1.comp hr).prodMk (h2.comp (continuous_snd.comp hr))

instance : ContinuousInv CircleIsom where
  continuous_inv := by
    have h1 : Continuous fun p : Circle × Fin 2 ↦ act p.2 p.1⁻¹ := by
      rw [continuous_prod_of_discrete_right]
      intro b
      exact (continuous_act b).comp continuous_inv
    exact h1.prodMk continuous_snd

instance : IsTopologicalGroup CircleIsom := {}

lemma not_isOpen_singleton (x : CircleIsom) : ¬ IsOpen ({x} : Set CircleIsom) := by
  intro h
  have h' : IsOpen ({(toProd x).1} : Set Circle) := by
    have h2 : IsOpen ({toProd x} : Set (Circle × Fin 2)) := h
    have := isOpenMap_fst (X := Circle) (Y := Fin 2) _ h2
    rwa [Set.image_singleton] at this
  have hc : IsClopen ({(toProd x).1} : Set Circle) := ⟨isClosed_singleton, h'⟩
  rcases isClopen_iff.1 hc with h0 | h0
  · simp at h0
  · have hab : Circle.exp Real.pi ≠ 1 := by
      intro he
      have := congrArg (fun z : Circle ↦ (z : ℂ)) he
      simp only [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at this
      norm_num at this
    set a := Circle.exp Real.pi
    set b : Circle := 1
    have ha : a ∈ ({(toProd x).1} : Set Circle) := h0 ▸ Set.mem_univ a
    have hb : b ∈ ({(toProd x).1} : Set Circle) := h0 ▸ Set.mem_univ b
    exact hab ((Set.mem_singleton_iff.1 ha).trans (Set.mem_singleton_iff.1 hb).symm)

lemma refl_conj (w : Circle) : IsConj (mkIsom 1 1) (mkIsom w 1) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  rw [isConj_iff]
  refine ⟨mkIsom (Circle.exp (θ / 2)) 0, ext_toProd ?_ ?_⟩
  · show Circle.exp (θ / 2) * act 0 1 * act (0 + 1) (act 0 (Circle.exp (θ / 2))⁻¹) = Circle.exp θ
    simp only [act, if_true, zero_add]
    rw [if_neg (by decide), inv_inv, mul_one, ← Circle.exp_add]
    congr 1; ring
  · show (0 : Fin 2) + 1 + 0 = 1
    decide

/-- Scottish Book Problem 31, without isolated points: in `O(2)` (the maps `x ↦ ±x + a` of the
circle, as in the addendum of Banach and Mazur) the reflections form one conjugacy class, an open
set. -/
theorem scottish_book_31.variants.perfect :
    ¬ ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G],
      (∀ x : G, ¬ IsOpen ({x} : Set G)) → ∀ g : G, IsMeagre {h | IsConj g h} := by
  intro H
  let _ : MetricSpace CircleIsom := TopologicalSpace.metrizableSpaceMetric CircleIsom
  have hmeagre := H CircleIsom not_isOpen_singleton (mkIsom 1 1)
  have hU : IsOpen {p : CircleIsom | (toProd p).2 = 1} :=
    (isOpen_discrete ({1} : Set (Fin 2))).preimage (continuous_snd.comp continuous_toProd)
  have hsub : {p : CircleIsom | (toProd p).2 = 1} ⊆ {h | IsConj (mkIsom 1 1) h} := by
    intro p hp
    have : p = mkIsom (toProd p).1 1 := ext_toProd rfl hp
    show IsConj (mkIsom 1 1) p
    rw [this]
    exact refl_conj _
  exact not_isMeagre_of_isOpen hU ⟨mkIsom 1 1, rfl⟩ (hmeagre.mono hsub)

end

end Funktor.ScottishBook31
