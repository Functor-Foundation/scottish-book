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
import FormalConjectures.ScottishBook.«112»

/-!
# Scottish Book Problem 112, variant `finite`: a finite group with a class-preserving outer
automorphism

Proof of `ScottishBook112.scottish_book_112.variants.finite` (Burnside's examples have order
`p ^ 6`, `p` odd; ours has order `32`, found by a computer search over small semidirect products
and checked here by `decide`). It is the holomorph of `ℤ/8`, the smallest of Wall's examples, the
affine groups of `ℤ/m` with `8 ∣ m` (G. E. Wall, J. London Math. Soc. 22 (1947), 315–320; the
survey of M. K. Yadav, arXiv:1002.1359, gives the order `32` of the smallest one). Its elements are
the maps `y ↦ 3^a 5^b y + x`, written as triples `(x, a, b)`. The automorphism `φ` adds the
central element `4` to `x` when `b = 1`.

* `φ` maps every element to a conjugate: conjugating `(x, a, 1)` by the translation `y ↦ y + t`
  adds `(1 − 3^a 5) t`, and `t = 1` (if `a = 0`) or `t = 2` (if `a = 1`) gives `4`.
* `φ` is not inner: it fixes the translations, so a conjugating element would centralize them and
  be a translation `t`; fixing `(0, 1, 0)` forces `2t = 0`, and then `(0, 0, 1)` is fixed too.

Both facts are checked by `decide` over the `32` elements.
-/

namespace Funktor.ScottishBook112

/-- The holomorph of `ℤ/8`: triples `(x, a, b)` standing for `y ↦ 3^a 5^b y + x`. -/
@[ext] structure Hol8 where
  /-- The translation part. -/
  x : ZMod 8
  /-- The exponent of `3`. -/
  a : ZMod 2
  /-- The exponent of `5`. -/
  b : ZMod 2
  deriving DecidableEq, Fintype

namespace Hol8

/-- The unit `3^a 5^b` of `ℤ/8`. -/
def u (a b : ZMod 2) : ZMod 8 := (if a = 0 then 1 else 3) * (if b = 0 then 1 else 5)

lemma u_add (a b c d : ZMod 2) : u (a + c) (b + d) = u a b * u c d := by
  revert a b c d; decide

lemma u_zero : u 0 0 = 1 := by decide

lemma add_self_two (a : ZMod 2) : a + a = 0 := by revert a; decide

instance : Mul Hol8 := ⟨fun g h ↦ ⟨g.x + u g.a g.b * h.x, g.a + h.a, g.b + h.b⟩⟩
instance : One Hol8 := ⟨⟨0, 0, 0⟩⟩
instance : Inv Hol8 := ⟨fun g ↦ ⟨-(u g.a g.b * g.x), g.a, g.b⟩⟩

lemma mul_def (g h : Hol8) : g * h = ⟨g.x + u g.a g.b * h.x, g.a + h.a, g.b + h.b⟩ := rfl

instance : Group Hol8 := Group.ofLeftAxioms
  (fun g h k ↦ by
    simp only [mul_def, Hol8.mk.injEq, u_add]
    refine ⟨by ring, by ring, by ring⟩)
  (fun g ↦ by
    show (⟨0 + u 0 0 * g.x, 0 + g.a, 0 + g.b⟩ : Hol8) = g
    rw [u_zero, one_mul, zero_add, zero_add, zero_add])
  (fun g ↦ by
    show (⟨-(u g.a g.b * g.x) + u g.a g.b * g.x, g.a + g.a, g.b + g.b⟩ : Hol8) = ⟨0, 0, 0⟩
    rw [neg_add_cancel, add_self_two, add_self_two])

/-- `0` or the central element `4`. -/
def z (b : ZMod 2) : ZMod 8 := if b = 0 then 0 else 4

lemma z_add (a b d : ZMod 2) : z (b + d) = z b + u a b * z d := by
  revert a b d; decide

lemma z_add_self (b : ZMod 2) : z b + z b = 0 := by revert b; decide

/-- Multiplication by the central element `4` on the classes with `b = 1`. -/
def phiFun (g : Hol8) : Hol8 := ⟨g.x + z g.b, g.a, g.b⟩

lemma phiFun_phiFun (g : Hol8) : phiFun (phiFun g) = g := by
  ext <;> simp only [phiFun]
  rw [add_assoc, z_add_self, add_zero]

/-- The class-preserving outer automorphism. -/
def phi : Hol8 ≃* Hol8 where
  toFun := phiFun
  invFun := phiFun
  left_inv := phiFun_phiFun
  right_inv := phiFun_phiFun
  map_mul' g h := by
    simp only [phiFun, mul_def, Hol8.mk.injEq, and_true]
    rw [z_add g.a g.b h.b]
    ring

lemma phi_isConj : ∀ g : Hol8, ∃ c : Hol8, c * phi g * c⁻¹ = g := by decide

lemma phi_not_inner : ∀ h : Hol8, ∃ g : Hol8, phi g ≠ h * g * h⁻¹ := by decide

end Hol8

open Hol8 in
/-- Scottish Book Problem 112, variant `finite`: Wall's group of order `32`. -/
theorem scottish_book_112.variants.finite :
    type_of% ScottishBook112.scottish_book_112.variants.finite := by
  refine ⟨Hol8, inferInstance, Finite.of_fintype _, phi, fun g ↦ ?_, fun h hh ↦ ?_⟩
  · obtain ⟨c, hc⟩ := phi_isConj g
    exact isConj_iff.2 ⟨c, hc⟩
  · obtain ⟨g, hg⟩ := phi_not_inner h
    exact hg (by rw [hh, MulAut.conj_apply])

end Funktor.ScottishBook112
