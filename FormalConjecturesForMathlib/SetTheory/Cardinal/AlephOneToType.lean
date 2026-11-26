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

public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Initial segments of `ω₁` are countable

`(ℵ_ 1).ord.ToType` is the well-order of type `ω₁`; each of its initial segments has fewer than
`ℵ₁` elements, hence is countable. This is the step used in every transfinite construction of
length `ω₁` (under CH, of length continuum).

## Main statements

* `Cardinal.countable_Iio_ord_aleph_one`, `Cardinal.countable_Iic_ord_aleph_one`.
-/

@[expose] public section

universe u

namespace Cardinal

open Set

/-- Strict initial segments of the well-order `(ℵ_ 1).ord.ToType` (of type `ω₁`) are countable. -/
theorem countable_Iio_ord_aleph_one (i : (ℵ_ 1 : Cardinal.{u}).ord.ToType) : (Iio i).Countable :=
  le_aleph0_iff_set_countable.1 (lt_aleph_one_iff.1 (by simpa using mk_Iio_lt i (by simp)))

/-- Initial segments of the well-order `(ℵ_ 1).ord.ToType` (of type `ω₁`) are countable. -/
theorem countable_Iic_ord_aleph_one (i : (ℵ_ 1 : Cardinal.{u}).ord.ToType) : (Iic i).Countable :=
  Iio_insert (a := i) ▸ (countable_Iio_ord_aleph_one i).insert i

end Cardinal
