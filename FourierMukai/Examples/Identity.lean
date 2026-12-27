/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CategoricalPreliminaries.Triangulated
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# A non-vacuous example: the identity trinatural transformation

The identity of the identity functor of a pretriangulated category is a trinatural transformation,
and the triangulated subcategory which [GL26, Lemma 2.3(2)]
(`lem:subcat_where_trinat_is_iso_is_localizing`) attaches to it is the whole category.

## References

* [GL26, Lemma 2.3(2)]
-/

public section

namespace FourierMukai.Examples

open CategoryTheory Limits Pretriangulated

section Trinatural

open FourierMukai.CategoricalPreliminaries

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The identity trinatural transformation of the identity functor is the general
`Trinatural.id` of `FourierMukai/CategoricalPreliminaries/Triangulated.lean`. -/
example : Trinatural (𝟭 C) (𝟭 C) := Trinatural.id (𝟭 C)

/-- [GL26, Lemma 2.3(2)] (`lem:subcat_where_trinat_is_iso_is_localizing`) for the identity
transformation: the objects at which it is an isomorphism form a triangulated subcategory of
`C`. -/
example : (Trinatural.id (𝟭 C)).isoLocus.IsTriangulated := inferInstance

/-- Every object of `C` lies in the subcategory of the identity transformation, since `𝟙 X` is an
isomorphism. -/
example (X : C) : (Trinatural.id (𝟭 C)).isoLocus X :=
  (CategoricalPreliminaries.Trinatural.isoLocus_def _ X).2 (inferInstanceAs (IsIso (𝟙 X)))

end Trinatural

end FourierMukai.Examples
