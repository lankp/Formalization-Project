/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# K-projective complexes in the homotopy category

The K-projective cochain complexes form a triangulated subcategory of the homotopy category,
the left orthogonal of the acyclic complexes; in particular they are closed under mapping
cones.

## Main definitions

* `HomotopyCategory.kProjective`: the K-projective objects of `K(C)`.

## Main results

* `CochainComplex.isKProjective_mappingCone`: the mapping cone of a map of K-projective
  complexes is K-projective.
-/

@[expose] public section

open CategoryTheory

variable {C : Type*} [Category C] [Abelian C]

namespace HomotopyCategory

/-- The K-projective objects, viewed as a full subcategory of the homotopy category. -/
def kProjective : ObjectProperty (HomotopyCategory C (.up ℤ)) :=
  (HomotopyCategory.subcategoryAcyclic C).leftOrthogonal

instance : (kProjective (C := C)).IsClosedUnderIsomorphisms := by
  dsimp [kProjective]
  infer_instance

instance : (kProjective (C := C)).IsTriangulated := by
  dsimp [kProjective]
  infer_instance

/-- The image of a cochain complex `K` in the homotopy category belongs to the subcategory of
K-projective objects if and only if `K` is K-projective. -/
lemma quotient_obj_mem_kProjective_iff (K : CochainComplex C ℤ) :
    kProjective ((HomotopyCategory.quotient C (.up ℤ)).obj K) ↔ K.IsKProjective :=
  (CochainComplex.isKProjective_iff_leftOrthogonal K).symm

end HomotopyCategory

namespace CochainComplex

/-- K-projective complexes are closed under mapping cones. -/
lemma isKProjective_mappingCone {K L : CochainComplex C ℤ} (f : K ⟶ L)
    [K.IsKProjective] [L.IsKProjective] :
    (CochainComplex.mappingCone f).IsKProjective := by
  rw [← HomotopyCategory.quotient_obj_mem_kProjective_iff]
  apply HomotopyCategory.kProjective.ext_of_isTriangulatedClosed₃
    (CochainComplex.mappingCone.triangleh f)
    (HomotopyCategory.mappingCone_triangleh_distinguished f)
  · exact (HomotopyCategory.quotient_obj_mem_kProjective_iff K).2 inferInstance
  · exact (HomotopyCategory.quotient_obj_mem_kProjective_iff L).2 inferInstance

end CochainComplex
