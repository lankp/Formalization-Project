/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinMorphisms/Locality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.BaseChange
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Composition
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Syntomic
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinSchemes.LocalCompleteIntersection
public import SchemeTheory.MoreOnMorphisms.FppfLocalTarget

/-!
# Gorenstein schemes and isomorphisms

## Main results

* `AlgebraicGeometry.isGorenstein_iff_of_iso`: being Gorenstein is invariant under isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Of two isomorphic schemes one is Gorenstein if and only if the other is. -/
theorem isGorenstein_iff_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    IsGorenstein X ↔ IsGorenstein Y :=
  ⟨fun _ ↦ isGorenstein_of_isOpenImmersion e.inv, fun _ ↦ isGorenstein_of_isOpenImmersion e.hom⟩

end AlgebraicGeometry
