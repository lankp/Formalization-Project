/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/AlongAnIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity

/-!
# Derived pullback along an isomorphism of ringed spaces

For an isomorphism `e : X ≅ Y` of ringed spaces the derived pullbacks `Le.hom^*` and `Le.inv^*` are
mutually inverse equivalences of the derived categories of modules.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackAlongIso.derivedPullbackEquivalence`: the equivalence
  `D(O_Y) ≌ D(O_X)` given by an isomorphism `X ≅ Y`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpaceModuleAdjunction

namespace DCAG.Cohomology.DerivedPullbackAlongIso

noncomputable section

section HomotopyCategory

variable {ι : Type*} {V : Type*} [Category* V] [Preadditive V]
  {W : Type*} [Category* W] [Preadditive W]

/-- A natural isomorphism of additive functors induces a natural isomorphism of the induced
functors on homotopy categories. -/
def mapHomotopyCategoryIso {F G : V ⥤ W} [F.Additive] [G.Additive] (α : F ≅ G)
    (c : ComplexShape ι) : F.mapHomotopyCategory c ≅ G.mapHomotopyCategory c where
  hom := NatTrans.mapHomotopyCategory α.hom c
  inv := NatTrans.mapHomotopyCategory α.inv c
  hom_inv_id := by
    rw [← NatTrans.mapHomotopyCategory_comp, α.hom_inv_id, NatTrans.mapHomotopyCategory_id]
  inv_hom_id := by
    rw [← NatTrans.mapHomotopyCategory_comp, α.inv_hom_id, NatTrans.mapHomotopyCategory_id]

end HomotopyCategory

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X Y : RingedSpace.{u, u}}

/-- Equal morphisms of ringed spaces have equal derived pullbacks. -/
theorem derivedPullback_eq_of_eq {f g : X ⟶ Y} (h : f = g) :
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f =
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g := by
  rw [h]

/-- For an isomorphism `e : X ≅ Y` of ringed spaces, `Le.hom^* ⋙ Le.inv^*` is isomorphic to the
identity functor of `D(O_Y)`. -/
def derivedPullbackHomInvIso (e : X ≅ Y) :
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback e.hom ⋙
        DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback e.inv ≅
      𝟭 (DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :=
  DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical e.inv e.hom ≪≫
    eqToIso (derivedPullback_eq_of_eq e.inv_hom_id) ≪≫
      DCAG.Cohomology.DerivedPushforwardAssociativity.derivedPullbackIdIso Y

/-- For an isomorphism `e : X ≅ Y` of ringed spaces, `Le.inv^* ⋙ Le.hom^*` is isomorphic to the
identity functor of `D(O_X)`. -/
def derivedPullbackInvHomIso (e : X ≅ Y) :
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback e.inv ⋙
        DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback e.hom ≅
      𝟭 (DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :=
  DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical e.hom e.inv ≪≫
    eqToIso (derivedPullback_eq_of_eq e.hom_inv_id) ≪≫
      DCAG.Cohomology.DerivedPushforwardAssociativity.derivedPullbackIdIso X

/-- The equivalence `D(O_Y) ≌ D(O_X)` given by the derived pullbacks along the two directions of an
isomorphism `X ≅ Y` of ringed spaces. -/
def derivedPullbackEquivalence (e : X ≅ Y) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) ≌
      DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) :=
  CategoryTheory.Equivalence.mk
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback e.hom)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback e.inv)
    (derivedPullbackHomInvIso e).symm (derivedPullbackInvHomIso e)

end

end DCAG.Cohomology.DerivedPullbackAlongIso

end
