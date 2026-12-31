/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.SchemeCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureSheaf
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategoryOverField
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialSurjectivity
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Schemes.TopoiBridge.ClosedImmersion

/-!
# The derived associated-module functor of an affine algebraic space

Let `U` be an affine object of the big fppf site with ring of global functions `R`, and `h_U` the
algebraic space it represents (AxiomMath's `representedSpace U`).  AxiomMath constructs the
functor `Φ : D(R) ⥤ D(𝒪_{h_U})` induced by `M ↦ M^~`, its right adjoint `RΓ`, and the equivalence
`D(R) ≌ D_QCoh(𝒪_{h_U})`, on the category of modules `Modules B S hS (yoneda.obj U) _`.  The
derived functors of an algebraic space `X` (pullback, tensor product, internal Hom) are stated on
modules over `ringedToposStructureRingSheaf B S hS X`, which is the same category by definition.
This file restates `Φ`, `RΓ` and their adjunction on the second category, so that they compose
with those functors.

## Main definitions

* `AlgebraicGeometry.Space.affineDerivedAssociated U`: `Φ : D(R) ⥤ D(𝒪_{h_U})`.
* `AlgebraicGeometry.Space.affineDerivedSections U`: `RΓ : D(𝒪_{h_U}) ⥤ D(R)`.
* `AlgebraicGeometry.Space.affineDerivedAdjunction U`: `Φ ⊣ RΓ`.
* `AlgebraicGeometry.Space.affineDerivedAssociatedSingleUnitIso U`: `Φ(R[0]) ≅ 𝒪_{h_U}`.

## Main results

* `AlgebraicGeometry.Space.isIso_affineDerivedAdjunction_counit_app`: the counit `Φ(RΓ(K)) ⟶ K`
  is invertible for `K` in `D_QCoh(𝒪_{h_U})`.
* `AlgebraicGeometry.Space.isLE_affineDerivedAssociated_obj`,
  `AlgebraicGeometry.Space.isGE_affineDerivedSections_obj`,
  `AlgebraicGeometry.Space.isLE_affineDerivedSections_obj`: the two functors and the standard
  t-structures.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 09T5.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (U : BigFppfOver B S hS)
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- **`Φ : D(R) ⥤ D(𝒪_{h_U})`**, the functor induced by `M ↦ M^~`: AxiomMath's
`representedAffineDerivedAssociated`, with values in the derived category of modules over
`ringedToposStructureRingSheaf`. -/
def affineDerivedAssociated :
    DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ⥤
      DerivedCategory (SheafOfModules.{u}
        (ringedToposStructureRingSheaf B S hS (representedSpace U))) :=
  representedAffineDerivedAssociated B S hS U

/-- **`RΓ : D(𝒪_{h_U}) ⥤ D(R)`**, the derived functor of global sections: AxiomMath's
`representedAffineDerivedSections`, on the derived category of modules over
`ringedToposStructureRingSheaf`. -/
def affineDerivedSections :
    DerivedCategory (SheafOfModules.{u}
        (ringedToposStructureRingSheaf B S hS (representedSpace U))) ⥤
      DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :=
  representedAffineDerivedSections B S hS U

/-- **`Φ ⊣ RΓ`**: AxiomMath's `representedAffineDerivedAdjunction` (Stacks 09T5). -/
def affineDerivedAdjunction : affineDerivedAssociated U ⊣ affineDerivedSections U :=
  representedAffineDerivedAdjunction B S hS U

/-- `Φ` commutes with the shifts. -/
instance instCommShiftAffineDerivedAssociated : (affineDerivedAssociated U).CommShift ℤ :=
  inferInstanceAs ((representedAffineDerivedAssociated B S hS U).CommShift ℤ)

instance : (affineDerivedAssociated U).IsTriangulated :=
  inferInstanceAs (representedAffineDerivedAssociated B S hS U).IsTriangulated

/-- `RΓ` commutes with the shifts. -/
instance instCommShiftAffineDerivedSections : (affineDerivedSections U).CommShift ℤ :=
  inferInstanceAs ((representedAffineDerivedSections B S hS U).CommShift ℤ)

instance : (affineDerivedSections U).IsTriangulated :=
  inferInstanceAs (representedAffineDerivedSections B S hS U).IsTriangulated

instance : IsIso (affineDerivedAdjunction U).unit :=
  inferInstanceAs (IsIso (representedAffineDerivedAdjunction B S hS U).unit)

/-- **`Φ(R[0]) ≅ 𝒪_{h_U}`**: AxiomMath's `representedAffineDerivedAssociatedSingleUnitIso` in
degree `0`. -/
def affineDerivedAssociatedSingleUnitIso :
    (affineDerivedAssociated U).obj ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) ≅
      structureDerived (representedSpace U) :=
  representedAffineDerivedAssociatedSingleUnitIso B S hS U 0

/-- **The counit `Φ(RΓ(K)) ⟶ K` is invertible** for `K` in `D_QCoh(𝒪_{h_U})`: AxiomMath's
`isIso_representedAffineDerivedAdjunction_counit_app`. -/
theorem isIso_affineDerivedAdjunction_counit_app
    (K : DerivedCategory (SheafOfModules.{u}
      (ringedToposStructureRingSheaf B S hS (representedSpace U))))
    (hK : QcohDerived B S hS (representedSpace U) K) :
    IsIso ((affineDerivedAdjunction U).counit.app K) :=
  isIso_representedAffineDerivedAdjunction_counit_app B S hS U K hK

/-- `Φ` is right t-exact: AxiomMath's `DCAG.Homology.isLE_mapDerivedCategory_obj` for the exact
functor `M ↦ M^~`. -/
theorem isLE_affineDerivedAssociated_obj
    (E : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) (n : ℤ)
    [E.IsLE n] : ((affineDerivedAssociated U).obj E).IsLE n :=
  DCAG.Homology.isLE_mapDerivedCategory_obj (representedAffineAssociated B S hS U) E n

/-- `RΓ` is left t-exact: AxiomMath's `isGE_representedAffineDerivedSections_obj`. -/
theorem isGE_affineDerivedSections_obj
    (K : DerivedCategory (SheafOfModules.{u}
      (ringedToposStructureRingSheaf B S hS (representedSpace U)))) (n : ℤ) [hK : K.IsGE n] :
    ((affineDerivedSections U).obj K).IsGE n :=
  @isGE_representedAffineDerivedSections_obj B S hS U _ K n hK

/-- `RΓ` is right t-exact on `D_QCoh(𝒪_{h_U})`: `isLE_representedAffineDerivedSections_obj`. -/
theorem isLE_affineDerivedSections_obj
    (K : DerivedCategory (SheafOfModules.{u}
      (ringedToposStructureRingSheaf B S hS (representedSpace U))))
    (hK : QcohDerived B S hS (representedSpace U) K) (n : ℤ) [h : K.IsLE n] :
    ((affineDerivedSections U).obj K).IsLE n :=
  @isLE_representedAffineDerivedSections_obj B S hS U _ K hK n h

end AlgebraicGeometry.Space
