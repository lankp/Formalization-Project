/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ClosedImmersionTwistedInverseImageLocallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardAnyModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineQuasiCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionRightAdjointSheafHom
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerived
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeNoetherian
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.LocalApproximation
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.SheavesOfModules.Sheaves.Functors.Module.ExactSupport

/-!
# Derived sheaf Hom with exact support along a closed immersion

For a closed immersion `i : Z ⟶ W` of schemes, the functor `R𝓗om(𝒪_Z, -) : D(𝒪_W) ⥤ D(𝒪_Z)` is
right adjoint to `Ri_*`.  This file has it at the locally small derived categories, at which the
right adjoint of `Ri_*` on `D_QCoh` exists ([Stacks, Tag 0A9E]).

## Main definitions

* `DCAG.Duality.LocallySmall.derivedSheafHomExactSupport`: the functor `R𝓗om(𝒪_Z, -)`.
* `DCAG.Duality.LocallySmall.IsDerivedSheafHomRightAdjoint`: a functor `D_QCoh(𝒪_W) ⥤ D_QCoh(𝒪_Z)`
  is `R𝓗om(𝒪_Z, -)` on `D⁺_QCoh(𝒪_W)`.
* `DCAG.Duality.LocallySmall.affineHomQuasiCoherentDerivedPushforward`: `Ri_*` on `D_QCoh` for an
  affine morphism.

## Main results

* `DCAG.Duality.LocallySmall.derivedModulePushforwardSheafHomExactSupportAdjunction`: `Ri_* ⊣
  R𝓗om(𝒪_Z, -)`, [Stacks, Tag 0A76].

## Implementation notes

`Scheme.Modules W` and `SheafOfModules (structureSheafRing W.toRingedSpace)` are two forms of the
same category; the instances of the two models agree by `rfl`.

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 0A76](https://stacks.math.columbia.edu/tag/0A76)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0A9X](https://stacks.math.columbia.edu/tag/0A9X)
-/

@[expose] public noncomputable section

-- The locally small derived categories, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory RingedSpaceModuleAdjunction

universe u

namespace DCAG.Duality.LocallySmall

variable {Z W : Scheme.{u}} (i : Z ⟶ W) [IsClosedImmersion i]

/-! ### The functor `R𝓗om(𝒪_Z, -)` -/

/-- Sheaf Hom with exact support has a total right derived functor. -/
instance hasPointwiseRightDerivedFunctor_sheafHomExactSupport :
    ((closedQuotient i).sheafHomExactSupport.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasPointwiseRightDerivedFunctor
        (HomotopyCategory.quasiIso
          (SheafOfModules.{u} (structureSheafRing (closedQuotient i).X)) (ComplexShape.up ℤ)) :=
  DCAG.DerivedFunctor.hasPointwiseRightDerivedFunctor_of_exists_isKInjective _
    (fun K ↦ DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _ K)

/-- The functor `R𝓗om(𝒪_Z, -) : D(𝒪_W) ⥤ D(𝒪_Z)`, the total right derived functor of sheaf Hom with
exact support, at the locally small derived categories. -/
abbrev derivedSheafHomExactSupport :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing (closedQuotient i).X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing (closedQuotient i).Z)) :=
  ((closedQuotient i).sheafHomExactSupport.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (structureSheafRing (closedQuotient i).X)) (ComplexShape.up ℤ))

/-- The canonical map from sheaf Hom with exact support to its right derived functor. -/
abbrev derivedSheafHomExactSupportComparison :
    (closedQuotient i).sheafHomExactSupport.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ derivedSheafHomExactSupport i :=
  ((closedQuotient i).sheafHomExactSupport.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (structureSheafRing (closedQuotient i).X)) (ComplexShape.up ℤ))

/-- **Stacks Project, Tag 0A76.** For a closed immersion `i : Z ⟶ W` of schemes, `Ri_*` is left
adjoint to `R𝓗om(𝒪_Z, -)`. -/
@[stacks 0A76 "for closed immersions of schemes, at the locally small derived categories"]
def derivedModulePushforwardSheafHomExactSupportAdjunction :
    (modulePushforward (closedQuotient i).i).mapDerivedCategory ⊣ derivedSheafHomExactSupport i :=
  DCAG.DerivedFunctor.derivedAdjunction
    (closedQuotient i).modulePushforwardSheafHomExactSupportAdjunction
    (derivedSheafHomExactSupport i) (derivedSheafHomExactSupportComparison i)
    (fun K ↦ DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _ K)

/-! ### Agreement with `R𝓗om(𝒪_Z, -)` on bounded below complexes -/

/-- The bounded below objects of `D_QCoh(𝒪_V)`. -/
abbrev isBoundedBelowQuasiCoherent (V : Scheme.{u}) :
    ObjectProperty (quasiCoherentDerivedCategory V) :=
  fun K ↦ DerivedCategoryB.IsBoundedBelow K.obj

/-- The functor `a : D_QCoh(𝒪_W) ⥤ D_QCoh(𝒪_Z)` is isomorphic to `R𝓗om(𝒪_Z, -)` on `D⁺_QCoh(𝒪_W)`.
This is the conclusion of [Stacks, Tag 0A9X]. -/
def IsDerivedSheafHomRightAdjoint
    (a : quasiCoherentDerivedCategory W ⥤ quasiCoherentDerivedCategory Z) : Prop :=
  Nonempty
    ((ObjectProperty.ι (isBoundedBelowQuasiCoherent W) ⋙ a ⋙
        (DerivedCategoryB.derivedCategoryB (A := Z.Modules)
          (SheafOfModules.isQuasicoherent Z.ringCatSheaf)).ι) ≅
      (ObjectProperty.ι (isBoundedBelowQuasiCoherent W) ⋙
        (DerivedCategoryB.derivedCategoryB (A := W.Modules)
          (SheafOfModules.isQuasicoherent W.ringCatSheaf)).ι ⋙
        derivedSheafHomExactSupport i))

/-! ### The restriction of `Ri_*` to `D_QCoh` for an affine morphism -/

/-- The derived direct image along an affine morphism of schemes preserves quasi-coherent
cohomology ([Stacks, Tag 08D5 (1)]). -/
theorem isQuasicoherent_homology_derivedPushforward_of_isAffineHom {Z W : Scheme.{u}} (i : Z ⟶ W)
    [IsAffineHom i] (K : quasiCoherentDerivedCategory Z) (n : ℤ) :
    ((DerivedCategory.homologyFunctor W.Modules n).obj
      ((derivedPushforward i).obj K.obj)).IsQuasicoherent :=
  AlgebraicGeometry.AnyModel.isQuasicoherent_homologyFunctor_derivedPushforward_of_isAffineHom
    i K.obj K.2 n

/-- The functor `Ri_* : D_QCoh(𝒪_Z) ⥤ D_QCoh(𝒪_W)` for an affine morphism `i : Z ⟶ W`. -/
abbrev affineHomQuasiCoherentDerivedPushforward {Z W : Scheme.{u}} (i : Z ⟶ W) [IsAffineHom i] :
    quasiCoherentDerivedCategory Z ⥤ quasiCoherentDerivedCategory W :=
  quasiCoherentDerivedPushforward i (isQuasicoherent_homology_derivedPushforward_of_isAffineHom i)

end DCAG.Duality.LocallySmall
