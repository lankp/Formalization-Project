/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/SpecFieldDerivedPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import SchemeTheory.PropertiesOfSchemes.SpecFieldModules

/-!
# The derived pullback along a morphism of spectra of fields

The pullback of modules along `Spec S ⟶ Spec R` for fields `R` and `S` is exact, so the derived
pullback is the pullback of complexes, and it preserves the dimension of the cohomology.

## Main definitions

* `AlgebraicGeometry.derivedHomologyMapIso`: an exact functor commutes with the cohomology of the
  derived category.
* `AlgebraicGeometry.SpecField.derivedPullbackMapDerivedIso`: the derived pullback is the pullback
  of complexes if the pullback is exact.

## Main results

* `AlgebraicGeometry.SpecField.finrank_derivedPullback`: the derived pullback preserves the
  dimension of the cohomology.

## References

* [Stacks Project, Tag 0BDI](https://stacks.math.columbia.edu/tag/0BDI)
-/

@[expose] public noncomputable section

open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

namespace AlgebraicGeometry

universe w₁ w₂ u

attribute [local instance] HasDerivedCategory.standard

/-- An exact functor `F` commutes with the cohomology of the derived category:
`F(H^i(E)) ≅ H^i(F(E))`. -/
def derivedHomologyMapIso
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    {D : Type*} [Category D] [Abelian D] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (E : DerivedCategory C) (i : ℤ) :
    F.obj ((DerivedCategory.homologyFunctor C i).obj E) ≅
      (DerivedCategory.homologyFunctor D i).obj (F.mapDerivedCategory.obj E) := by
  let K := (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C).objPreimage E
  let e := (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C).objObjPreimageIso E
  let hC := DerivedCategory.homologyFunctor C i
  let hD := DerivedCategory.homologyFunctor D i
  let eH := hC.mapIso e.symm ≪≫ (DerivedCategory.homologyFunctorFactors C i).app K
  exact F.mapIso eH ≪≫ ((K.sc i).mapHomologyIso F).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors D i).app
      ((F.mapHomologicalComplex (.up ℤ)).obj K)).symm ≪≫
    hD.mapIso (asIso ((Functor.mapDerivedCategoryFactors F).hom.app K)).symm ≪≫
    hD.mapIso (F.mapDerivedCategory.mapIso e)

namespace SpecField

/-- If the pullback along `f` is exact, then the derived pullback is the pullback of complexes. -/
def derivedPullbackMapDerivedIso {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))]
    [PreservesFiniteLimits (modulePullback f)] [PreservesFiniteColimits (modulePullback f)]
    [(DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy f).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))] :
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f ≅ (modulePullback
      f).mapDerivedCategory :=
  let F := modulePullback f
  let W := HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)
  let α := Functor.mapDerivedCategoryFactorsh F
  have : F.mapDerivedCategory.IsLeftDerivedFunctor α.hom W :=
    Functor.isLeftDerivedFunctor_of_inverts W F.mapDerivedCategory α
  Functor.leftDerivedUnique F.mapDerivedCategory
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f) α.hom W

section

variable {R S : CommRingCat.{u}} (hR : IsField R) (hS : IsField S) (φ : R ⟶ S)

include hR hS in
/-- The pullback along a morphism of spectra of fields is left exact. -/
theorem preservesFiniteLimits_modulePullback_SpecMap :
    PreservesFiniteLimits (modulePullback (Spec.map φ).toLRSHom.toShHom) :=
  preservesFiniteLimits_pullback hR hS φ

/-- The pullback along a morphism of affine schemes is right exact. -/
theorem preservesFiniteColimits_modulePullback_SpecMap :
    PreservesFiniteColimits (modulePullback (Spec.map φ).toLRSHom.toShHom) :=
  preservesFiniteColimits_pullback φ

include hR hS in
/-- The derived pullback along a morphism of spectra of fields exists. -/
theorem hasLeftDerivedFunctor_pullbackOnHomotopy_SpecMap :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy (Spec.map
      φ).toLRSHom.toShHom).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (structureSheafRing (Spec R).toRingedSpace)) (ComplexShape.up ℤ)) :=
  have := preservesFiniteLimits_modulePullback_SpecMap hR hS φ
  have := preservesFiniteColimits_modulePullback_SpecMap φ
  pullbackOnHomotopy_hasLeftDerivedFunctor_of_exact
    (Spec.map φ).toLRSHom.toShHom

include hR hS in
/-- For a homomorphism `R ⟶ S` of fields the cohomology of the derived pullback of `E` has the same
dimension over `S` as the cohomology of `E` over `R` [Stacks, Tag 0BDI]. -/
theorem finrank_derivedPullback
    [(DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy (Spec.map
      φ).toLRSHom.toShHom).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (structureSheafRing (Spec R).toRingedSpace)) (ComplexShape.up ℤ))]
    (E : DerivedCategory (Spec R).Modules) (i : ℤ) :
    Module.finrank S ((moduleSpecΓFunctor (R := S)).obj
        ((DerivedCategory.homologyFunctor (Spec S).Modules i).obj
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (Spec.map
            φ).toLRSHom.toShHom).obj E))) =
      Module.finrank R ((moduleSpecΓFunctor (R := R)).obj
        ((DerivedCategory.homologyFunctor (Spec R).Modules i).obj E)) := by
  have hlim := preservesFiniteLimits_modulePullback_SpecMap hR hS φ
  have hcolim := preservesFiniteColimits_modulePullback_SpecMap φ
  let Eκ := (DerivedCategory.homologyFunctor (Spec R).Modules i).obj E
  let eD := derivedPullbackMapDerivedIso (Spec.map φ).toLRSHom.toShHom
  let FF : (Spec R).Modules ⥤ (Spec S).Modules :=
    modulePullback (Spec.map φ).toLRSHom.toShHom
  have hadd : FF.Additive := modulePullback_additive _
  have hlim' : PreservesFiniteLimits FF := hlim
  have hcolim' : PreservesFiniteColimits FF := hcolim
  let eF := derivedHomologyMapIso FF E i
  let eΓ : (moduleSpecΓFunctor (R := S)).obj
      ((DerivedCategory.homologyFunctor (Spec S).Modules i).obj
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (Spec.map
          φ).toLRSHom.toShHom).obj E)) ≅
      (ModuleCat.extendScalars (CommRingCat.Hom.hom φ)).obj
        ((moduleSpecΓFunctor (R := R)).obj Eκ) :=
    (moduleSpecΓFunctor (R := S)).mapIso
        ((DerivedCategory.homologyFunctor (Spec S).Modules i).mapIso (eD.app E)) ≪≫
      (moduleSpecΓFunctor (R := S)).mapIso eF.symm ≪≫
      pullbackSectionsIso hR φ Eκ
  exact eΓ.toLinearEquiv.finrank_eq.trans (finrank_extendScalars hR hS φ _)

end

end SpecField

end AlgebraicGeometry

end
