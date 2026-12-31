/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/EtaleDerivedPushforwardAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoheratorQuasiInverse

/-!
# Derived restriction along an étale morphism is left adjoint to the derived direct image

## Main definitions

* `AlgebraicGeometry.Space.etaleModulePullbackDerivedPushforwardAdjunction`: the adjunction
  `(-)|_X ⊣ Rf_*` for an étale morphism `f : X ⟶ Y` and any total right derived functor `Rf_*`.

## Main results

* `AlgebraicGeometry.Space.exists_derivedModulePushforward`: a total right derived functor of the
  direct image exists.
* `AlgebraicGeometry.Space.nonempty_etaleModulePullback_mapDerivedCategory_adjunction`

## References

* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback
  smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)

/-- The direct image of modules along `f` has a total right derived functor. -/
theorem exists_derivedModulePushforward :
    ∃ (R : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
        DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
      (α : (modulePushforward B S hS f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ R),
      R.IsRightDerivedFunctor α
        (HomologicalComplex.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)) :=
  let := isGrothendieckAbelian_modules B S hS X.1 X.2
  have :=
    DCAG.Injectives.KInjectiveResolution.hasRightDerivedFunctor_mapHomologicalComplex_comp_Q
    (A := Modules.{u, u} B S hS Y.1 Y.2) (modulePushforward B S hS f)
  ⟨((modulePushforward B S hS f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q).totalRightDerived DerivedCategory.Q
      (HomologicalComplex.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)),
    ((modulePushforward B S hS f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
      (HomologicalComplex.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)),
    inferInstance⟩

/-- Let `f : X ⟶ Y` be étale and `Rf_*` a total right derived functor of the direct image of
modules. Then `(-)|_X ⊣ Rf_*` on unbounded derived categories. -/
def etaleModulePullbackDerivedPushforwardAdjunction
    (R : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (α : (modulePushforward B S hS f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ R)
    [R.IsRightDerivedFunctor α
      (HomologicalComplex.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))] :
    (etaleModulePullback.{u, u} B S hS f hf).mapDerivedCategory ⊣ R :=
  letI := isGrothendieckAbelian_modules B S hS X.1 X.2
  (DCAG.DerivedModel.adjunctionOfExact (etaleModulePullback.{u, u} B S hS f hf)
    DerivedCategory.Q DerivedCategory.Q (etaleModulePullbackAdjunction B S hS f hf) R
    α).ofNatIsoLeft
    (DCAG.DerivedQCoh.derivedFunctorOfExactIsoMapDerivedCategory
      (etaleModulePullback.{u, u} B S hS f hf))

/-- The derived restriction along an étale morphism has a right adjoint. -/
theorem nonempty_etaleModulePullback_mapDerivedCategory_adjunction :
    ∃ R : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
        DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2),
      Nonempty ((etaleModulePullback.{u, u} B S hS f hf).mapDerivedCategory ⊣ R) := by
  obtain ⟨R, α, hR⟩ := exists_derivedModulePushforward B S hS f
  exact ⟨R, ⟨etaleModulePullbackDerivedPushforwardAdjunction B S hS f hf R α⟩⟩

end AlgebraicGeometry.Space
