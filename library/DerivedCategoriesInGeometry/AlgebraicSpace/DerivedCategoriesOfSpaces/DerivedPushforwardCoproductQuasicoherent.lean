/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedPushforwardCoproductQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtension
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardInduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisRelative
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Preliminaries.DerivedCategories.CoproductComparison
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback
public import Preliminaries.MoreOnAlgebra.KFlat.FilteredColimitShifts

/-!
# Direct sums in `D_QCoh` and derived direct images: reduction to affine étale objects

Let `x : X ⟶ Z` be a morphism of algebraic spaces over a scheme `S` with `X` quasi-compact and
quasi-separated, and let `G : D(𝒪_Z) ⥤ 𝒯` be exact. This file specializes the induction of
`AlgebraicGeometry.Space.isIso_sigmaComparison_derivedPushforward_of_affine` to families of
objects with quasi-coherent cohomology: `G ∘ Rx_*` commutes with their direct sums as soon as it
does on every affine `Y` étale over `X`. This is the reduction step of [Stacks, Tag 08FB].

## References

* [Stacks Project, Tag 08FB](https://stacks.math.columbia.edu/tag/08FB)
* [Stacks Project, Tag 08F4](https://stacks.math.columbia.edu/tag/08F4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The localization functor of `𝒪_Y`-modules preserves direct sums indexed in the universe of
the schemes (Stacks 07D9). -/
theorem preservesColimitsOfShape_discrete_derivedCategoryQ_modules (Y : AlgebraicSpaces B S hS)
    (J : Type u) :
    PreservesColimitsOfShape (Discrete J)
      (DerivedCategory.Q (C := Modules.{u, u} B S hS Y.1 Y.2)) :=
  have := isGrothendieckAbelian_modules B S hS Y.1 Y.2
  CochainComplex.KFlat.CoproductBridge.derivedCategory_Q_preservesCoproductsOfShape _
    ⟨inferInstance, fun _ => ⟨inferInstance, inferInstance⟩⟩ J

/-- `D(𝒪_Y)` has direct sums indexed in the universe of the schemes (Stacks 07D9). -/
theorem hasCoproducts_derivedCategory_modules (Y : AlgebraicSpaces B S hS) :
    HasCoproducts.{u} (DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)) := fun J => by
  have := isGrothendieckAbelian_modules B S hS Y.1 Y.2
  have := preservesColimitsOfShape_discrete_derivedCategoryQ_modules B S hS Y J
  refine ⟨fun F => ?_⟩
  let K : Discrete J ⥤ CochainComplex (Modules.{u, u} B S hS Y.1 Y.2) ℤ :=
    Discrete.functor fun j => DerivedCategory.Q.objPreimage (F.obj ⟨j⟩)
  exact hasColimit_of_iso (F := K ⋙ DerivedCategory.Q)
    (Discrete.natIso fun j => (DerivedCategory.Q.objObjPreimageIso (F.obj j)).symm)

end AlgebraicGeometry.Space

end
