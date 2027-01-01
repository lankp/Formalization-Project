/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsCokernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelAffineSurjectivity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffinePresentationSurjectivity
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation

/-!
# The functor `D(QCoh(𝒪_F)) ⥤ D_QCoh(𝒪_F)` for an algebraic space

Let quasi-coherence of `𝒪_F`-modules be closed under kernels and cokernels.  Then the inclusion
`QCoh(𝒪_F) ⥤ Mod(𝒪_F)` is exact, and its derived functor takes values in the full subcategory
`D_QCoh(𝒪_F)` of the complexes with quasi-coherent cohomology (Stacks 08F1).

## Main definitions

* `AlgebraicGeometry.Space.quasicoherentDerivedComparison`: the functor `D(QCoh(𝒪_F)) ⥤
  D_QCoh(𝒪_F)`.
* `AlgebraicGeometry.Space.quasicoherentDerivedComparisonCompιIso`: its composite with the inclusion
  into `D(𝒪_F)` is the derived functor of the inclusion.

## Main results

* `AlgebraicGeometry.Space.quasicoherentSheaves_isWeakSerreClass`: the quasi-coherent modules form a
  weak Serre subcategory when they are also closed under extensions.

## References

* [Stacks Project, Tag 08F1](https://stacks.math.columbia.edu/tag/08F1)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 0754](https://stacks.math.columbia.edu/tag/0754)
* [Stacks Project, Tag 071X](https://stacks.math.columbia.edu/tag/071X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u m

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    [HasSheafify (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{m}]
    [(smallEtaleRingedSite B S hS F hF).J.WEqualsLocallyBijective AddCommGrpCat.{m}]
    [(SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderKernels]
    [(SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderCokernels]

omit [HasSheafify (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{m}]
  [(smallEtaleRingedSite B S hS F hF).J.WEqualsLocallyBijective AddCommGrpCat.{m}] in
/-- The inclusion of a full subcategory of an abelian category that is closed under finite products
and cokernels is right exact. -/
private theorem preservesFiniteColimits_ι {C : Type*} [Category C] [Abelian C]
    (P : ObjectProperty C) [P.IsClosedUnderFiniteProducts]
    [P.IsClosedUnderCokernels] :
    PreservesFiniteColimits P.ι :=
  have : HasFiniteBiproducts P.FullSubcategory := HasFiniteBiproducts.of_hasFiniteProducts
  have : HasBinaryBiproducts P.FullSubcategory := hasBinaryBiproducts_of_finite_biproducts _
  have : HasCoequalizers P.FullSubcategory := Preadditive.hasCoequalizers_of_hasCokernels
  have : HasFiniteCoproducts P.FullSubcategory := hasFiniteCoproducts_of_hasFiniteBiproducts _
  have {X Y : P.FullSubcategory} (f : X ⟶ Y) := P.preservesCokernels_ι f
  P.ι.preservesFiniteColimits_of_preservesCokernels

/-- The inclusion `QCoh(𝒪_F) ⥤ Mod(𝒪_F)` is left exact. -/
instance preservesFiniteLimits_ι_quasicoherentSheaves :
    PreservesFiniteLimits
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).ι :=
  SheafOfModules.preservesFiniteLimits_ι_isQuasicoherentOnSite _

/-- The inclusion `QCoh(𝒪_F) ⥤ Mod(𝒪_F)` is right exact. -/
instance preservesFiniteColimits_ι_quasicoherentSheaves :
    PreservesFiniteColimits
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).ι :=
  preservesFiniteColimits_ι _

/-- The derived functor of the inclusion `QCoh(𝒪_F) ⥤ Mod(𝒪_F)` takes values in the complexes with
quasi-coherent cohomology. -/
theorem derivedCategoryB_mapDerivedCategory_obj
    (K : DerivedCategory (QuasicoherentSheaves.{u, m} B S hS F hF)) :
    DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)))
      ((SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O))).ι.mapDerivedCategory.obj K) := by
  set P := SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)) with hP
  intro n
  exact P.prop_of_iso ((P.ι.mapDerivedCategoryHomologyIso n).app K).symm
    (P.prop_ι_obj ((DerivedCategory.homologyFunctor _ n).obj K))

/-- The functor `D(QCoh(𝒪_F)) ⥤ D_QCoh(𝒪_F)` that regards a complex of quasi-coherent modules as a
complex of modules, when quasi-coherence is closed under kernels and cokernels. -/
@[stacks 08F1]
noncomputable def quasicoherentDerivedComparison :
    DerivedCategory (QuasicoherentSheaves.{u, m} B S hS F hF) ⥤
      QuasicoherentDerivedCategory.{u, m} B S hS F hF :=
  (DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)))).lift
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).ι.mapDerivedCategory
    (derivedCategoryB_mapDerivedCategory_obj B S hS F hF)

/-- The composite of `D(QCoh(𝒪_F)) ⥤ D_QCoh(𝒪_F)` with the inclusion into `D(𝒪_F)` is the derived
functor of the inclusion `QCoh(𝒪_F) ⥤ Mod(𝒪_F)`. -/
noncomputable def quasicoherentDerivedComparisonCompιIso :
    quasicoherentDerivedComparison B S hS F hF ⋙
        (DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
            ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)))).ι ≅
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O))).ι.mapDerivedCategory :=
  ObjectProperty.liftCompιIso _ _ _

section WeakSerre

variable [(SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
    ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderExtensions]

/-- The quasi-coherent `𝒪_F`-modules form a weak Serre subcategory (Stacks 0754) when they are
closed under kernels, cokernels and extensions. -/
instance quasicoherentSheaves_isWeakSerreClass :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).IsWeakSerreClass where

end WeakSerre

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space

open Opposite

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)



end AlgebraicGeometry.Space
