/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/SupportedSectionsDirectSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDirectSums
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasicoherentDerivedCategoryStandard
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedDirectSums
public import Preliminaries.Categories.Localization.AbsoluteLeftDerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverTriangle
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.DerivedCategories.Absolute
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.Injectives.GabrielPopescu
public import Preliminaries.SheavesOfModules.Bridge.EssentialImage
public import Preliminaries.SheavesOfModules.SupportedSectionsSheaf

/-!
# Direct sums in `D_QCoh`

For a scheme `X`, the subcategory `D_QCoh(𝒪_X)` of `D(𝒪_X)` is closed under direct sums, and the
derived direct image along a quasi-compact and quasi-separated morphism preserves direct sums of
its objects.  See [Stacks, Tag 08DZ].

## Main definitions

* `DCAG.Cohomology.SupportedComplexes.quasicoherentDerivedProperty`: the complexes with
  quasi-coherent cohomology.
* `DCAG.Cohomology.SupportedComplexes.derivedPushforwardQuasicoherent`: the derived direct image on
  `D_QCoh`.

## Main results

* `DCAG.Cohomology.SupportedComplexes.quasicoherentDerivedProperty_isClosedUnderCoproducts`:
  closure under direct sums.
* `DCAG.Cohomology.SupportedComplexes.preservesColimitsOfShape_discrete_ι_comp_derivedPushforward`:
  derived direct images.

## References

* [Stacks Project, Tag 08DZ](https://stacks.math.columbia.edu/tag/08DZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.Pretriangulated
open ExtensionByZeroModules
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.RestrictionCover

open DCAG.Duality.DerivedPushforward
  (preservesColimitsOfShape_discrete_qcqsQuasiCoherentDerivedPushforward)

universe u

namespace DCAG.Cohomology.SupportedComplexes

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Restriction to an open -/

/-- Restriction to an open of a ringed space preserves direct sums in the derived category. -/
instance preservesColimitsOfShape_discrete_jStar_mapDerivedCategory
    (X : RingedSpace.{u, u}) (U : Opens X.carrier) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (jStar U (structureSheafRing X)).mapDerivedCategory := by
  have : (jStar U (structureSheafRing X)).IsLeftAdjoint :=
    (jStarAdjunction U (structureSheafRing X)).isLeftAdjoint
  have : PreservesColimitsOfShape (Discrete I) (jStar U (structureSheafRing X)) :=
    inferInstance
  have : PreservesColimitsOfShape (Discrete I)
      ((jStar U (structureSheafRing X)).mapHomologicalComplex (ComplexShape.up ℤ)) := inferInstance
  have : PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.Q ⋙ (jStar U (structureSheafRing X)).mapDerivedCategory) :=
    preservesColimitsOfShape_of_natIso
      (jStar U (structureSheafRing X)).mapDerivedCategoryFactors.symm
  have (J : Type u) : HasColimitsOfShape (Discrete J)
      (SheafOfModules.{u} (structureSheafRing X)) := inferInstance
  have (J : Type u) : HasColimitsOfShape (Discrete J)
      (CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) :=
    inferInstanceAs (HasColimitsOfShape _ (HomologicalComplex _ _))
  exact CategoryTheory.Limits.preservesColimitsOfShape_discrete_of_essSurj_comp DerivedCategory.Q
    (jStar U (structureSheafRing X)).mapDerivedCategory I

/-! ### Quasi-coherent cohomology -/

/-- The complexes of `𝒪_X`-modules with quasi-coherent cohomology. -/
@[sga "6 II 3.7"]
abbrev quasicoherentDerivedProperty (X : Scheme.{u}) :
    ObjectProperty
      (DerivedCategory (_root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) :=
  DerivedCategoryB.derivedCategoryB
    (A := _root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)

section Main

variable (X : Scheme.{u}) (I : Type u)

/-- `D_QCoh(𝒪_X)` is closed under direct sums. -/
theorem quasicoherentDerivedProperty_isClosedUnderCoproducts :
    (quasicoherentDerivedProperty X).IsClosedUnderColimitsOfShape (Discrete I) :=
  DCAG.Duality.Supported.derivedQuasiCoherent_isClosedUnderCoproducts X I

end Main

/-! ### Derived direct images -/

section Pushforward

variable {V W : Scheme.{u}} (g : V ⟶ W) [QuasiCompact g] [QuasiSeparated g]

/-- The derived direct image `D_QCoh(𝒪_V) ⥤ D_QCoh(𝒪_W)` along a quasi-compact and quasi-separated
morphism. -/
def derivedPushforwardQuasicoherent :
    (quasicoherentDerivedProperty V).FullSubcategory ⥤
      (quasicoherentDerivedProperty W).FullSubcategory :=
  (quasicoherentDerivedProperty W).lift
    ((quasicoherentDerivedProperty V).ι ⋙
      AlgebraicGeometry.RingedSpace.derivedPushforward g.toLRSHom.toShHom)
    fun E ↦ AlgebraicGeometry.isQuasicoherent_derivedPushforward g E

/-- For `g : V ⟶ W` quasi-compact and quasi-separated, `Rg_*` preserves direct sums of objects of
`D_QCoh(𝒪_V)`. -/
theorem preservesColimitsOfShape_discrete_ι_comp_derivedPushforward (I : Type u) :
    PreservesColimitsOfShape (Discrete I)
      ((quasicoherentDerivedProperty V).ι ⋙
        AlgebraicGeometry.RingedSpace.derivedPushforward g.toLRSHom.toShHom) := by
  have := quasicoherentDerivedProperty_isClosedUnderCoproducts W I
  have : PreservesColimitsOfShape (Discrete I) (derivedPushforwardQuasicoherent g) :=
    preservesColimitsOfShape_discrete_qcqsQuasiCoherentDerivedPushforward g I
  have : PreservesColimitsOfShape (Discrete I) (quasicoherentDerivedProperty W).ι := inferInstance
  exact comp_preservesColimitsOfShape (derivedPushforwardQuasicoherent g)
    (quasicoherentDerivedProperty W).ι

end Pushforward

end DCAG.Cohomology.SupportedComplexes

end
