/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/SupportedSectionsDirectSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDirectSums
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportClosedSubset.QuasicoherentSupportedComplexes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedDirectSums
public import Mathlib.Topology.Constructible
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts

public import Preliminaries.CohomologyOfSheaves.RingedSpace.DerivedPushforward
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.SupportedSectionsCanonicalMaps
public import Preliminaries.DerivedCategories.Elementary
public import Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts

public import Preliminaries.SheavesOfModules.Quasicoherent
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohomology with support in a closed subset commutes with direct sums

Let `X` be a scheme and let `T ⊆ X` be a closed subset whose complement `U = X ∖ T` is a
retrocompact open.  Then the derived functor `R𝓗_T : D(𝒪_X) ⥤ D(𝒪_X|_T)` of sections supported
on `T` commutes with arbitrary direct sums of objects of `D_QCoh(𝒪_X)`.

## Main results

* `preservesColimitsOfShape_discrete_ι_comp_derivedPushforward`: the derived direct image of a
  quasi-compact quasi-separated morphism of schemes, read on the unbounded derived category of
  modules over the underlying ringed space, preserves `I`-indexed direct sums of `D_QCoh`.

## References

* [Stacks Project, Lemma 36.6.3 (Tag 0G7H)](https://stacks.math.columbia.edu/tag/0G7H)
* [Stacks Project, Lemma 20.34.6 (Tag 0G72)](https://stacks.math.columbia.edu/tag/0G72)
* [Stacks Project, Lemma 36.4.5 (Tag 08DZ)](https://stacks.math.columbia.edu/tag/08DZ)
* [Stacks Project, Lemma 20.34.2 (Tag 0AEF)](https://stacks.math.columbia.edu/tag/0AEF)
* [Stacks Project, Lemma 13.34.1 (Tag 0CRG)](https://stacks.math.columbia.edu/tag/0CRG)
* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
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

/-! ### Restriction to an open subspace -/

/-- **Restriction to an open subspace, read on unbounded derived categories, preserves
`I`-indexed direct sums.** -/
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
  exact preservesColimitsOfShape_discrete_of_essSurj_comp DerivedCategory.Q
    (jStar U (structureSheafRing X)).mapDerivedCategory I

/-! ### Stacks 0G7H -/

/-- `D_QCoh(𝒪_X)` for a scheme `X`, as a property of objects of the unbounded derived category
of `𝒪_X`-modules taken over the underlying ringed space: the objects all of whose cohomology
sheaves are quasi-coherent.

This is `DCAG.Duality.derivedQuasiCoherent X` with the base sheaf of rings spelled
`structureSheafRing X.toRingedSpace` rather than `X.ringCatSheaf`, which is the spelling the rest
of this directory uses. -/
@[sga "6 II 3.7"]
abbrev quasicoherentDerivedProperty (X : Scheme.{u}) :
    ObjectProperty
      (DerivedCategory (_root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) :=
  DerivedCategoryB.derivedCategoryB
    (A := _root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)

section Main

variable (X : Scheme.{u}) (I : Type u)

/-- `D_QCoh(𝒪_X)` is closed under `I`-indexed direct sums. -/
theorem quasicoherentDerivedProperty_isClosedUnderCoproducts :
    (quasicoherentDerivedProperty X).IsClosedUnderColimitsOfShape (Discrete I) :=
  DCAG.Duality.Supported.derivedQuasiCoherent_isClosedUnderCoproducts X I

end Main

/-! ### Stacks 08DZ for the derived direct image of a morphism of ringed spaces -/

section Pushforward

variable {V W : Scheme.{u}} (g : V ⟶ W) [QuasiCompact g] [QuasiSeparated g]

/-- The derived direct image along a quasi-compact quasi-separated morphism of schemes `g`,
corestricted to the quasi-coherent derived categories: `D_QCoh(𝒪_V) ⥤ D_QCoh(𝒪_W)`. -/
def derivedPushforwardQuasicoherent :
    (quasicoherentDerivedProperty V).FullSubcategory ⥤
      (quasicoherentDerivedProperty W).FullSubcategory :=
  (quasicoherentDerivedProperty W).lift
    ((quasicoherentDerivedProperty V).ι ⋙
      AlgebraicGeometry.RingedSpace.derivedPushforward g.toLRSHom.toShHom)
    fun E ↦ AlgebraicGeometry.isQuasicoherent_derivedPushforward g E

/-- For a quasi-compact quasi-separated morphism of schemes `g`, the unbounded derived direct image
`Rg_*` preserves `I`-indexed direct sums of objects of `D_QCoh(𝒪_V)`. -/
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
