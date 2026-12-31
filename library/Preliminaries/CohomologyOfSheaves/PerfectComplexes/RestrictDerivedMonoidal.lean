/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/RestrictDerivedMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.Categories.Monoidal.Rigid
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.RestrictionIsPullback
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RestrictModulesMonoidalSheafTensor
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.MapDerivedCategoryMonoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover

/-!
# Derived restriction to an open is monoidal

Let `U` be an open of a ringed space `(X, O_X)`. The restriction `D(O_X) ⥤ D(O_{X|_U})` is a
monoidal functor for the derived tensor products. So an exact pairing in `D(O_X)` restricts to one
in `D(O_{X|_U})`.

## Main definitions

* `DCAG.SheafOfModules.DerivedMonoidal.mapDerivedCategoryMonoidalOfSheafTensor`: a monoidal exact
  functor of modules that preserves colimits and K-flat complexes is monoidal on derived categories.
* `DCAG.Cohomology.LeftDualPerfect.restrictMod`: the restriction of modules to an open.
* `DCAG.Cohomology.LeftDualPerfect.restrictDerivedMonoidal`: the monoidal structure of the derived
  restriction.
* `DCAG.Cohomology.LeftDualPerfect.exactPairingRestrictOpen`: the restriction of an exact pairing.

## References

* [Stacks Project, Tag 0FPD](https://stacks.math.columbia.edu/tag/0FPD)
* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
* [Stacks Project, Tag 0FFP](https://stacks.math.columbia.edu/tag/0FFP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open TopologicalSpace DCAG.SheafOfModules.DerivedMonoidal DCAG.Cohomology.MonoidalDerived

universe u d d'

namespace DCAG.SheafOfModules.DerivedMonoidal

section Generic

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {C' : Type u} [SmallCategory.{u} C'] {J' : GrothendieckTopology C'}
  (R' : Sheaf J' CommRingCat.{u})
  [HasSheafify J' AddCommGrpCat.{u}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (Mod R)] [HasDerivedCategory.{d'} (Mod R')]

/-- Let `F` be a monoidal exact functor between the modules on two ringed sites that preserves
countable colimits and K-flat complexes. Then `F` is monoidal on the derived categories, for the
derived tensor products. -/
@[instance_reducible]
def mapDerivedCategoryMonoidalOfSheafTensor (F : Mod R ⥤ Mod R') [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesColimitsOfSize.{0, 0} F] (hmon : F.Monoidal)
    (hF : ∀ K : Complexes R, KFlat R K →
      KFlat R' ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :
    letI := derivedMonoidal R
    letI := derivedMonoidal R'
    F.mapDerivedCategory.Monoidal :=
  Functor.mapDerivedCategoryMonoidal F hF (exists_kFlat_resolution R) (exists_kFlat_resolution R')

end Generic

end DCAG.SheafOfModules.DerivedMonoidal

namespace DCAG.Cohomology.LeftDualPerfect

variable (X : RingedSpace.{u, u}) (U : Opens X)

/-- The restriction of `O_X`-modules to the open subspace `X|_U`. It is reducible since it only
abbreviates a functor. -/
abbrev restrictMod : Mod X.sheaf ⥤ Mod (X.restrict U.isOpenEmbedding).sheaf :=
  DCAG.Cohomology.ClosedSupportPerfect.restrictModulesRing X U

/-- Restriction to an open is additive. -/
instance restrictMod_additive : (restrictMod X U).Additive :=
  inferInstanceAs (RingedSpace.restrictModules X U).Additive

/-- The restriction of a K-flat complex to an open is K-flat. -/
theorem kFlat_restrictMod (K : Complexes X.sheaf) (hK : KFlat X.sheaf K) :
    KFlat (X.restrict U.isOpenEmbedding).sheaf
      (((restrictMod X U).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.kFlat_restrictComplex U K hK

/-- Restriction to an open preserves colimits. -/
instance restrictMod_preservesColimits : PreservesColimitsOfSize.{u, u} (restrictMod X U) :=
  Adjunction.leftAdjoint_preservesColimits
    (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.siteRestrictionAdjunction X U)

/-- Restriction to an open preserves colimits over index categories in the lowest universe. -/
instance restrictMod_preservesColimits₀ : PreservesColimitsOfSize.{0, 0} (restrictMod X U) :=
  preservesColimitsOfSize_shrink _

/-- Restriction to an open preserves finite limits. -/
instance restrictMod_preservesFiniteLimits : PreservesFiniteLimits (restrictMod X U) :=
  AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteLimits X U

/-- The derived restriction to an open of a ringed space is monoidal for the derived tensor
products. -/
@[instance_reducible]
def restrictDerivedMonoidal [HasDerivedCategory.{d} (Mod X.sheaf)]
    [HasDerivedCategory.{d'} (Mod (X.restrict U.isOpenEmbedding).sheaf)] :
    letI := derivedCategoryMonoidalCategory X
    letI := derivedCategoryMonoidalCategory (X.restrict U.isOpenEmbedding)
    (restrictMod X U).mapDerivedCategory.Monoidal :=
  mapDerivedCategoryMonoidalOfSheafTensor X.sheaf (X.restrict U.isOpenEmbedding).sheaf
    (restrictMod X U) (restrictModulesRingMonoidalSheafTensor X U) (kFlat_restrictMod X U)

/-- If `N` is a left dual of `M` in `D(O_X)`, then `N|_U` is a left dual of `M|_U` in
`D(O_{X|_U})`. -/
@[instance_reducible]
def exactPairingRestrictOpen [HasDerivedCategory.{d} (Mod X.sheaf)]
    [HasDerivedCategory.{d'} (Mod (X.restrict U.isOpenEmbedding).sheaf)]
    (M N : DerivedModules X.sheaf)
    (pair : letI := derivedCategoryMonoidalCategory X; ExactPairing M N) :
    letI := derivedCategoryMonoidalCategory (X.restrict U.isOpenEmbedding)
    ExactPairing ((restrictMod X U).mapDerivedCategory.obj M)
      ((restrictMod X U).mapDerivedCategory.obj N) :=
  letI := derivedCategoryMonoidalCategory X
  letI := derivedCategoryMonoidalCategory (X.restrict U.isOpenEmbedding)
  letI := restrictDerivedMonoidal X U
  ExactPairing.map _ M N

end DCAG.Cohomology.LeftDualPerfect
