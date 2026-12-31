/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModuleKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ToposPullbackData
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackExists
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackKFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedPullback.BoundedAbovePreservation
public import Preliminaries.CohomologyOnSites.DerivedPushforward.MorphismsToDirectImageOfKInjective
public import Preliminaries.CohomologyOnSites.KFlat.KernelOfResolution
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafification

/-!
# The derived inverse image along a morphism with a representable source or target

The derived inverse image `Lf^*` of complexes of `𝒪`-modules along a morphism `f` of algebraic
spaces exists, in particular if the source or the target of `f` is represented by a scheme.

## Main results

* `hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy_ofRepresentedSource`: the source.
* `hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy_ofRepresentedTarget`: the target.
* `hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy_ofRepresented`: the source and the
  target.

## References

* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [Stacks Project, Tag 0G7E](https://stacks.math.columbia.edu/tag/0G7E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction (IsKFlat hasResolutions_isKFlat)

namespace AlgebraicGeometry.Space

universe u

/- The standard model of the derived category: the derived functors this file uses (derived
pullback, pushforward, tensor product and internal Hom on ringed sites and topoi) are stated
on it, so the statements here must be too. -/
attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

attribute [local instance] DCAG.SheafOfModules.KFlatResolution.hasTotal in
/-- The derived inverse image `Lk^*` of complexes of `𝒪`-modules exists for a morphism `k`
from the algebraic space represented by an object of the big fppf site. -/
instance hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy_ofRepresentedSource
    {T' : BigFppfOver B S hS} {Y : AlgebraicSpaces B S hS}
    (k : (⟨yoneda.obj T', isAlgebraicSpace_yoneda B S hS T'⟩ : AlgebraicSpaces B S hS) ⟶ Y) :
    (smallEtaleModulePullbackOnHomotopy B S hS k).HasLeftDerivedFunctor
      (smallEtaleModuleQuasiIso B S hS Y) :=
  hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS _

/-- The derived inverse image `Lk^*` of complexes of `𝒪`-modules exists for a morphism `k`
to the algebraic space represented by an object of the big fppf site. -/
instance hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy_ofRepresentedTarget
    {X : AlgebraicSpaces B S hS} {T : BigFppfOver B S hS}
    (k : X ⟶ (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ : AlgebraicSpaces B S hS)) :
    (smallEtaleModulePullbackOnHomotopy B S hS k).HasLeftDerivedFunctor
      (smallEtaleModuleQuasiIso B S hS ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩) :=
  hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS _

/-- The derived inverse image `Lk^*` of complexes of `𝒪`-modules exists for a morphism `k`
between algebraic spaces represented by objects of the big fppf site. -/
instance hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy_ofRepresented
    {T' T : BigFppfOver B S hS}
    (k : (⟨yoneda.obj T', isAlgebraicSpace_yoneda B S hS T'⟩ : AlgebraicSpaces B S hS) ⟶
      ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩) :
    (smallEtaleModulePullbackOnHomotopy B S hS k).HasLeftDerivedFunctor
      (smallEtaleModuleQuasiIso B S hS ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩) :=
  hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS _

end AlgebraicGeometry.Space
