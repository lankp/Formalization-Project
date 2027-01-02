/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/InternalHomPullbackAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackFlatPseudoCoherent
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import Preliminaries.CohomologyOfSheaves.InternalHom.StrictlyPerfectHomKFlatSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import SchemeTheory.LimitsOfSchemes.AlgebraicGeometry.TopDegreeBaseChange.Basic

/-!
# Exact functors and bounded below objects

## Main results

* `DCAG.Cohomology.DerivedInternalHomPullback.isGE_mapDerivedCategory_obj`: an exact functor carries
  an object of the derived category with zero cohomology below `n` to such an object.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open AlgebraicGeometry

namespace DCAG.Cohomology.DerivedInternalHomPullback

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (h : X ⟶ Y)

/-- An exact functor read on derived categories preserves lower bounds on cohomology. -/
theorem isGE_mapDerivedCategory_obj {C D : Type*} [Category C] [Category D] [Abelian C]
    [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (K : DerivedCategory C) (a : ℤ)
    (hK : K.IsGE a) : (F.mapDerivedCategory.obj K).IsGE a := by
  rw [DerivedCategory.isGE_iff] at hK ⊢
  intro i hi
  exact (F.map_isZero (hK i hi)).of_iso
    ((DCAG.DerivedCategoryHomology.mapDerivedCategoryHomologyIso F i).app K)

section Truncation

attribute [local implicit_reducible] structureSheafRing CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

/-- The derived pullback commutes with the shift. -/
private instance : (derivedPullbackFunctor h).CommShift ℤ :=
  DCAG.Cohomology.KFlatDerivedPullback.instCommShiftDerivedPullback h

/-- The derived pullback is an exact functor. -/
private instance : (derivedPullbackFunctor h).IsTriangulated :=
  DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_isTriangulated h

end Truncation

end DCAG.Cohomology.DerivedInternalHomPullback

end
