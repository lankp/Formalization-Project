/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedStalk/ClosedImmersionPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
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
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.SheavesOfModules.Colimits
import Preliminaries.SheavesOfModules.StalkExactness

/-!
# Direct image along a closed embedding

For a morphism $i$ of ringed spaces whose map of spaces is a closed embedding, the direct image of
modules is exact, so $Ri_*$ is $i_*$ on complexes.  The stalks of $i_*M$ vanish outside the image.

## Main definitions

* `DCAG.ClosedImmersion.derivedPushforwardIsoMapDerivedCategory`: $Ri_* \cong i_*$ if $i_*$ is right
  exact.

## Main results

* `DCAG.ClosedImmersion.isZero_stalk_modulePushforward_of_notMemRange`: the stalks of $i_*M$ vanish
  outside the image of $i$.

## References

* [Stacks Project, Tag 00AE](https://stacks.math.columbia.edu/tag/00AE)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

namespace DCAG.ClosedImmersion

universe u

attribute [local instance] HasDerivedCategory.standard

variable {Z X : RingedSpace.{u, u}} (i : Z ⟶ X)

/-- If the direct image $i_*$ of modules is right exact, then $Ri_*$ is the functor that $i_*$
induces on derived categories. -/
def derivedPushforwardIsoMapDerivedCategory
    [PreservesFiniteColimits (modulePushforward i)] :
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward i ≅
      (modulePushforward i).mapDerivedCategory :=
  (mapDerivedCategoryIsoTotalRightDerived (modulePushforward i)).symm

/-- For a closed embedding $i$, the stalk of $i_*M$ at a point outside the image vanishes. -/
theorem isZero_stalk_modulePushforward_of_notMemRange
    (hi : Topology.IsClosedEmbedding (ConcreteCategory.hom i.hom.base))
    (M : SheafOfModules.{u} (structureSheafRing Z)) (x : X.carrier)
    (hx : x ∉ Set.range (ConcreteCategory.hom i.hom.base)) :
    IsZero ((AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing X) x).obj
      ((modulePushforward i).obj M)) := by
  rw [AlgebraicGeometry.SheafOfModules.isZero_stalkFunctor_obj_iff]
  exact IsZero.of_iso (isZero_zero AddCommGrpCat.{u})
    ((ClosedImmersionSheaves.isTerminalStalkPushforwardOfNotMemRange
      i.hom.base M.isSheaf hi x hx).uniqueUpToIso HasZeroObject.zeroIsTerminal)

end DCAG.ClosedImmersion

end
