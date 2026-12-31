/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeRegularImmersion/Containing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyPi
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import SchemeTheory.CohomologyOfSchemes.DerivedPushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.Qcqs
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Divisors.Chart
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.EffectiveCartier.RelativeDifference
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic

/-!
# The inclusion of a fiber

The inclusion of a fiber of a morphism of schemes is affine.

## Main results

* `DCAG.AlgebraicGeometry.isAffineHom_fiberι`

## References

* [Stacks Project, Tag 063W](https://stacks.math.columbia.edu/tag/063W)
* [Stacks Project, Tag 062Y](https://stacks.math.columbia.edu/tag/062Y)
* [Stacks Project, Tag 046Y](https://stacks.math.columbia.edu/tag/046Y)
* [Stacks Project, Tag 063G](https://stacks.math.columbia.edu/tag/063G)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace DCAG.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}}

/-- The inclusion of a fiber of a morphism of schemes is affine: it is a base change of a morphism
from the spectrum of a field. -/
instance isAffineHom_fiberι (f : X ⟶ S) (s : S) : IsAffineHom (f.fiberι s) := by
  have : IsAffineHom (S.fromSpecResidueField s) :=
    ⟨fun _ _ ↦ IsAffineOpen.of_subsingleton (fun _ _ _ _ ↦ Subsingleton.elim _ _)⟩
  exact MorphismProperty.of_isPullback (P := @IsAffineHom)
    (CategoryTheory.IsPullback.of_hasPullback f (S.fromSpecResidueField s)).flip inferInstance

end DCAG.AlgebraicGeometry

end
