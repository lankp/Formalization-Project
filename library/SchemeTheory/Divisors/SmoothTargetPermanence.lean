/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularImmersion/SmoothTargetPermanence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.CategoryTheory.Limits.EpiMono
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelationSheaves
public import Preliminaries.ModulesOnSites.Sheaf.FlatSheafification
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeLocallySurjective
public import Preliminaries.SheavesOfModules.EvaluationZero
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackUnit
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.Independence
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.Divisors.Stalkwise
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Composition
public import SchemeTheory.MorphismsOfSchemes.Affine.MorphismRestrictAppTop
public import SchemeTheory.MorphismsOfSchemes.PartTwo.Basic
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentExistence
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf
public import SchemeTheory.Schemes.Smooth.TildeTransport

/-!
# The ideal sheaf of a Koszul-regular closed immersion

The ideal sheaf of a Koszul-regular closed immersion is Koszul-regular on the target.

## Main results

* `DCAG.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularIdealSheaf_definingIdealOfHom`

## References

* [Stacks Project, Tag 063J](https://stacks.math.columbia.edu/tag/063J)
* [Stacks Project, Tag 067Q](https://stacks.math.columbia.edu/tag/067Q)
* [Stacks Project, Tag 067S](https://stacks.math.columbia.edu/tag/067S)
* [Stacks Project, Tag 0693](https://stacks.math.columbia.edu/tag/0693)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.RegularIdealSheaf

universe u

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

section SourceLocal

variable {Y X : Scheme.{u}}

/-- The coborder of the image of a closed immersion is the target. -/
private theorem mem_coborderRange_of_isClosedImmersion (g : Y ⟶ X) [IsClosedImmersion g]
    (x : X) : x ∈ g.coborderRange := by
  change x ∈ coborder (Set.range g.base)
  rw [g.isClosedEmbedding.isClosed_range.coborder_eq]
  exact Set.mem_univ x

/-- The ideal sheaf of a Koszul-regular closed immersion is Koszul-regular. -/
theorem isKoszulRegularIdealSheaf_definingIdealOfHom (g : Y ⟶ X) [IsClosedImmersion g]
    (hg : IsKoszulRegularImmersion g) :
    IsKoszulRegularIdealSheaf X.toLocallyRingedSpace.toRingedSpace (definingIdealOfHom g) := by
  have h1 := (isKoszulRegularIdealSheaf_restrictSubmodule_iff g.coborderRange
      (definingIdealOfHom g)).mp
    ((isKoszulRegularImmersion_iff g _
      (restrictSubmodule_coborderRange_definingIdealOfHom g)).mp hg)
  intro x hx
  obtain ⟨U, hxU, -, r, f, hK, hG⟩ := h1 x (mem_coborderRange_of_isClosedImmersion g x) hx
  exact ⟨U, hxU, r, f, hK, hG⟩

end SourceLocal

end DCAG.AlgebraicGeometry.RegularIdealSheaf

end
