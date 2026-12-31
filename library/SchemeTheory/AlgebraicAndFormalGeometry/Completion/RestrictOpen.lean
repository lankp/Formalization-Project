/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/RestrictOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.Divisors.CoherentPullback.Basic
import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic

/-!
# Restriction of coherent modules along open immersions

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace DCAG.Algebraization

/-- The restriction of a coherent module on a locally Noetherian scheme along an open immersion is
coherent. -/
lemma isCoherent_restrict_of_isOpenImmersion {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] [IsLocallyNoetherian X] (M : X.Modules) [M.IsCoherent] :
    ((Scheme.Modules.restrictFunctor f).obj M).IsCoherent :=
  have : IsLocallyNoetherian Y := isLocallyNoetherian_of_isOpenImmersion f
  have : M.IsFinitePresentation := SheafOfModules.isFinitePresentation_of_isCoherent M
  DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFinitePresentation _
    (DCAG.AlgebraicGeometry.CoherentTFAE.isFinitePresentation_restrict f M)

end DCAG.Algebraization
