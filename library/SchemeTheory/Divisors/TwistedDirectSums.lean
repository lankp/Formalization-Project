/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/TwistedDirectSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedCategory.CohomologyPresheafSheafification
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.LerayForDerivedSections
public import Preliminaries.CohomologyOfSheaves.RingedSpace.DerivedPushforward
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.DerivedCategories.DerivedAcyclic.BoundedBelowComparison
public import Preliminaries.DerivedCategories.DerivedCategory.PostcomposedTotalRightDerived
public import Preliminaries.DerivedCategories.DerivedGlobalSections
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationHomology
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Sheaf.UngradedAlgebras
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.CohomologyOfSchemes.AlgebraicGeometry.Cohomology.UniformVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.AffineDiagonal
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import SchemeTheory.CohomologyOfSchemes.TotalDirectImage.PreimageSectionsVanishing
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.Divisors.AlgebraicGeometry.Blowup.Basic
public import SchemeTheory.Divisors.TwistDegreeOne
public import SchemeTheory.LimitsOfSchemes.BaseChangeVanishing
public import SchemeTheory.LimitsOfSchemes.CohomologyLinear
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic

/-!
# The twisting sheaves on an affine blowup

Let `I` be an ideal of a ring `A`. The blowup of `Spec A` in `I` is quasi-separated, and it carries
the twisting sheaves `𝒪(q)`.

## Main definitions

* `DCAG.Blowup.blowUpTwist`: the twisting sheaf `𝒪(q)` on the blowup.

## References

* [Stacks Project, Tag 01AI](https://stacks.math.columbia.edu/tag/01AI)
* [Stacks Project, Tag 01FF](https://stacks.math.columbia.edu/tag/01FF)
* [Stacks Project, Tag 0AG6](https://stacks.math.columbia.edu/tag/0AG6)
* [Stacks Project, Tag 0AG7](https://stacks.math.columbia.edu/tag/0AG7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG.Blowup

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The blowup of an affine scheme is quasi-separated. -/
instance quasiSeparatedSpace_blowUpSpec : QuasiSeparatedSpace (blowUpSpec I) :=
  quasiSeparatedSpace_of_quasiSeparated (toSpec I)

/-- The twisting sheaf `𝒪(q)` on the blowup of `Spec A` in `I`. -/
abbrev blowUpTwist (q : ℤ) : (blowUpSpec I).Modules :=
  AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (reesGrading I) q

end DCAG.Blowup

end
