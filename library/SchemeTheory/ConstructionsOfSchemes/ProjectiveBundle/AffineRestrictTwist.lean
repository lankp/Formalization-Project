/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/AffineRestrictTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.Meromorphic.AffineSections
public import SchemeTheory.Schemes.AffineBaseChangeIso.AffineSections
public import SchemeTheory.Schemes.PullbackSections.Affine
public import SchemeTheory.ConstructionsOfSchemes.SymSectionsBaseChange.Unit
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.SectionRing
public import Preliminaries.CommutativeAlgebra.SymmetricPower.BaseChange
public import Preliminaries.CommutativeAlgebra.SymmetricPower.Presentation
public import Mathlib.RingTheory.TensorProduct.Maps
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Bridge
public import Preliminaries.DifferentialGradedSheaves.SheafSymmetricAlgebra.Transport
public import Preliminaries.SheavesOfModules.AffineSymmetricAlgebra.BaseChange
public import Preliminaries.SheavesOfModules.AffineSymmetricAlgebra.GradedPieces
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Bijective
public import SchemeTheory.ConstructionsOfSchemes.Blowup.ProjBaseChangeGlobal
public import SchemeTheory.Divisors.ProjRegrading
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.TautologicalMap

/-!
# The twist of a projective bundle on a chart

## Main definitions

* `DCAG.ProjectiveBundle.chartTwistIso`: over an affine open `V`, the inverse image of `𝒪(1)` on the
  chart `Proj Γ(V, Sym ℰ)` of `ℙ(ℰ)` is the sheaf `𝒪(1)` of the graded ring.

## References

* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.SymGraded
open scoped TensorProduct

universe u

namespace DCAG.ProjectiveBundle

/-! ### The graded ring of sections over an affine open -/

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (hqc : IsQuasicoherentPieces E)
  {V : X.Opens} (hV : IsAffineOpen V) (G : V.toScheme.Modules) [G.IsQuasicoherent]
  (hqcG : IsQuasicoherentPieces G) (eG : E.restrict V.ι ≅ G)

/-- The isomorphism of the inverse image of `𝒪(1)` on the chart of `ℙ(ℰ)` over the affine open `V`
with the sheaf `𝒪(1)` on `Proj Γ(V, Sym ℰ)`. -/
def chartTwistIso :
    (Scheme.Modules.pullback ((relativeProj (schemeSheafGradedAlgebra E hqc)).chart V hV)).obj
        (DCAG.ProjectiveBundleSplitting.tautologicalTwist E hqc) ≅
      AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
        ((schemeSheafGradedAlgebra E hqc).grading V) 1 :=
  ((Scheme.Modules.restrictFunctorIsoPullback
      ((relativeProj (schemeSheafGradedAlgebra E hqc)).chart V hV)).app _).symm ≪≫
    (projectiveBundleTwistData E hqc).chartData.chartIso V hV 1

end DCAG.ProjectiveBundle

end
