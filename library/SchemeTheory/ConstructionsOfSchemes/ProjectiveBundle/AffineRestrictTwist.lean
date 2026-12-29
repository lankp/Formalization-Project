/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/AffineRestrictTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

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
# The projective bundle over an affine open, with its twist

Let `ℰ` be a quasi-coherent module on a scheme `X`, `V ⊆ X` an affine open and `𝒢` a
quasi-coherent module on `V` identified with `ℰ|_V`. This file identifies the part `π ⁻¹ V` of
the projective bundle `π : 𝐏(ℰ) ⟶ X` lying over `V` with the projective bundle `𝐏(𝒢)` over `V`,
**together with the twist `𝒪(1)`**: the isomorphism lies over `V` and carries `𝒪_{𝐏(ℰ)}(1)`
restricted to `π ⁻¹ V` to `𝒪_{𝐏(𝒢)}(1)`.

## The route

Over the affine base `V` the bundle `𝐏(𝒢)` is its own chart at the top open
(`DCAG.FiniteMorphismProjective.projTopIso`), the `Proj` of the graded ring `Γ(V, Sym(𝒢))`;
and `π ⁻¹ V` is the image of the chart of `𝐏(ℰ)` over `V`, the `Proj` of `Γ(V, Sym(ℰ))`. The
first graded ring is the base change of `Sym Γ(ℰ, V)` along the restriction of functions
`Γ(X, V) ⟶ Γ(V, ⊤)` (`DCAG.SymSectionsBaseChange.symSectionTensorEquiv`), that restriction is
bijective, so the base change collapses (`DCAG.ProjectiveBundle.tensorCollapse`), and
`Sym Γ(ℰ, V)` is the second graded ring (`DCAG.SymGraded.AffinePieces.symSectionAlgEquiv`).
The resulting graded isomorphism is compatible with the structure maps from the functions on `V`,
so the two `Proj`s are isomorphic over `V`. The twists are read through the chart
identifications of the two canonical twist data and the comparison of twisting sheaves
`DCAG.ProjTwistComparison.twistMap`, which is invertible along a graded isomorphism, this being
a degreewise localization away from `1`.

## Not done here

This is the base change of a projective bundle together with its twist along the inclusion of an
**affine** open only. The base change along an arbitrary morphism, of which this is the chart, is
not drawn: it needs the chart isomorphisms over the affine opens of the new base to be glued,
for instance through the tautological epimorphisms onto the twists.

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

/-- **The degree-one twist on the chart of `𝐏(ℰ)` over `V` is the twisting sheaf**, through the
chart identification of the canonical twist datum. -/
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
