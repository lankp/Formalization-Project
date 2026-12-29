/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProjectiveCompletionModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison
public import SchemeTheory.Descent.BigSiteColimits.AffineCechSheafCondition
public import SchemeTheory.Descent.BigSiteColimits.AffineDescent
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Preliminaries.ModulesOnSites.Tensor
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank

/-!
# The module `ℰ ⊕ 𝒪_X` of the projective completion of a vector bundle

Let `X` be an algebraic space and `ℰ` a finite locally free `𝒪_X`-module of rank `r` on its small
étale site. The projective completion of the vector bundle of `ℰ` is the projective bundle of
`ℰ ⊕ 𝒪_X` (Stacks 0ERW, proof). This file shows that `ℰ ⊕ 𝒪_X` is again finite locally free, of
rank `r + 1`, and quasi-coherent, in the forms the projective bundle of a module asks for.

The argument is local and categorical. On a member `V` of a covering on which `ℰ|_V` is a
coproduct of `r` copies of `𝒪_V`, the restriction `(ℰ ⊕ 𝒪_X)|_V = ℰ|_V ⊕ 𝒪_V` is a coproduct of
`r + 1` copies, restriction being additive. A coproduct of copies of the structure sheaf has a
global presentation, so a finite locally free module of constant rank is quasi-coherent.

## Main definitions

* `AlgebraicGeometry.Space.addUnit`: the module `ℰ ⊕ 𝒪`, and
  `AlgebraicGeometry.Space.addUnitInr` the inclusion of its summand `𝒪` and
  `AlgebraicGeometry.Space.addUnitSnd` the projection to it.

## References

* [Stacks Project, Tag 0ERW](https://stacks.math.columbia.edu/tag/0ERW)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)

/-- The module `ℰ ⊕ 𝒪` on an algebraic space, whose projective bundle is the projective completion
of the vector bundle of `ℰ`. -/
abbrev addUnit (E : Modules.{u, u} B S hS F hF) : Modules.{u, u} B S hS F hF :=
  E ⊞ SheafOfModules.unit _

/-- The inclusion `𝒪 ⟶ ℰ ⊕ 𝒪` of the second summand. -/
def addUnitInr (E : Modules.{u, u} B S hS F hF) : SheafOfModules.unit _ ⟶ addUnit hF E :=
  biprod.inr

end AlgebraicGeometry.Space

end
