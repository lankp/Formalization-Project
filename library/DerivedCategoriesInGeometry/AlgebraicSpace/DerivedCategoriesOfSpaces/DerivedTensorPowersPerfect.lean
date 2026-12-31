/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedTensorPowersPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleRingedSiteEssentiallySmall
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentTensorProduct
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleStructureSheafPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedOnComplement
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.CohomologyOnSites.InternalHom.EssentiallySmallInternalHom
public import Preliminaries.CohomologyOnSites.Perfect.EssentiallySmallTensorPerfect
public import Preliminaries.ModulesOnSites.Sheaf.UliftSectionsSelf
public import Preliminaries.SheavesOfModules.Topologies.CoherentInternalHomOnSite

/-!
# Products of integer tensor powers of perfect objects on an algebraic space are perfect

Let `X` be an algebraic space and let `E_1, …, E_r` be perfect objects of `D(𝒪_X)`. For every
`n ∈ ℤ^{⊕ r}` the object

`E_1^{⊗ n_1} ⊗ ⋯ ⊗ E_r^{⊗ n_r}`

of `D(𝒪_X)` is perfect. This is the family of perfect objects of Stacks 0DNE.

## Main results

* `AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj`: the derived tensor
  product of two perfect objects is perfect (Stacks 09JB).

## References

* [Stacks Project, Tag 0DNE](https://stacks.math.columbia.edu/tag/0DNE)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- **The derived tensor product of two perfect objects of `D(𝒪_X)` is perfect**
(Stacks 09JB). -/
theorem isPerfect_derivedTensorProductFunctor_obj_obj
    (E E' : DerivedCategory (Modules.{u, u} B S hS F hF))
    (hE : (smallEtaleRingedSite B S hS F hF).IsPerfect E)
    (hE' : (smallEtaleRingedSite B S hS F hF).IsPerfect E') :
    (smallEtaleRingedSite B S hS F hF).IsPerfect
      (((DCAG.SheafOfModules.derivedTensorProductFunctor
        (smallEtaleRingedSite B S hS F hF)).obj E).obj E') :=
  RingedSite.isPerfect_derivedTensorProduct_of_essentiallySmall _ _ E E' hE hE'

end AlgebraicGeometry.Space

end
