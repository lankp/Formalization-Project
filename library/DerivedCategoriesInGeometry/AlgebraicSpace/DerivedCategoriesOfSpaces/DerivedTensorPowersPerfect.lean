/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedTensorPowersPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentInternalHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleStructureSheafPerfect
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Int.Basic
public import Preliminaries.CohomologyOnSites.DerivedTensor.Existence
public import Preliminaries.CohomologyOnSites.Perfect.EssentiallySmallDerivedDual
public import Preliminaries.CohomologyOnSites.Perfect.EssentiallySmallTensorPerfect

/-!
# Products of integer tensor powers of perfect objects on an algebraic space are perfect

Let `X` be an algebraic space and let `E_1, …, E_r` be perfect objects of `D(𝒪_X)`. For every
`n ∈ ℤ^{⊕ r}` the object

`E_1^{⊗ n_1} ⊗ ⋯ ⊗ E_r^{⊗ n_r}`

of `D(𝒪_X)` is perfect. This is what makes `n ↦ E_1^{⊗ n_1} ⊗ ⋯ ⊗ E_r^{⊗ n_r}` a family of
perfect objects indexed by `ℤ^{⊕ r}`, the family Stacks 0DNE considers.

## Main results

* `AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj`: the derived tensor
  product of two perfect objects is perfect (Stacks 09JB).

## Implementation notes

The small étale site of `X` is essentially small at the universe of its structure sheaf, and the
statements are the ones of an essentially small ringed site:
`AlgebraicGeometry.RingedSite.isPerfect_essentiallySmallDerivedDual` for the dual, which is
computed on a small model, and
`AlgebraicGeometry.RingedSite.isPerfect_derivedTensorProduct_of_essentiallySmall` for the
tensor product. The product of powers is then handled by
`AlgebraicGeometry.Space.derivedTensorPowerProduct_mem`, perfectness holding for `𝒪_X`
(`AlgebraicGeometry.Space.isPerfect_derivedStructureSheaf`), for the `E_j` and their duals, and
being stable under the derived tensor product.

## References

* [Stacks Project, Tag 0DNE](https://stacks.math.columbia.edu/tag/0DNE)
* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
* [Stacks Project, Tag 09JB](https://stacks.math.columbia.edu/tag/09JB)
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
