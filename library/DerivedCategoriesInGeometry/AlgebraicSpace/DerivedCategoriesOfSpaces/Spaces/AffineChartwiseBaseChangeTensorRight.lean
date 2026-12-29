/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineChartwiseBaseChangeTensorRight.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineBaseChangeCompCriterion
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineChartwiseBaseChangeTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorBraiding

/-!
# Affine-chartwise base change for a tensor factor on the right

The isomorphism `L g^*(A ⊗ᴸ A') ≅ L g^*A ⊗ᴸ L g^*A'` for a morphism `g` of algebraic spaces is
compatible with the commutativity constraints of the derived tensor products. Consequently the
condition `AffineChartwiseBaseChange` passes to `K ⊗ᴸ E` as well as to `E ⊗ᴸ K`: the two maps
`L(g')^*(K ⊗ᴸ E) ⟶ K' ⊗ᴸ L(g')^*E` and `L(g')^*(E ⊗ᴸ K) ⟶ L(g')^*E ⊗ᴸ K'` correspond under the
commutativity constraints.

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding`: the isomorphism
  `smallEtaleDerivedPullbackTensorIso` is compatible with the commutativity constraints.

## References

* [Stacks Project, Tag 0DKG](https://stacks.math.columbia.edu/tag/0DKG)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- For `g : X' ⟶ X` and `A, A' ∈ D(𝒪_X)`, the two isomorphisms
`Lg^*(A ⊗^L A') ≅ Lg^*A' ⊗^L Lg^*A` built from `smallEtaleDerivedPullbackTensorIso` and the
commutativity constraints of `⊗^L` agree. -/
theorem smallEtaleDerivedPullbackTensorIso_braiding {X X' : AlgebraicSpaces B S hS} (g : X' ⟶ X)
    (A A' : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    (smallEtaleDerivedModulePullback B S hS g).map
          ((smallEtaleDerivedTensorProduct B S hS X).braiding A A').hom ≫
        (smallEtaleDerivedPullbackTensorIso g).hom.app (A', A) =
      (smallEtaleDerivedPullbackTensorIso g).hom.app (A, A') ≫
        ((smallEtaleDerivedTensorProduct B S hS X').braiding
          ((smallEtaleDerivedModulePullback B S hS g).obj A)
          ((smallEtaleDerivedModulePullback B S hS g).obj A')).hom :=
  DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorIso_braiding
    (smallEtaleRingedToposHom B S hS g) (smallEtaleDerivedTensorProduct B S hS X')
    (smallEtaleDerivedTensorProduct B S hS X) A A'

end AlgebraicGeometry.Space

end
