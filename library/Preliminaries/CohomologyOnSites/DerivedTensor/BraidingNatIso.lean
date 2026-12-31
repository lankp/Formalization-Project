/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/BraidingNatIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.ConstraintNaturality

/-!
# The commutativity constraint of a derived tensor product as an isomorphism of bifunctors

Let `(C, O)` be a ringed site and `T` a derived tensor product on it
(`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct`). The isomorphisms `A ⊗^𝐋_O B ≅ B ⊗^𝐋_O A` of
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.braidingIso` are the components of the morphism
of bifunctors `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.braidingTrans`, so this morphism
is invertible. At an object `B` it gives an isomorphism of functors `B ⊗^𝐋_O - ≅ - ⊗^𝐋_O B`, which
transports an adjunction with one of them as left adjoint to an adjunction with the other.

## Main definitions

* `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.braidingNatIso`: the commutativity
  constraint as an isomorphism of bifunctors `- ⊗^𝐋_O - ≅ (- ⊗^𝐋_O -)ᶠˡⁱᵖ`.
* `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.tensorFlipSlotIso`: its value at an
  object `B`, an isomorphism of functors `B ⊗^𝐋_O - ≅ - ⊗^𝐋_O B`.

## Main results

* `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.isIso_braidingTrans`: the commutativity
  constraint of a derived tensor product is invertible as a morphism of bifunctors.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] _root_.SheafOfModules.monoidalCategorySheafTensor
  _root_.SheafOfModules.symmetricCategorySheafTensor
  _root_.SheafOfModules.monoidalPreadditiveSheafTensor
  _root_.SheafOfModules.monoidalClosedSheafTensor
  _root_.SheafOfModules.preservesColimit_tensorRight_sheafTensor

namespace DCAG.DerivedTensor.RingedSite

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K L : CochainComplex (Modules X.O) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

namespace DerivedTensorProduct

variable (T : DerivedTensorProduct X.O)

/-- At a pair of objects the commutativity constraint of a derived tensor product, read as a
morphism of bifunctors, is invertible: it is the isomorphism `braidingIso` there. -/
theorem isIso_braidingTrans_app_app (A B : DerivedModules X.O) :
    IsIso (((braidingTrans X T).app A).app B) := by
  rw [← braidingIso_hom_eq]
  infer_instance

/-- At an object the commutativity constraint of a derived tensor product is invertible as a
morphism of functors, because it is invertible at every object of the remaining variable. -/
theorem isIso_braidingTrans_app (A : DerivedModules X.O) :
    IsIso ((braidingTrans X T).app A) :=
  have := isIso_braidingTrans_app_app X T A
  NatIso.isIso_of_isIso_app _

/-- **The commutativity constraint of a derived tensor product is invertible as a morphism of
bifunctors**, since its components are the isomorphisms `braidingIso`. -/
theorem isIso_braidingTrans : IsIso (braidingTrans X T) :=
  have := isIso_braidingTrans_app X T
  NatIso.isIso_of_isIso_app _

/-- **The commutativity constraint of a derived tensor product as an isomorphism of
bifunctors**: `- ⊗^𝐋_O - ≅ (- ⊗^𝐋_O -)ᶠˡⁱᵖ`. This is
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.braidingTrans`, which is invertible by
`isIso_braidingTrans`. -/
def braidingNatIso : T.tensor ≅ T.tensor.flip :=
  haveI := isIso_braidingTrans X T
  asIso (braidingTrans X T)

/-- **The commutativity constraint read at one object**: an isomorphism of functors
`B ⊗^𝐋_O - ≅ - ⊗^𝐋_O B`. This is the isomorphism along which an adjunction whose left adjoint
tensors on one side is transported to one whose left adjoint tensors on the other. -/
def tensorFlipSlotIso (B : DerivedModules X.O) : T.tensor.obj B ≅ T.tensor.flip.obj B :=
  (braidingNatIso X T).app B

end DerivedTensorProduct

end DCAG.DerivedTensor.RingedSite

end
