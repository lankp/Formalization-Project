/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/PerfectDualCanonicalPairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedPullbackOfADual
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Moving a perfect factor across the derived tensor product of Tag 06YU

Let `(X, O_X)` be a ringed space and `K` a perfect object of `D(O_X)` with dual
`K^∨ = RSheafHom(K, O_X)`. `DCAG.SheafOfModules.exactPairingDerivedDual` (Stacks 0FPC) makes
`(K, K^∨)` an exact pairing for `DCAG.SheafOfModules.derivedMonoidalStructure`, whose tensor
product is `DCAG.SheafOfModules.derivedTensor` on the nose. The derived tensor product used by
Fourier–Mukai transforms, the projection formula and the derived pullback is instead
`DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor`, the tensor product on the nose of
`DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal`; the two bifunctors are not
definitionally equal, and are compared by `DCAG.SheafOfModules.derivedTensorCanonicalIso`.

Both monoidal structures are re-seatings of the one monoidal structure
`DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal`, with the same unit, so the exact pairing
transports from the first to the second: that is
`DCAG.SheafOfModules.exactPairingDerivedDualCanonical`
(`Preliminaries.CohomologyOfSheaves.InternalHom.DerivedPullbackOfADual`).
With it, Mathlib's
`CategoryTheory.tensorRightHomEquiv`, `CategoryTheory.tensorLeftHomEquiv` and their naturality
apply verbatim to `derivedTensorProductFunctor`, together with the associator and the Koszul
braiding of `canonicalDerivedMonoidal` and `canonicalDerivedSymmetric` (and
`CategoryTheory.BraidedCategory.exactPairing_swap` for the pairing `(K^∨, K)`).

## Main definitions

* `DCAG.SheafOfModules.derivedTensorRightHomEquiv`,
  `DCAG.SheafOfModules.derivedTensorLeftHomEquiv`: `Hom(A ⊗^L K, B) = Hom(A, B ⊗^L K^∨)` and
  `Hom(K ⊗^L A, B) = Hom(A, K^∨ ⊗^L B)` for `derivedTensorProductFunctor`. Their naturality is
  Mathlib's `tensorRightHomEquiv_naturality` and `tensorLeftHomEquiv_naturality`, read with the
  same local instances.

## References

* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  (K : DerivedCategory (StructureSheafModules Rc))

/-- **`Hom(K ⊗^L A, B) = Hom(A, K^∨ ⊗^L B)`** for a perfect `K`, with `⊗^L` the derived tensor
product of Tag 06YU: Mathlib's `CategoryTheory.tensorLeftHomEquiv` for the exact pairing
`(K^∨, K)`, the swap (`CategoryTheory.BraidedCategory.exactPairing_swap`, for the Koszul symmetry
`DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric`) of
`exactPairingDerivedDualCanonical`. -/
def derivedTensorLeftHomEquiv (hK : (ringedSite Rc).IsPerfect K)
    (A B : DerivedCategory (StructureSheafModules Rc)) :
    (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Rc).obj K).obj A ⟶ B) ≃
      (A ⟶ ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Rc).obj
        (derivedDual Rc K)).obj B) :=
  @tensorLeftHomEquiv _ _ (DerivedMonoidal.canonicalDerivedMonoidal Rc) A (derivedDual Rc K) K B
    (@BraidedCategory.exactPairing_swap _ _ (DerivedMonoidal.canonicalDerivedMonoidal Rc)
      (DerivedMonoidal.canonicalDerivedSymmetric Rc).toBraidedCategory K (derivedDual Rc K)
      (exactPairingDerivedDualCanonical Rc K hK))

end DCAG.SheafOfModules

end
