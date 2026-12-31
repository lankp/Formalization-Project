/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedPullbackOfADual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.ReseatExactPairing
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackMonoidalFunctor
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualLeftDual

/-!
# The derived pullback of the dual of a perfect object

Let `f : X ⟶ Y` be a morphism of ringed spaces and let `E` be a perfect object of `D(O_Y)` with
perfect derived pullback. The derived pullback is monoidal, so `Lf^*(E^∨)` is a left dual of
`Lf^*E`. Duals are unique, so `Lf^*(E^∨) ≅ (Lf^*E)^∨`.

## Main definitions

* `DCAG.SheafOfModules.derivedPullbackDerivedDualIso`: the isomorphism.

## References

* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

namespace DCAG.SheafOfModules

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

section Canonical

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  (K : DerivedCategory (StructureSheafModules Rc))

/-- For a perfect object `K`, the derived dual is a left dual for the monoidal structure
`DerivedMonoidal.canonicalDerivedMonoidal`. -/
@[instance_reducible]
def exactPairingDerivedDualCanonical (hK : (ringedSite Rc).IsPerfect K) :
    @ExactPairing _ _ (DerivedMonoidal.canonicalDerivedMonoidal Rc) K (derivedDual Rc K) :=
  @exactPairingReseatOfReseat _ _ (DerivedMonoidal.derivedMonoidal Rc) _ _ _
    (derivedTensorMonoidalIso Rc) (DerivedMonoidal.monoidalTensorCanonicalIso Rc)
    (DerivedMonoidal.canonicalUnitIso Rc) K (derivedDual Rc K)
    (exactPairingDerivedDual Rc K hK)

end Canonical

section Pullback

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

/-- The derived pullback of the derived dual is a left dual of the derived pullback. See also
[SGA 6, Expose I, 7.8]. -/
@[instance_reducible]
def exactPairingDerivedPullbackDual (E : DerivedCategory (StructureSheafModules Y.sheaf))
    (hE : (ringedSite Y.sheaf).IsPerfect E) :
    @ExactPairing _ _ (DerivedMonoidal.canonicalDerivedMonoidal X.sheaf)
      ((derivedPullback f).obj E) ((derivedPullback f).obj (derivedDual Y.sheaf E)) :=
  @ExactPairing.map _ _ _ _ (DerivedMonoidal.canonicalDerivedMonoidal Y.sheaf)
    (DerivedMonoidal.canonicalDerivedMonoidal X.sheaf) (derivedPullback f)
    (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackMonoidal f) E (derivedDual Y.sheaf E)
    (exactPairingDerivedDualCanonical Y.sheaf E hE)

/-- For a perfect object `E` of `D(O_Y)` with perfect derived pullback, the isomorphism
`Lf^*(E^∨) ≅ (Lf^*E)^∨` of the two left duals of `Lf^*E`. -/
def derivedPullbackDerivedDualIso (E : DerivedCategory (StructureSheafModules Y.sheaf))
    (hE : (ringedSite Y.sheaf).IsPerfect E)
    (hfE : (ringedSite X.sheaf).IsPerfect ((derivedPullback f).obj E)) :
    (derivedPullback f).obj (derivedDual Y.sheaf E) ≅
      derivedDual X.sheaf ((derivedPullback f).obj E) :=
  @rightDualIso _ _ (DerivedMonoidal.canonicalDerivedMonoidal X.sheaf) _ _ _
    (exactPairingDerivedPullbackDual f E hE)
    (exactPairingDerivedDualCanonical X.sheaf ((derivedPullback f).obj E) hfE)

end Pullback

end DCAG.SheafOfModules

end
