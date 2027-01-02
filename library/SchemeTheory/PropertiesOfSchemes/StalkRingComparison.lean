/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/StalkRingComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ResidueField
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.StalkTensor
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# The two stalks of the structure sheaf

The stalk of the structure sheaf of a scheme is taken in `CommRingCat`, as `X.presheaf.stalk x`, or
in `RingCat`, as the ring over which the stalks of modules are formed.

## Main definitions

* `DCAG.StalkRingComparison.stalkRing`: the stalk in `RingCat`
* `DCAG.StalkRingComparison.stalkRingEquiv`: the isomorphism of the two

## Main results

* `DCAG.StalkRingComparison.isLocalRing_stalkRing` and
  `DCAG.StalkRingComparison.isNoetherianRing_stalkRing`

## Implementation notes

The instances are stated for a scheme and with the stalk written out, as it appears for sheaves of
modules: `X.sheaf` has the type `TopCat.Sheaf`, which instance search does not unfold.

## References

* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.StalkRingComparison

variable (X : Scheme.{u}) (x : X)

/-- The stalk of the structure sheaf of a scheme at `x`, taken in `RingCat`. It is an abbreviation,
since the instances below are stated for the stalk written out. -/
abbrev stalkRing : RingCat.{u} :=
  TopCat.Presheaf.stalk (C := RingCat.{u})
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.sheaf).obj x

/-- The stalk of the structure sheaf in `RingCat` is a commutative ring. -/
instance instCommRingStalkRing :
    CommRing ((TopCat.Presheaf.stalk (C := RingCat.{u})
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.sheaf).obj x : RingCat.{u}) : Type u) :=
  DCAG.StalkTensor.commRingStalk X.presheaf x

/-- The stalk of the structure sheaf in `RingCat`, as an object of `CommRingCat`. It is an
abbreviation, since only the type changes. -/
abbrev stalkCommRingCat : CommRingCat.{u} :=
  CommRingCat.of ((TopCat.Presheaf.stalk (C := RingCat.{u})
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.sheaf).obj x : RingCat.{u}) : Type u)

/-- The isomorphism of the stalks of the structure sheaf in `RingCat` and in `CommRingCat`. -/
def stalkRingEquiv :
    ((TopCat.Presheaf.stalk (C := RingCat.{u})
        (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.sheaf).obj x : RingCat.{u}) : Type u)
      ≃+* (X.presheaf.stalk x : Type u) :=
  SemilinearStalk.commStalkRingEquiv X.presheaf x

/-- The isomorphism `stalkRingEquiv` maps the germ of a function to its germ. -/
theorem stalkRingEquiv_germ (U : X.Opens) (hx : x ∈ U) (r : Γ(X, U)) :
    stalkRingEquiv X x (TopCat.Presheaf.germ (C := RingCat.{u})
        (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.sheaf).obj U x hx r)
      = X.presheaf.germ U x hx r :=
  SemilinearStalk.commStalkRingEquiv_germ X.presheaf x U hx r

/-- The stalk of the structure sheaf in `RingCat` is a local ring. -/
instance isLocalRing_stalkRing :
    IsLocalRing ((TopCat.Presheaf.stalk (C := RingCat.{u})
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.sheaf).obj x : RingCat.{u}) : Type u) :=
  (stalkRingEquiv X x).symm.isLocalRing

/-- On a locally Noetherian scheme the stalk of the structure sheaf in `RingCat` is Noetherian. -/
instance isNoetherianRing_stalkRing [IsLocallyNoetherian X] :
    IsNoetherianRing ((TopCat.Presheaf.stalk (C := RingCat.{u})
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.sheaf).obj x : RingCat.{u}) : Type u) :=
  isNoetherianRing_of_ringEquiv _ (stalkRingEquiv X x).symm

end DCAG.StalkRingComparison
