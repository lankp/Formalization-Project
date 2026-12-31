/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/KFlatPairDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.Categories.CommutingSquares

/-!
# Natural transformations on pairs of objects of the derived category

Let `(Y, O_Y)` be a ringed space. The derived category `D(O_Y)` is the localization of the K-flat
complexes at the quasi-isomorphisms. Hence a natural transformation of functors on `D(O_Y) × D(O_Y)`
is determined by its values on pairs of K-flat complexes.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.natTrans_ext_of_kFlat`: the statement.

## References

* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedPullbackTensor

universe v w u

variable (Y : RingedSpace.{u, u})

attribute [local instance] HasDerivedCategory.standard

variable [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] kFlatQPair_isLocalization

/-- Two natural transformations between functors on `D(O_Y) × D(O_Y)` are equal if they agree at
each pair of K-flat complexes. -/
theorem natTrans_ext_of_kFlat {E : Type w} [Category.{v} E]
    {A B : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ×
        DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ⥤ E}
    (α β : A ⟶ B)
    (h : ∀ K L : CochainComplex
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ,
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K →
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L →
      α.app (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) =
        β.app (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L)) :
    α = β :=
  Localization.natTrans_ext (kFlatQPair (Y := Y)) (kFlatQuasiIsoPair (Y := Y))
    (fun M ↦ CategoryTheory.NatTrans.app_eq_of_iso α β (kFlatQPairIso M)
      (h M.1.obj.as M.2.obj.as M.1.property M.2.property))

end DCAG.Cohomology.DerivedPullbackTensor

end
