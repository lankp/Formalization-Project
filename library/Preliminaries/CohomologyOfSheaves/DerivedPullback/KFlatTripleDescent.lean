/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/KFlatTripleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.CommutingSquares
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.KFlatPairDescent
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# Natural transformations on triples of objects of the derived category

Let `(Y, O_Y)` be a ringed space. A natural transformation of functors on `D(O_Y) × D(O_Y) × D(O_Y)`
is determined by its values on triples of K-flat complexes.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.kFlatQTriple_isLocalization`: the category `D(O_Y)³` is a
  localization of the triples of K-flat complexes.
* `DCAG.Cohomology.DerivedPullbackTensor.natTrans_ext_of_kFlat₃`: the statement on natural
  transformations.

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

/-- The functor from triples of K-flat objects of the homotopy category to `D(O_Y)³`. It is
reducible since it only abbreviates a product of functors. -/
abbrev kFlatQTriple := (kFlatQY (Y := Y)).prod (kFlatQPair (Y := Y))

/-- The quasi-isomorphisms between triples of K-flat objects. It is reducible since it only
abbreviates a product of morphism properties. -/
abbrev kFlatQuasiIsoTriple :=
  (CochainComplex.KFlatBifunctor.kFlatQuasiIso
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).prod
    (kFlatQuasiIsoPair (Y := Y))

attribute [local instance] kFlatQPair_isLocalization

/-- The category `D(O_Y)³` is the localization of the triples of K-flat objects at the
quasi-isomorphisms. -/
theorem kFlatQTriple_isLocalization :
    (kFlatQTriple (Y := Y)).IsLocalization (kFlatQuasiIsoTriple (Y := Y)) := by
  have := DCAG.DerivedTensor.RingedSite.kFlatQ_isLocalization Y.sheaf
  have : (CochainComplex.KFlatBifunctor.kFlatQuasiIso
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).ContainsIdentities := by
    infer_instance
  have : (kFlatQuasiIsoPair (Y := Y)).ContainsIdentities := by infer_instance
  exact Functor.IsLocalization.prod (kFlatQY (Y := Y)) _ (kFlatQPair (Y := Y)) _

/-- The image in `D(O_Y)³` of a triple of K-flat objects of the homotopy category is the image of
the underlying triple of complexes. -/
def kFlatQTripleIso (M : (CochainComplex.KFlatBifunctor.kFlatObjects
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory ×
    (CochainComplex.KFlatBifunctor.kFlatObjects
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory ×
      (CochainComplex.KFlatBifunctor.kFlatObjects
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory) :
    (kFlatQTriple (Y := Y)).obj M ≅
      (DerivedCategory.Q.obj M.1.obj.as,
        DerivedCategory.Q.obj M.2.1.obj.as, DerivedCategory.Q.obj M.2.2.obj.as) :=
  ((DerivedCategory.quotientCompQhIso _).app M.1.obj.as).prod (kFlatQPairIso M.2)

attribute [local instance] kFlatQTriple_isLocalization

/-- Two natural transformations between functors on `D(O_Y) × D(O_Y) × D(O_Y)` are equal if they
agree at each triple of K-flat complexes. -/
theorem natTrans_ext_of_kFlat₃ {E : Type w} [Category.{v} E]
    {A B : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ×
        DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ×
        DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ⥤ E}
    (α β : A ⟶ B)
    (h : ∀ K L M : CochainComplex
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ,
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K →
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L →
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y M →
      α.app (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L, DerivedCategory.Q.obj M) =
        β.app (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L, DerivedCategory.Q.obj M)) :
    α = β :=
  Localization.natTrans_ext (kFlatQTriple (Y := Y)) (kFlatQuasiIsoTriple (Y := Y))
    (fun M ↦ CategoryTheory.NatTrans.app_eq_of_iso α β (kFlatQTripleIso Y M)
      (h M.1.obj.as M.2.1.obj.as M.2.2.obj.as M.1.property M.2.1.property M.2.2.property))

end DCAG.Cohomology.DerivedPullbackTensor

end
