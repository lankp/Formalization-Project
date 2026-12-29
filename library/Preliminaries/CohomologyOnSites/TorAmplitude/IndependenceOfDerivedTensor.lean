/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/IndependenceOfDerivedTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.TorAmplitude.LocallyFiniteTorDimension
public import Preliminaries.CohomologyOnSites.KFlat.Resolution

/-!
# Tor amplitude does not depend on the derived tensor product

Let `(C, O)` be a ringed site. Tor amplitude, finite Tor dimension and local finite Tor dimension
(Stacks 08FZ) are stated in this development against a datum
`DCAG.SheafOfModules.DerivedTensorProduct`, a derived tensor bifunctor on `D(O)` together with
its comparisons with the ordinary total tensor product on K-flat complexes. This file proves that
the three notions do not depend on that datum: any two derived tensor products give the same
answer. Together with the existence of a derived tensor product,
`DCAG.SheafOfModules.canonicalDerivedTensorProduct` (Stacks 06YU), this makes the three notions
intrinsic to `E`, as they are in the source, where `- ⊗^L_O -` is *the* derived tensor product.

The comparison is the one implicit in the source's definition of `⊗^L`. Represent `E` by a
K-flat complex `P` (Stacks 06YS); then each derived tensor product sends `(E, F[0])` to the total
tensor complex `Tot(P ⊗_O F)`, through its left K-flat comparison, so the two values are
isomorphic and so are their cohomology sheaves.

## Main results

* `DCAG.SheafOfModules.DerivedTensorProduct.nonempty_tensorSingleIso`: two derived tensor
  products agree, up to isomorphism, on `E ⊗^L F[0]`.
* `DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_congr`,
  `DCAG.SheafOfModules.DerivedTensorProduct.hasFiniteTorDimension_congr` and
  `DCAG.SheafOfModules.DerivedTensorProduct.locallyHasFiniteTorDimension_congr`: Tor amplitude
  in an interval, finite Tor dimension and local finite Tor dimension are the same for any two
  derived tensor products (on every slice, for the last).

## Implementation notes

The site is an `AlgebraicGeometry.RingedSite.{c, u, u}`: its objects live in an arbitrary universe
`c`, while its morphisms and the sections of its structure sheaf and of its modules live in `u`.
That is the generality in which K-flat resolutions,
`DCAG.SheafOfModules.exists_kFlat_quasiIso`, are available, and it covers the small étale site
of an algebraic space, an `AlgebraicGeometry.RingedSite.{u + 1, u, u}`, together with all of its
slices.

## References

* [Stacks Project, Tag 08FZ](https://stacks.math.columbia.edu/tag/08FZ)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe c u d

namespace DCAG.SheafOfModules.DerivedTensorProduct

section Global

variable {X : RingedSite.{c, u, u}}
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{c, u, u} X)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{c, u, u, u, u} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{c, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{c, u, u} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

/-- **Two derived tensor products agree on `E ⊗^L F[0]`.** Representing `E` by a K-flat complex
`P`, Stacks 06YS, both send `(E, F[0])` to the total tensor complex `Tot(P ⊗_O F)` through their
left K-flat comparisons. -/
theorem nonempty_tensorSingleIso (T T' : DerivedTensorProduct.{c, u, u, d} X)
    (E : RingedSite.DerivedModules.{c, u, u, d} X) (F : RingedSite.Modules.{c, u, u} X) :
    Nonempty ((T.tensor.obj E).obj
        ((DerivedCategory.singleFunctor (RingedSite.Modules.{c, u, u} X) 0).obj F) ≅
      (T'.tensor.obj E).obj
        ((DerivedCategory.singleFunctor (RingedSite.Modules.{c, u, u} X) 0).obj F)) := by
  obtain ⟨P, p, hP, hp⟩ := exists_kFlat_quasiIso X (DerivedCategory.Q.objPreimage E)
  have : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := p)).2 hp
  let e : DerivedCategory.Q.obj P ≅ E :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso E
  let s := (DerivedCategory.singleFunctorIsoCompQ (RingedSite.Modules.{c, u, u} X) 0).app F
  exact ⟨(T.tensor.mapIso e.symm).app _ ≪≫ (T.tensor.obj _).mapIso s ≪≫
    T.comparisonLeft _ _ hP ≪≫ (T'.comparisonLeft _ _ hP).symm ≪≫
    (T'.tensor.obj _).mapIso s.symm ≪≫ (T'.tensor.mapIso e).app _⟩

/-- **Tor amplitude does not depend on the derived tensor product.** -/
theorem hasTorAmplitude_congr (T T' : DerivedTensorProduct.{c, u, u, d} X)
    (E : RingedSite.DerivedModules.{c, u, u, d} X) (a b : ℤ) :
    HasTorAmplitude T E a b ↔ HasTorAmplitude T' E a b := by
  suffices key : ∀ T T' : DerivedTensorProduct.{c, u, u, d} X,
      HasTorAmplitude T E a b → HasTorAmplitude T' E a b from ⟨key T T', key T' T⟩
  intro T T' h F i hi
  obtain ⟨e⟩ := nonempty_tensorSingleIso T T' E F
  exact (h F i hi).of_iso
    ((DerivedCategory.homologyFunctor (RingedSite.Modules.{c, u, u} X) i).mapIso e).symm

end Global

end DCAG.SheafOfModules.DerivedTensorProduct

end
