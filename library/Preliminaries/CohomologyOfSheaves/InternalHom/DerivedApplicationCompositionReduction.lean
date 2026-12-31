/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedApplicationCompositionReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InvertibleObjectDual
public import Preliminaries.Categories.Monoidal.Rigid
public import Preliminaries.Categories.Monoidal.RigidJointlyFaithful
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationCompositionLaw
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationUnitLaw
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCurryingOnARingedSpace
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorInternalHom
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectCoevaluation
public import Preliminaries.CohomologyOfSheaves.InternalHom.StrictlyPerfectHomRepresentation
public import Preliminaries.CohomologyOnSites.DerivedTensor.TotalComplexNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationPerfect
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorComparison
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex

/-!
# The evaluation morphism after a morphism of the source

Let `(X, O_X)` be a ringed space. For `v : B' ⟶ B` in `D(O_X)`, the composite of `1 ⊗ v` with the
evaluation `RSheafHom(B, M) ⊗^L B ⟶ M` corresponds to the morphism
`RSheafHom(B, M) ⟶ RSheafHom(B', M)` induced by `v`.

## Main results

* `DCAG.SheafOfModules.derivedSheafHomTensorEquiv_dinaturality`: the bijection between morphisms
  `A ⟶ RSheafHom(B, M)` and `A ⊗^L B ⟶ M` is natural in `B`.
* `DCAG.SheafOfModules.derivedSheafHomCounit_whiskerLeft_eq`: the statement above.

## References

* [Stacks Project, Tag 0A8V](https://stacks.math.columbia.edu/tag/0A8V)
* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 0GM7](https://stacks.math.columbia.edu/tag/0GM7)
* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local implicit_reducible] CategoryTheory.sheafCompose
  DCAG.SheafOfModules.Tensor.ringSheaf

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

variable [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ A, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

/-- The bijection between morphisms `A ⟶ RSheafHom(B, M)` and `A ⊗^L B ⟶ M` is natural in `B`. The
composite of `y` with the morphism induced by `v : B' ⟶ B` corresponds to the composite of `1 ⊗ v`
with the morphism of `y`. -/
theorem derivedSheafHomTensorEquiv_dinaturality
    {B B' : DerivedCategory (StructureSheafModules Rc)}
    (A M : DerivedCategory (StructureSheafModules Rc)) (v : B' ⟶ B)
    (y : A ⟶ ((derivedSheafHom Rc).obj (op B)).obj M) :
    ((derivedTensor Rc).obj A).map v ≫ derivedSheafHomTensorEquiv Rc A B M y =
      derivedSheafHomTensorEquiv Rc A B' M (y ≫ ((derivedSheafHom Rc).map v.op).app M) := by
  rw [derivedSheafHomTensorEquiv_eq Rc A B M, derivedSheafHomTensorEquiv_eq Rc A B' M,
    RingedSite.derivedCurryHomEquiv_dinaturality (ringedSite Rc) A M v y]

/-- For `v : B' ⟶ B`, the composite of `1 ⊗ v` with the evaluation `RSheafHom(B, M) ⊗^L B ⟶ M`
corresponds to the morphism `RSheafHom(B, M) ⟶ RSheafHom(B', M)` induced by `v`. -/
theorem derivedSheafHomCounit_whiskerLeft_eq
    {B B' : DerivedCategory (StructureSheafModules Rc)}
    (M : DerivedCategory (StructureSheafModules Rc)) (v : B' ⟶ B) :
    ((derivedTensor Rc).obj (((derivedSheafHom Rc).obj (op B)).obj M)).map v ≫
        derivedSheafHomCounit Rc B M =
      derivedSheafHomTensorEquiv Rc (((derivedSheafHom Rc).obj (op B)).obj M) B' M
        (((derivedSheafHom Rc).map v.op).app M) :=
  (derivedSheafHomTensorEquiv_dinaturality Rc (((derivedSheafHom Rc).obj (op B)).obj M) M v
      (𝟙 (((derivedSheafHom Rc).obj (op B)).obj M))).trans
    (congrArg
      (fun t ↦ derivedSheafHomTensorEquiv Rc (((derivedSheafHom Rc).obj (op B)).obj M) B' M t)
      (Category.id_comp (((derivedSheafHom Rc).map v.op).app M)))

end DCAG.SheafOfModules

end
