/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorInternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules. It was changed by Pat Lank in 2026.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalMonoidalStructure

/-!
# The tensor product of derived internal Homs on a ringed space

Let `K`, `K'`, `M`, `M'` be objects of the derived category of a ringed space `(X, O_X)`. The tensor
product of morphisms gives a morphism `RSheafHom(K, K') ⊗^L RSheafHom(M, M') ⟶ RSheafHom(K ⊗^L M, K'
⊗^L M')`. It corresponds to the two evaluations after an interchange of the middle factors.

## Main definitions

* `DCAG.SheafOfModules.derivedMonoidalStructure`, `DCAG.SheafOfModules.derivedSymmetricStructure`:
  the symmetric monoidal structure on `D(O_X)`.
* `DCAG.SheafOfModules.derivedSheafHomCounit`: the evaluation `RSheafHom(L, M) ⊗^L L ⟶ M`.

## References

* [Stacks Project, Tag 0FXP](https://stacks.math.columbia.edu/tag/0FXP)
* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 0FNI](https://stacks.math.columbia.edu/tag/0FNI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

/-- The derived tensor product of a ringed space as a derived tensor product on its ringed site of
opens. -/
def derivedTensorAsSiteDatum : DCAG.DerivedTensor.RingedSite.DerivedTensorProduct Rc :=
  let T := canonicalDerivedTensorProduct (ringedSite Rc)
  { tensor := T.tensor
    comparison := T.comparison
    comparison_naturality := T.comparison_naturality
    comparisonRight := T.comparisonRight
    comparisonRight_naturality := T.comparisonRight_naturality
    comparisonRight_eq_comparison := T.comparisonRight_eq_comparison
    comparisonLeft := T.comparisonLeft
    comparisonLeft_naturality := T.comparisonLeft_naturality
    comparisonLeft_eq_comparison := T.comparisonLeft_eq_comparison
    toTensor := T.toTensor
    toTensor_naturality := T.toTensor_naturality
    toTensor_eq_comparisonRight := T.toTensor_eq_comparisonRight
    toTensor_eq_comparisonLeft := T.toTensor_eq_comparisonLeft
    commShift₂ := T.commShift₂
    exact_left := T.exact_left
    exact_right := T.exact_right
    toTensor_commShift₂ := T.toTensor_commShift₂ }

/-- The tensor product of the monoidal structure `DerivedMonoidal.derivedMonoidal` on `D(O_X)` is
the derived tensor product, as an isomorphism of bifunctors. -/
def derivedTensorMonoidalIso :
    @curriedTensor (DerivedCategory (StructureSheafModules Rc)) _
        (DerivedMonoidal.derivedMonoidal Rc) ≅
      derivedTensor Rc :=
  DerivedMonoidal.derivedTensorBifunctorIso Rc ≪≫
    DerivedMonoidal.derivedBifunctorTensorIso Rc (derivedTensorAsSiteDatum Rc)

/-- The monoidal structure on `D(O_X)` with the derived tensor product and the structure sheaf in
degree zero as unit. -/
@[instance_reducible]
def derivedMonoidalStructure : MonoidalCategory (DerivedCategory (StructureSheafModules Rc)) :=
  @reseat _ _ (DerivedMonoidal.derivedMonoidal Rc) _ _ (derivedTensorMonoidalIso Rc)
    (DerivedMonoidal.canonicalUnitIso Rc)

/-- The monoidal structure on `D(O_X)` is symmetric by the Koszul symmetry of complexes. -/
@[instance_reducible]
def derivedSymmetricStructure :
    @SymmetricCategory (DerivedCategory (StructureSheafModules Rc)) _
      (derivedMonoidalStructure Rc) :=
  @reseatSymmetric _ _ (DerivedMonoidal.derivedMonoidal Rc) _ _
    (DerivedMonoidal.derivedSymmetric Rc) (derivedTensorMonoidalIso Rc)
    (DerivedMonoidal.canonicalUnitIso Rc)

/-- The evaluation `RSheafHom(L, M) ⊗^L L ⟶ M`. It corresponds to the identity of
`RSheafHom(L, M)`. -/
def derivedSheafHomCounit (L M : DerivedCategory (StructureSheafModules Rc)) :
    ((derivedTensor Rc).obj (((derivedSheafHom Rc).obj (op L)).obj M)).obj L ⟶ M :=
  derivedSheafHomTensorEquiv Rc (((derivedSheafHom Rc).obj (op L)).obj M) L M
    (𝟙 (((derivedSheafHom Rc).obj (op L)).obj M))

end DCAG.SheafOfModules

end
