/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ModelComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.Existence
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactness
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorComparison
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorModelComparison

/-!
# The derived tensor product of a ringed site at the standard and the locally small model

The derived tensor product of a ringed site,
`DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor`, is a functor on `D(Mod(O))` at
whatever model of that derived category is in force. There are the standard model and one with small
morphism sets, `DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian`, which exists for
Grothendieck abelian categories. The two functors agree up to the comparison equivalence
`DCAG.Injectives.grothendieckModelEquiv`, applied to both arguments and to the output.

## Main definitions

* `DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctorModelIso` — the comparison
  `T_ls(G K, G L) ≅ G(T_std(K, L))`, natural in `K` and `L`, for `G` the comparison equivalence.
* `DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctorIsoSheafOfModules` — the two
  canonical derived tensor products of a ringed site, that of
  `DCAG.DerivedTensor.RingedSite` and that of `DCAG.SheafOfModules`, agree at every model.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.DerivedTensor.RingedSite

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor R).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor R).obj M).Additive]
  [∀ (K L : CochainComplex (Modules R) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor R)
      (ComplexShape.up ℤ)]
  [IsGrothendieckAbelian.{u} (Modules R)]

section

variable [h : HasDerivedCategory (Modules R)]

/-- The derived tensor product at a model of `D(Mod(O))` is the derived bifunctor of the total
tensor complex at that model. -/
def derivedTensorProductFunctorIsoDerivedBifunctor :
    derivedTensorProductFunctor R ≅
      CochainComplex.KFlatBifunctor.derivedBifunctor (DCAG.SheafOfModules.Tensor.sheafTensor R) :=
  eqToIso (congrArg DerivedTensorProduct.tensor (canonicalDerivedTensorProduct_eq R))

end

/-- **The derived tensor product at the two models.** For the comparison equivalence `G` between the
standard model of `D(Mod(O))` and the locally small one, `T_ls(G K, G L) ≅ G(T_std(K, L))` naturally
in `K` and `L`. -/
def derivedTensorProductFunctorModelIso :
    (DCAG.Injectives.grothendieckModelEquiv.{u} (Modules R)).functor ⋙
        @derivedTensorProductFunctor _ _ _ R _ _
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} (Modules R)) _ _ _ ⋙
        (Functor.whiskeringLeft _ _ _).obj
          (DCAG.Injectives.grothendieckModelEquiv.{u} (Modules R)).functor ≅
      @derivedTensorProductFunctor _ _ _ R _ _ (HasDerivedCategory.standard (Modules R)) _ _ _ ⋙
        (Functor.whiskeringRight _ _ _).obj
          (DCAG.Injectives.grothendieckModelEquiv.{u} (Modules R)).functor :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
      (derivedTensorProductFunctorIsoDerivedBifunctor R
      (h := DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} (Modules R))) _) ≪≫
    CochainComplex.KFlatBifunctor.derivedBifunctorModelIso
      (DCAG.SheafOfModules.Tensor.sheafTensor R)
      (HasDerivedCategory.standard _)
      (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} _)
      (HasDerivedCategory.standard _)
      (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} _)
      (HasDerivedCategory.standard _)
      (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} _)
      (exists_kFlatLeft_quasiIso R) (exists_kFlat_quasiIso R)
      _ _ _
      (DCAG.DerivedModel.shrinkComparisonQhIso (Modules R)).symm
      (DCAG.DerivedModel.shrinkComparisonQhIso (Modules R)).symm
      (DCAG.DerivedModel.shrinkComparisonQhIso (Modules R)).symm ≪≫
    Functor.isoWhiskerRight (derivedTensorProductFunctorIsoDerivedBifunctor R
      (h := HasDerivedCategory.standard _)).symm _

end DCAG.DerivedTensor.RingedSite

namespace DCAG.DerivedTensor.RingedSite

variable (X : AlgebraicGeometry.RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory (Modules X.O)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor X.O).obj M).Additive]
  [∀ (K L : CochainComplex (Modules X.O) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

/-- **The two canonical derived tensor products of a ringed site agree.** The derived tensor
product `DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor` of the structure sheaf and
`DCAG.SheafOfModules.derivedTensorProductFunctor` of the site are both descents of the total
tensor product of K-flat complexes
(`DCAG.SheafOfModules.DerivedMonoidal.derivedBifunctorTensorIso`). -/
def derivedTensorProductFunctorIsoSheafOfModules :
    derivedTensorProductFunctor X.O ≅ DCAG.SheafOfModules.derivedTensorProductFunctor X :=
  (DCAG.SheafOfModules.DerivedMonoidal.canonicalTensorIso X.O).symm ≪≫
    DCAG.SheafOfModules.DerivedMonoidal.derivedBifunctorTensorIso X.O
      (DCAG.SheafOfModules.DerivedTensorProduct.toRingedSiteDerivedTensorProduct
        (DCAG.SheafOfModules.canonicalDerivedTensorProduct X))

end DCAG.DerivedTensor.RingedSite

end
