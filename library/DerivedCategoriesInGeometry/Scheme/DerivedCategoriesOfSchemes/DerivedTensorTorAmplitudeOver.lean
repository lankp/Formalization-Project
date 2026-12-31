/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedTensorTorAmplitudeOver.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentFrom.AffineAvatar
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeOverSheaf
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkCompact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectJacobsonAffineStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorAmplitudeOnOpens
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedTensorStalk
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.SheavesOfModules.StalkRestrictScalarsDerived

/-!
# The stalks of a derived tensor product

Let `R` be a sheaf of commutative rings on a space `X` and `x ∈ X`.  For every derived tensor
product on `D(R)`, a bifunctor given on K-flat complexes by the total tensor product
(`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct`, [Stacks, Tag 06YU]), the stalk of `E ⊗ᴸ F` at
`x` is the derived tensor product of the stalks of `E` and `F`.

## Main definitions

* `DCAG.SheafOfModules.DerivedTensorStalk.derivedTensorStalkIsoOfDerivedTensorProduct`: the
  isomorphism `(E ⊗ᴸ F)_x ≅ E_x ⊗ᴸ F_x`.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.SheafOfModules.DerivedTensorStalk

variable {X : TopCat.{u}}
  (R : CategoryTheory.Sheaf.{u, u, u, u + 1} (Opens.grothendieckTopology X) CommRingCat.{u})
  (x : X)
  [(DCAG.SheafOfModules.Tensor.sheafTensor R).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor R).obj M).Additive]
  [∀ K L : CochainComplex (DCAG.DerivedTensor.RingedSite.Modules R) ℤ,
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor R) (ComplexShape.up ℤ)]

/-- **The stalk of a derived tensor product is the derived tensor product of the stalks**, for every
derived tensor product `T`. -/
def derivedTensorStalkIsoOfDerivedTensorProduct
    (T : DCAG.DerivedTensor.RingedSite.DerivedTensorProduct R)
    (E F : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R)) :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj
        ((T.tensor.obj E).obj F) ≅
      ((stalkDerivedTensor R x).obj
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj E)).obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj F) :=
  (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.mapIso
      (((T.tensor.obj _).mapIso (kFlatModelIso R F) ≪≫
          (T.tensor.mapIso (kFlatModelIso R E)).app F).symm ≪≫
        T.comparison _ _ (DCAG.SheafOfModules.kFlat_kFlatModel R E)
          (DCAG.SheafOfModules.kFlat_kFlatModel R F) ≪≫
        ((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).comparison _ _
          (DCAG.SheafOfModules.kFlat_kFlatModel R E)
            (DCAG.SheafOfModules.kFlat_kFlatModel R F)).symm) ≪≫
    (derivedTensorStalkIsoOfKFlat R x _ _ (DCAG.SheafOfModules.kFlat_kFlatModel R E)
      (DCAG.SheafOfModules.kFlat_kFlatModel R F)).symm ≪≫
    ((stalkDerivedTensor R x).mapIso
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.mapIso
            (kFlatModelIso R E))).app _ ≪≫
    ((stalkDerivedTensor R x).obj _).mapIso
      ((AlgebraicGeometry.SheafOfModules.stalkFunctor
        (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.mapIso
          (kFlatModelIso R F))

end DCAG.SheafOfModules.DerivedTensorStalk

end
