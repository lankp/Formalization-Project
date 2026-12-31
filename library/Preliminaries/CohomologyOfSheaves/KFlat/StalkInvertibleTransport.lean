/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/StalkInvertibleTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.Categories.Monoidal.InvertibleObject
public import Preliminaries.CohomologyOfSheaves.KFlat.StalkDerivedTensorTransport
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
import Preliminaries.Categories.Monoidal.InvertibleTransport

/-!
# The derived stalk of an invertible object of `D(𝒪)` is invertible

Let `(X, 𝒪)` be a ringed space and `x : X`. The derived stalk functor sends an invertible object of
`D(𝒪)` to an invertible object of `D(𝒪_x)`. An object `K` of a braided category is invertible as
soon as `K ⊗ K' ≅ 𝟙` for some `K'`, so it is enough to compare the tensor products of one pair of
objects, and the units.

## Main definitions

* `DCAG.SheafOfModules.DerivedTensorStalk.derivedStalkUnitIso`: the derived stalk of the structure
  sheaf in degree zero is the stalk ring in degree zero.

## Main results

* `DCAG.SheafOfModules.DerivedTensorStalk.isInvertible_derivedStalk_of_isInvertible`: the derived
  stalk functor preserves invertibility, for monoidal structures on `D(𝒪)` and `D(𝒪_x)` whose tensor
  product and unit are those of the derived tensor product.

## References

* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace MonoidalCategory
open AlgebraicGeometry.SheafOfModules

universe u

namespace DCAG.SheafOfModules.DerivedTensorStalk

variable {X : TopCat.{u}}
  (R : CategoryTheory.Sheaf.{u, u, u, u + 1} (Opens.grothendieckTopology X) CommRingCat.{u})
  (x : X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor R)
      (ComplexShape.up ℤ)]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R))]
  [HasDerivedCategory.{u + 1} (ModuleCat.{u} (stalkRing R x))]

attribute [local instance] DCAG.SheafOfModules.KFlatStalkCriterion.monoidalStalkModuleCat
  DCAG.SheafOfModules.KFlatStalkCriterion.monoidalPreadditiveStalkModuleCat
  stalkKFlatQ_isLocalization stalkKFlatQLeft_isLocalization

/-- The derived stalk functor `D(𝒪) ⥤ D(𝒪_x)`, induced by the exact stalk functor. -/
abbrev derivedStalk :
    DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) ⥤
      DerivedCategory (ModuleCat.{u} (stalkRing R x)) :=
  (stalkFunctor (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory

/-- The derived stalk of the structure sheaf in degree zero is the stalk ring in degree zero. -/
def derivedStalkUnitIso :
    (derivedStalk R x).obj
        ((DerivedCategory.singleFunctor
          (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) 0).obj
            (_root_.SheafOfModules.unit
              (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R))) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (stalkRing R x)) 0).obj
        (ModuleCat.of (stalkRing R x) (stalkRing R x)) :=
  letI := stalkFunctor_preservesFiniteColimits R x
  (((stalkFunctor (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)
      x).mapDerivedCategorySingleFunctor 0).app _) ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} (stalkRing R x)) 0).mapIso
      (AlgebraicGeometry.stalkUnitLinearEquiv
        (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).toModuleIso

/-- The derived stalk functor sends an invertible object of `D(𝒪)` to an invertible object of
`D(𝒪_x)`. The two monoidal structures are arguments: `cmpX` and `cmpx` identify their tensor
products with the derived tensor product, and `unitX` and `unitx` their units with the structure
sheaf and the stalk ring in degree zero. -/
theorem isInvertible_derivedStalk_of_isInvertible
    (mX : MonoidalCategory (DerivedCategory
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R))))
    (mx : MonoidalCategory (DerivedCategory (ModuleCat.{u} (stalkRing R x))))
    (bx : letI := mx; BraidedCategory (DerivedCategory (ModuleCat.{u} (stalkRing R x))))
    (cmpX : letI := mX; ∀ A B : DerivedCategory
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)),
      A ⊗ B ≅ ((CochainComplex.KFlatBifunctor.derivedBifunctor
        (DCAG.SheafOfModules.Tensor.sheafTensor R)).obj A).obj B)
    (unitX : letI := mX; 𝟙_ (DerivedCategory
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R))) ≅
      (DerivedCategory.singleFunctor
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) 0).obj
          (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)))
    (cmpx : letI := mx; ∀ A B : DerivedCategory (ModuleCat.{u} (stalkRing R x)),
      A ⊗ B ≅ ((CochainComplex.KFlatBifunctor.derivedBifunctor
        (curriedTensor (ModuleCat.{u} (stalkRing R x)))).obj A).obj B)
    (unitx : letI := mx; 𝟙_ (DerivedCategory (ModuleCat.{u} (stalkRing R x))) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (stalkRing R x)) 0).obj
        (ModuleCat.of (stalkRing R x) (stalkRing R x)))
    (K : DerivedCategory
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)))
    (hK : letI := mX; CategoryTheory.MonoidalCategory.IsInvertible K) :
    letI := mx
    CategoryTheory.MonoidalCategory.IsInvertible ((derivedStalk R x).obj K) :=
  let := mX
  let := mx
  let := bx
  CategoryTheory.MonoidalCategory.isInvertible_of_tensorComparison_of_braided
    (derivedStalk R x)
    (fun A B ↦ (derivedStalk R x).mapIso (cmpX A B) ≪≫
      derivedTensorStalkObjIso R x A B ≪≫ (cmpx _ _).symm)
    ((derivedStalk R x).mapIso unitX ≪≫ derivedStalkUnitIso R x ≪≫ unitx.symm) hK

end DCAG.SheafOfModules.DerivedTensorStalk

end
