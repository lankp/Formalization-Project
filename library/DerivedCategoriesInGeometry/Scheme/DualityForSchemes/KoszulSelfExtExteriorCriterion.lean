/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulSelfExtExteriorCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulSelfExtAlgebraDescent
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerProdSheaf
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraUniversalTransport

/-!
# The comparison map from the exterior algebra to the self-Ext algebra

Let `K` be a Koszul complex that resolves the quotient `O_X` of a sheaf of commutative rings `O♯`.
The comparison map `⋀ⁱ_{O_X}(Ext^1_{O♯}(O_X, O_X)) ⟶ Ext^i_{O♯}(O_X, O_X)` takes a wedge of
degree-one sections to their composition product. If it is an isomorphism in every degree, the
self-Ext algebra is an exterior algebra on its degree-one piece.

## Main results

* `DCAG.RegularSequence.KoszulChainData.extComparison_app_homogeneousProd`: the comparison map on
  wedges.
* `DCAG.RegularSequence.KoszulChainData.stalkMap_extComparison_germ_homogeneousProd`: the same on
  germs.
* `DCAG.RegularSequence.KoszulChainData.isExteriorAlgebra_extSelfAlgebra_of_isIso`: the criterion.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry HomologicalComplex DCAG.ChainComplex

universe u

namespace DCAG.RegularSequence.KoszulChainData

open DCAG.Sites DCAG.SheafOfModules DCAG.RegularSequence

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (Opens.grothendieckTopology ↥X) CommRingCat.{u}]
  {r : ℕ}
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (koszulFreeSheaf Rc r)}
  {φ : koszulFreeSheaf Rc r ⟶
    SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Rc)}
  (K : KoszulChainData.{u, u, u} A φ) [QuasiIso K.augmentation]

/-- The comparison map takes the wedge of degree-one local sections to their composition product. -/
theorem extComparison_app_homogeneousProd (i : ℕ) (U : (Opens ↥X)ᵒᵖ)
    (s : Fin i → ((extSelfAlgebra Rc K).piece 1).val.obj U) :
    (extComparison Rc K (i : ℤ)).val.app U
        ((extSelfExteriorAlgebra Rc K).exterior.toPresheafGradedAlgebra.homogeneousProd U i
          fun j ↦ (extSelfExteriorAlgebra Rc K).exteriorGenerator.val.app U (s j)) =
      (extSelfAlgebra Rc K).toPresheafGradedAlgebra.homogeneousProd U i s :=
  SheafOfModules.GradedAlgebra.UnitalHom.app_homogeneousProd_comp
    ((extSelfExteriorAlgebra Rc K).exterior_isExteriorAlgebra.desc (extSelfAlgebra Rc K)
      (𝟙 ((extSelfAlgebra Rc K).piece 1)) (squareZero_extSelfAlgebra Rc K))
    (𝟙 ((extSelfAlgebra Rc K).piece 1))
    (((extSelfExteriorAlgebra Rc K).exterior_isExteriorAlgebra.desc_extends
      (extSelfAlgebra Rc K) (𝟙 ((extSelfAlgebra Rc K).piece 1))
      (squareZero_extSelfAlgebra Rc K)).trans (Category.id_comp _).symm) U i s

/-- The stalk of the comparison map takes the germ of the wedge of degree-one local sections to the
germ of their composition product. -/
theorem stalkMap_extComparison_germ_homogeneousProd (i : ℕ) (x : ↥X) (U : Opens ↥X)
    (hx : x ∈ U) (s : Fin i → ((extSelfAlgebra Rc K).piece 1).val.obj (op U)) :
    (AlgebraicGeometry.SheafOfModules.stalkMap _ x (extComparison Rc K (i : ℤ))).hom
        ((TopCat.Presheaf.germ
            ((extSelfExteriorAlgebra Rc K).exterior.piece (i : ℤ)).val.presheaf U x hx).hom
          ((extSelfExteriorAlgebra Rc K).exterior.toPresheafGradedAlgebra.homogeneousProd
            (op U) i fun j ↦
              (extSelfExteriorAlgebra Rc K).exteriorGenerator.val.app (op U) (s j))) =
      (TopCat.Presheaf.germ ((extSelfAlgebra Rc K).piece (i : ℤ)).val.presheaf U x hx).hom
        ((extSelfAlgebra Rc K).toPresheafGradedAlgebra.homogeneousProd (op U) i s) :=
  (AlgebraicGeometry.SheafOfModules.stalkMap_germ _ x (extComparison Rc K (i : ℤ)) U hx _).trans
    (congrArg
      (fun z ↦ (TopCat.Presheaf.germ ((extSelfAlgebra Rc K).piece (i : ℤ)).val.presheaf U x
        hx).hom z) (extComparison_app_homogeneousProd Rc K i (op U) s))

/-- If the comparison map is an isomorphism in every degree, the self-Ext algebra is an exterior
algebra on its degree-one piece. -/
theorem isExteriorAlgebra_extSelfAlgebra_of_isIso
    (h : ∀ i : ℤ, IsIso (extComparison Rc K i)) :
    SheafOfModules.GradedAlgebra.IsExteriorAlgebra (extSelfAlgebra Rc K)
      (𝟙 ((extSelfAlgebra Rc K).piece 1)) :=
  (extSelfExteriorAlgebra Rc K).exterior_isExteriorAlgebra.of_desc_isIso
    (𝟙 ((extSelfAlgebra Rc K).piece 1)) (squareZero_extSelfAlgebra Rc K) h

end DCAG.RegularSequence.KoszulChainData
