/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/HomComplexCohomologyModelIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.ExtAlgebraFromKInjective
public import Preliminaries.CohomologyOfSheaves.InternalHom.HomComplexCohomologyModelComparison
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian

/-!
# The algebras of a strictly perfect and of a K-injective representative

Let `κ : K ⟶ I` be a quasi-isomorphism of complexes of modules on a ringed space, with `K` strictly
perfect and `I` K-injective. The sheaves of graded algebras of the cohomology of `SheafHom^•(I, I)`
and of `SheafHom^•(K, K)` are isomorphic by composition with `κ` on both sides.

## Main definitions

* `DCAG.SheafOfModules.modelComparison`: the homomorphism of graded algebras.

## Main results

* `DCAG.SheafOfModules.isIso_modelComparison_app`: it is an isomorphism in every degree.

## References

* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 0A95](https://stacks.math.columbia.edu/tag/0A95)
* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Category Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

attribute [local implicit_reducible] CategoryTheory.sheafCompose
  DCAG.SheafOfModules.Tensor.ringSheaf

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive monoidalSpace' symmetricSpace'
  monoidalPreadditiveSpace' monoidalClosedSpace' preservesColimitTensorRightSpace'
  preservesFiniteColimitsTensorRight' preservesFiniteColimitsTensorLeft'

attribute [local instance] RingedSite.ringSheafSectionsCommRing
  RingedSite.presheafOfModulesMonoidalCategory
  RingedSite.curriedTensorPreservesZeroMorphisms
  RingedSite.curriedTensorObjPreservesZeroMorphisms

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-! ### Moving a degree transport out of the composition pairing -/

section Transport

variable (E F G : CochainComplex (StructureSheafModules Rc) ℤ)

/-- Transporting the first argument of the composition pairing along an equality of degrees is
transporting the product. -/
theorem homologyMul_castHom_left {i i' : ℤ} (h : i = i') (j : ℤ) (V : (Opens ↥X)ᵒᵖ)
    (x : ((homComplex Rc F G).homology i).val.obj V)
    (y : ((homComplex Rc E F).homology j).val.obj V) :
    (homologyMul Rc E F G i' j).app V
        (_root_.SheafOfModules.castHom (fun d ↦ (homComplex Rc F G).homology d) h V x) y =
      _root_.SheafOfModules.castHom (fun d ↦ (homComplex Rc E G).homology d)
        (by rw [h] : i + j = i' + j) V ((homologyMul Rc E F G i j).app V x y) := by
  subst h
  rfl

/-- Transporting the second argument of the composition pairing along an equality of degrees is
transporting the product. -/
theorem homologyMul_castHom_right (i : ℤ) {j j' : ℤ} (h : j = j') (V : (Opens ↥X)ᵒᵖ)
    (x : ((homComplex Rc F G).homology i).val.obj V)
    (y : ((homComplex Rc E F).homology j).val.obj V) :
    (homologyMul Rc E F G i j').app V x
        (_root_.SheafOfModules.castHom (fun d ↦ (homComplex Rc E F).homology d) h V y) =
      _root_.SheafOfModules.castHom (fun d ↦ (homComplex Rc E G).homology d)
        (by rw [h] : i + j = i + j') V ((homologyMul Rc E F G i j).app V x y) := by
  subst h
  rfl

end Transport

section Comparison

variable (K I : CochainComplex (StructureSheafModules Rc) ℤ) (κ : K ⟶ I)

/-! ### The two actions on `H^*(SheafHom^•(K, I))` agree through the comparison maps -/

/-- Let `s` and `t` be the morphisms on cohomology of composition with `κ` on the source and on the
target. Then `s(a) · c = a · t(c)` for a class `a` of `SheafHom^•(I, I)` and a class `c` of
`SheafHom^•(K, K)`. -/
theorem homologyMul_homologyMap_targetComparison (i j : ℤ) (V : (Opens ↥X)ᵒᵖ)
    (x : ((homComplex Rc I I).homology i).val.obj V)
    (z : ((homComplex Rc K K).homology j).val.obj V) :
    (homologyMul Rc K K I i j).app V
        ((HomologicalComplex.homologyMap (sourceComparison Rc K I κ) i).val.app V x) z =
      (homologyMul Rc K I I i j).app V x
        ((HomologicalComplex.homologyMap (targetComparison Rc K I κ) j).val.app V z) := by
  rw [← homologyMul_homologyClassOfHom Rc K I κ i V x,
    ← homologyClassOfHom_homologyMul Rc K I κ j V z,
    homologyMul_castHom_left Rc K K I (add_zero i) j V,
    homologyMul_castHom_right Rc K I I i (zero_add j) V]
  refine eq_of_heq ((_root_.SheafOfModules.heq_castHom
      (fun d ↦ (homComplex Rc K I).homology d) _ V _).trans (HEq.trans ?_
    (_root_.SheafOfModules.heq_castHom (fun d ↦ (homComplex Rc K I).homology d) _ V _).symm))
  exact (_root_.SheafOfModules.heq_castHom (fun d ↦ (homComplex Rc K I).homology d)
      (add_assoc i 0 j) V _).symm.trans
    (heq_of_eq (homologyMul_assoc Rc K K I I i 0 j V x
      ((homologyClassOfHom Rc K I κ).val V) z))

/-! ### The comparison of the two models -/

section Model

variable [hT : ∀ n, IsIso (HomologicalComplex.homologyMap (targetComparison Rc K I κ) n)]

/-- The component of degree `n` of the comparison: composition with `κ` on the source, followed by
the inverse of composition with `κ` on the target. -/
def modelComparisonApp (n : ℤ) : (endComplex Rc I).homology n ⟶ (endComplex Rc K).homology n :=
  HomologicalComplex.homologyMap (sourceComparison Rc K I κ) n ≫
    inv (HomologicalComplex.homologyMap (targetComparison Rc K I κ) n)

/-- The comparison on a local section: precomposition with `κ`, then the inverse of
postcomposition with `κ`. -/
theorem modelComparisonApp_val_app (n : ℤ) (U : (Opens ↥X)ᵒᵖ)
    (w : ((endComplex Rc I).homology n).val.obj U) :
    (modelComparisonApp Rc K I κ n).val.app U w =
      (inv (HomologicalComplex.homologyMap (targetComparison Rc K I κ) n)).val.app U
        ((HomologicalComplex.homologyMap (sourceComparison Rc K I κ) n).val.app U w) :=
  rfl

/-- The comparison sends `x` to `w` as soon as postcomposition sends `w` to the image of `x` under
precomposition. -/
private theorem modelComparisonApp_eq_of_targetComparison_eq (n : ℤ) (U : (Opens ↥X)ᵒᵖ)
    (x : ((endComplex Rc I).homology n).val.obj U) (w : ((endComplex Rc K).homology n).val.obj U)
    (h : (HomologicalComplex.homologyMap (targetComparison Rc K I κ) n).val.app U w =
      (HomologicalComplex.homologyMap (sourceComparison Rc K I κ) n).val.app U x) :
    (modelComparisonApp Rc K I κ n).val.app U x = w := by
  rw [modelComparisonApp_val_app, ← h]
  exact _root_.SheafOfModules.inv_val_app_val_app _ U _

/-- The comparison of the cohomology of `SheafHom^•(I, I)` and of `SheafHom^•(K, K)` is
multiplicative. -/
theorem modelComparisonApp_homologyMul (i j : ℤ) (U : (Opens ↥X)ᵒᵖ)
    (x : ((homComplex Rc I I).homology i).val.obj U)
    (y : ((homComplex Rc I I).homology j).val.obj U) :
    (modelComparisonApp Rc K I κ (i + j)).val.app U ((homologyMul Rc I I I i j).app U x y) =
      (homologyMul Rc K K K i j).app U ((modelComparisonApp Rc K I κ i).val.app U x)
        ((modelComparisonApp Rc K I κ j).val.app U y) := by
  refine modelComparisonApp_eq_of_targetComparison_eq Rc K I κ _ U _ _ ?_
  rw [modelComparisonApp_val_app, modelComparisonApp_val_app,
    homologyMap_targetComparison_homologyMul, _root_.SheafOfModules.val_app_inv_val_app,
    homologyMul_homologyMap_targetComparison, _root_.SheafOfModules.val_app_inv_val_app,
    homologyMap_sourceComparison_homologyMul]

/-- The comparison of the cohomology of `SheafHom^•(I, I)` and of `SheafHom^•(K, K)` sends the unit
to the unit. -/
theorem modelComparisonApp_homologyOne (U : (Opens ↥X)ᵒᵖ) :
    (modelComparisonApp Rc K I κ 0).val.app U ((homologyOne Rc I).val U) =
      (homologyOne Rc K).val U :=
  modelComparisonApp_eq_of_targetComparison_eq Rc K I κ 0 U _ _
    ((homologyMap_targetComparison_homologyOne Rc K I κ U).trans
      (homologyMap_sourceComparison_homologyOne Rc K I κ U).symm)

/-- The homomorphism from the graded algebra of the cohomology of `SheafHom^•(I, I)` to that of
`SheafHom^•(K, K)`. -/
def modelComparison :
    _root_.SheafOfModules.GradedAlgebra.UnitalHom
      (homologyGradedAlgebra Rc I) (homologyGradedAlgebra Rc K) where
  app n := modelComparisonApp Rc K I κ n
  map_mul i j U x y := modelComparisonApp_homologyMul Rc K I κ i j U x y
  map_one U := modelComparisonApp_homologyOne Rc K I κ U

/-- The components of the comparison. -/
@[simp] theorem modelComparison_app (n : ℤ) :
    (modelComparison Rc K I κ).app n = modelComparisonApp Rc K I κ n :=
  rfl

/-- If `κ` is a quasi-isomorphism from a strictly perfect to a K-injective complex, then the
comparison is an isomorphism in every degree. -/
instance isIso_modelComparison_app [QuasiIso κ] [I.IsKInjective] (n : ℤ) :
    IsIso ((modelComparison Rc K I κ).app n) := by
  have := quasiIso_sourceComparison Rc K I κ
  have h : IsIso (HomologicalComplex.homologyMap (sourceComparison Rc K I κ) n ≫
      inv (HomologicalComplex.homologyMap (targetComparison Rc K I κ) n)) := inferInstance
  exact h

end Model

/-! ### Postcomposition with `κ` is invertible on cohomology sheaves -/

/-- Postcomposition with a quasi-isomorphism out of a strictly perfect complex is an isomorphism
on cohomology sheaves in every degree. This is the hypothesis the comparison of the two models
runs on, and it is Stacks 08JH read at `E = K`. -/
theorem isIso_homologyMap_targetComparison [QuasiIso κ]
    (hbdd : {i : ℤ | ¬ IsZero (K.X i)}.Finite)
    (hterm : ∀ i, RingedSite.IsFiniteFreeSummand (ringedSite Rc) (K.X i)) (n : ℤ) :
    IsIso (HomologicalComplex.homologyMap (targetComparison Rc K I κ) n) :=
  haveI := quasiIso_targetComparison Rc K I κ hbdd hterm
  inferInstance

end Comparison

end DCAG.SheafOfModules

end
