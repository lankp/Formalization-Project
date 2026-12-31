/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorTotalUnitRightFactor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorOfStrictlyPerfectComplexes
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorUnitFactor
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparisonSections
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
import Preliminaries.ModulesOnSites.Sheaf.TensorUnitSections

/-!
# The tensor product with a shift of the structure sheaf

Let `(C, O)` be a ringed site, `Y` a complex of `O`-modules, and `Z` one with `Z^k ≅ O` and
`Z^q = 0` for `q ≠ k`. Then `Tot(Y ⊗ Z)^(m + k) ≅ Y^m`, and a section `y` of `Y^m` corresponds to
`y ⊗ 1`.

## Main definitions

* `AlgebraicGeometry.RingedSite.unitRightFactorIsoAt`: this isomorphism.

## Main results

* `AlgebraicGeometry.RingedSite.unitRightFactorIsoAt_hom_apply`: its value on sections.

## References

* [Stacks Project, Tag 0A92](https://stacks.math.columbia.edu/tag/0A92)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.SheafOfModules.Tensor

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms
  DCAG.hasSheafCompose_forget₂_commRingCat

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The morphism from a presheaf of modules to its sheafification. -/
private abbrev sheafifyUnitApp (P : PresheafOfModules.{u} (ringSheaf X.O).obj) :
    P ⟶ ((sheafification X.O).obj P).val :=
  (sheafificationForgetAdjunction X.O).unit.app P

/-- The inverse of `M ⊗ O ≅ M` sends `t` to `t ⊗ 1`. -/
private lemma sheafTensorUnitIsoRight_inv_apply
    (M : SheafOfModules.{u} (ringSheaf X.O)) (U : X.Cᵒᵖ) (t : M.val.obj U) :
    (sheafTensorUnitIsoRight.{u, u, u} X.O M).inv.val.app U t =
      (sheafifyUnitApp X (M.val ⊗ (SheafOfModules.unit (ringSheaf X.O)).val)).app U
        (t ⊗ₜ[(ringSheaf X.O).obj.obj U] (1 : (ringSheaf X.O).obj.obj U)) := by
  have h : sheafTensorUnitIsoRight.{u, u, u} X.O M =
      DCAG.SheafOfModules.tensorSheafUnitRightIso X.O.obj (ringSheaf X.O).property M :=
    Iso.ext rfl
  rw [h]
  exact DCAG.SheafOfModules.tensorSheafUnitRightIso_inv_app X.O.obj (ringSheaf X.O).property M U t

/-- The map `M ⊗ ψ` takes `y ⊗ x` to `y ⊗ ψ(x)`. -/
private theorem sheafTensor_obj_map_app_sheafifyUnit_tmul
    (M : SheafOfModules.{u} (ringSheaf X.O))
    {G G' : SheafOfModules.{u} (ringSheaf X.O)} (ψ : G ⟶ G')
    (U : X.Cᵒᵖ) (y : M.val.obj U) (x : G.val.obj U) :
    (((sheafTensor.{u, u, u, u, u} X.O).obj M).map ψ).val.app U
        ((sheafifyUnitApp X (M.val ⊗ G.val)).app U
          (y ⊗ₜ[(ringSheaf X.O).obj.obj U] x)) =
      (sheafifyUnitApp X (M.val ⊗ G'.val)).app U
        (y ⊗ₜ[(ringSheaf X.O).obj.obj U] ψ.val.app U x) :=
  PresheafOfModules.hom_congr_apply ((sheafificationForgetAdjunction X.O).unit.naturality
    (PresheafOfModules.tensorHom (O := X.O.obj) (𝟙 M.val) ψ.val)).symm U _

variable {Y Z : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
  (k : ℤ) (e : Z.X k ≅ SheafOfModules.unit (ringSheaf X.O))
  (hZ : ∀ q, q ≠ k → IsZero (Z.X q))

/-- The isomorphism `Y^(-k + n) ≅ Tot(Y ⊗ Z)^n` for `Z^k ≅ O` and `Z^q = 0` for `q ≠ k`. -/
def unitRightFactorIso (n : ℤ) : Y.X (-k + n) ≅ (tensorTotal X Y Z).X n :=
  unitFactorRightIso X k e n ≪≫
    (have := isIso_ιTotal_of_unitFactorRight (Y := Y) X k n hZ;
      (asIso ((DCAG.SheafOfModules.Tensor.tensorBicomplex X.O Y Z).ιTotal (ComplexShape.up ℤ)
        (-k + n) k n (neg_add_cancel_comm k n)) :)) ≪≫
      (HomologicalComplex.eval (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ) n).mapIso
        (tensorTotalIsoTensorComplex X Y Z).symm

/-- The isomorphism `Y^(-k + n) ≅ Tot(Y ⊗ Z)^n` takes `y` to `y ⊗ 1`. -/
lemma unitRightFactorIso_hom_apply (n : ℤ) (W : X.C) (y : (Y.X (-k + n)).val.obj (op W)) :
    (unitRightFactorIso X k e hZ n).hom.val.app (op W) y =
      tensorTotalSectionAt X Y Z W (-k + n) k n (by lia) y
        (e.inv.val.app (op W)
          (1 : (ringSheaf X.O).obj.obj (op W))) := by
  have h0 : (unitRightFactorIso X k e hZ n).hom.val.app (op W) y =
      ((tensorTotalIsoTensorComplex X Y Z).inv.f n).val.app (op W)
        ((HomologicalComplex.ιMapBifunctor Y Z (sheafTensor.{u, u, u, u, u} X.O)
            (ComplexShape.up ℤ) (-k + n) k n (by simp)).val.app (op W)
          ((((sheafTensor.{u, u, u, u, u} X.O).obj (Y.X (-k + n))).map e.inv).val.app (op W)
            ((sheafTensorUnitIsoRight.{u, u, u} X.O (Y.X (-k + n))).inv.val.app (op W) y))) :=
    rfl
  rw [h0, sheafTensorUnitIsoRight_inv_apply,
    sheafTensor_obj_map_app_sheafifyUnit_tmul X (Y.X (-k + n)) e.inv (op W) y
      (1 : (ringSheaf X.O).obj.obj (op W))]
  exact tensorTotalIsoTensorComplex_inv_tensorComplexSection X Y Z W (-k + n) k n (by lia) y
    (e.inv.val.app (op W) (1 : (ringSheaf X.O).obj.obj (op W)))

/-- The isomorphism `Y^m ≅ Tot(Y ⊗ Z)^c` for `m + k = c`. -/
def unitRightFactorIsoAt (m c : ℤ) (h : m + k = c) : Y.X m ≅ (tensorTotal X Y Z).X c :=
  (Y.XIsoOfEq (by lia : m = -k + c)) ≪≫ unitRightFactorIso X k e hZ c

/-- The isomorphism `Y^m ≅ Tot(Y ⊗ Z)^c` takes `y` to `y ⊗ 1`. -/
lemma unitRightFactorIsoAt_hom_apply (m c : ℤ) (h : m + k = c) (W : X.C)
    (y : (Y.X m).val.obj (op W)) :
    (unitRightFactorIsoAt X k e hZ m c h).hom.val.app (op W) y =
      tensorTotalSectionAt X Y Z W m k c h y
        (e.inv.val.app (op W)
          (1 : (ringSheaf X.O).obj.obj (op W))) := by
  obtain rfl : m = -k + c := by lia
  exact unitRightFactorIso_hom_apply X k e hZ c W y

end AlgebraicGeometry.RingedSite

end
