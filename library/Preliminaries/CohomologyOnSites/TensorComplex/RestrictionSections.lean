/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/RestrictionSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparisonSections
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexRestriction

/-!
# The restriction of a total tensor product on the sections `a ⊗ b`

Let `(C, O)` be a ringed site, `U` an object of `C`, and let `A`, `B` be complexes of `O`-modules.
The isomorphism `Tot(A ⊗_O B)|_U ≅ Tot(A|_U ⊗_{O|_U} B|_U)` sends the section `a ⊗ b` to the section
`a ⊗ b`.

## Main results

* `AlgebraicGeometry.RingedSite.ι_tensorComplexOverIso_inv`: the inverse of the isomorphism on
  `A^t|_U ⊗_{O|_U} B^r|_U`.
* `AlgebraicGeometry.RingedSite.tensorComplexOverIso_inv_tensorComplexSection`: the value of the
  inverse at `a ⊗ b`.
* `AlgebraicGeometry.RingedSite.tensorTotalOverIso_hom_tensorTotalSectionAt`,
  `AlgebraicGeometry.RingedSite.tensorTotalOverIso_inv_tensorTotalSectionAt`: the values at `a ⊗ b`
  for `AlgebraicGeometry.RingedSite.tensorTotal`.

## References

* [Stacks Project, Tag 04IX](https://stacks.math.columbia.edu/tag/04IX)
* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.SheafOfModules DCAG.SheafOfModules.Tensor DCAG.SheafOfModules.UliftTensor

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  ringSheafOverSectionsCommRing

/-- The section `k ⊗ l` in terms of the unit of
`DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction`. -/
private lemma tensorComplexSection_eq_forgetUnit (Y : RingedSite.{u, u, u})
    [HasWeakSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [(sheafTensor.{u, u, u, u, u} Y.O).Additive]
    [∀ M, ((sheafTensor.{u, u, u, u, u} Y.O).obj M).Additive]
    [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ),
      HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor.{u, u, u, u, u} Y.O)
        (ComplexShape.up ℤ)]
    {K L : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ}
    (t r c : ℤ) (htr : t + r = c) {W : Y.C}
    (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    tensorComplexSection Y t r c htr k l =
      (HomologicalComplex.ιMapBifunctor K L (sheafTensor Y.O) (ComplexShape.up ℤ) t r c
          (by simpa using htr)).val.app (op W)
        (((sheafificationForgetAdjunction Y.O).unit.app ((K.X t).val ⊗ (L.X r).val)).app (op W)
          (k ⊗ₜ[(ringSheaf Y.O).obj.obj (op W)] l)) :=
  (congrArg ((HomologicalComplex.ιMapBifunctor K L (sheafTensor Y.O) (ComplexShape.up ℤ)
      t r c (by simpa using htr)).val.app (op W))
    (sheafificationForgetAdjunction_unit_app_app_apply Y.O ((K.X t).val ⊗ (L.X r).val) (op W)
      (k ⊗ₜ[(ringSheaf Y.O).obj.obj (op W)] l))).symm

variable (X : RingedSite.{u, u, u}) (U : X.C)
  [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M, ((sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor.{u, u, u, u, u} X.O) (ComplexShape.up ℤ)]
  [(sheafTensor.{u, u, u, u, u} (X.O.over U)).Additive]
  [∀ M : SheafOfModules.{u} (ringSheaf (X.O.over U)),
    ((sheafTensor.{u, u, u, u, u} (X.O.over U)).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (ringSheaf (X.O.over U))) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor.{u, u, u, u, u} (X.O.over U))
      (ComplexShape.up ℤ)]
  (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- On `A^t|_U ⊗_{O|_U} B^r|_U` the inverse of `Tot(A ⊗_O B)|_U ≅ Tot(A|_U ⊗_{O|_U} B|_U)` is the
inverse of `(A^t ⊗_O B^r)|_U ≅ A^t|_U ⊗_{O|_U} B^r|_U` followed by the inclusion. -/
lemma ι_tensorComplexOverIso_inv (t r c : ℤ)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (t, r) = c) :
    (overSheafTensorBicomplex X U A B).ιTotal (ComplexShape.up ℤ) t r c h ≫
        (tensorComplexOverIso X U A B).inv.f c =
      (sheafTensorOverIso X U (A.X t) (B.X r)).inv ≫
        (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).map
          ((sheafTensorBicomplex X A B).ιTotal (ComplexShape.up ℤ) t r c h) :=
  HomologicalComplex₂.TotalMap.ι_mapTotalIsoOfIso_inv
    (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U) (sheafTensorBicomplex X A B) _
    (overSheafTensorBicomplexIso X U A B) t r c h

/-- The isomorphism `Tot(A|_U ⊗_{O|_U} B|_U) ≅ Tot(A ⊗_O B)|_U` sends `a ⊗ b` to `a ⊗ b`. -/
lemma tensorComplexOverIso_inv_tensorComplexSection
    (W : (X.over U).C) (t r c : ℤ) (h : t + r = c)
    (a : ((restrictComplex X A U).X t).val.obj (op W))
    (b : ((restrictComplex X B U).X r).val.obj (op W)) :
    ((tensorComplexOverIso X U A B).inv.f c).val.app (op W)
        (tensorComplexSection (X.over U) (K := restrictComplex X A U) (L := restrictComplex X B U)
          t r c h a b) =
      tensorComplexSection X t r c h a b := by
  refine (congrArg (((tensorComplexOverIso X U A B).inv.f c).val.app (op W))
    (tensorComplexSection_eq_forgetUnit (X.over U) (K := restrictComplex X A U)
      (L := restrictComplex X B U) t r c h a b)).trans ?_
  refine (congrArg (fun z ↦ z.val.app (op W) ((overTensorUnit X U (A.X t) (B.X r)).app (op W)
      (a ⊗ₜ[((ringSheaf X.O).over U).obj.obj (op W)] b)))
    (ι_tensorComplexOverIso_inv X U A B t r c (by simpa using h))).trans ?_
  refine (congrArg (((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).map
      ((sheafTensorBicomplex X A B).ιTotal (ComplexShape.up ℤ) t r c
        (by simpa using h))).val.app (op W))
    (congrArg (fun z ↦ z.app (op W) (a ⊗ₜ[((ringSheaf X.O).over U).obj.obj (op W)] b))
      (overTensorUnit_comp_sheafTensorOverIso_inv X U (A.X t) (B.X r)))).trans ?_
  exact (tensorComplexSection_eq_forgetUnit X t r c h a b).symm

/-! ### The total tensor product `tensorTotal` -/

/-- If the inverse of an isomorphism `e` of complexes sends `y` to `x`, then `e` sends `x` to
`y`. -/
private lemma iso_hom_val_app_of_inv {D : Type u} [Category.{u} D]
    {J : GrothendieckTopology D} {R : Sheaf J RingCat.{u}}
    {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (e : K ≅ L) (c : ℤ) (V : Dᵒᵖ)
    (x : (K.X c).val.obj V) (y : (L.X c).val.obj V) (hy : (e.inv.f c).val.app V y = x) :
    (e.hom.f c).val.app V x = y := by
  subst hy
  exact congrArg
    (fun z ↦ (SheafOfModules.Hom.val (HomologicalComplex.Hom.f z c)).app V y) e.inv_hom_id

/-- The isomorphism `Tot(A|_U ⊗_{O|_U} B|_U) ≅ Tot(A ⊗_O B)|_U` sends `a ⊗ b` to `a ⊗ b`. -/
lemma tensorTotalOverIso_inv_tensorTotalSectionAt
    (W : (X.over U).C) (t r c : ℤ) (h : t + r = c)
    (a : ((restrictComplex X A U).X t).val.obj (op W))
    (b : ((restrictComplex X B U).X r).val.obj (op W)) :
    ((tensorTotalOverIso X U A B).inv.f c).val.app (op W)
        (tensorTotalSectionAt (X.over U) (restrictComplex X A U) (restrictComplex X B U)
          W t r c h a b) =
      tensorTotalSectionAt X A B W.left t r c h a b := by
  have hA := iso_hom_val_app_of_inv (tensorTotalIsoTensorComplex (X.over U)
      (restrictComplex X A U) (restrictComplex X B U)) c (op W) _ _
    (tensorTotalIsoTensorComplex_inv_tensorComplexSection (X.over U)
      (restrictComplex X A U) (restrictComplex X B U) W t r c h a b)
  have hB := tensorComplexOverIso_inv_tensorComplexSection X U A B W t r c h a b
  have hC := tensorTotalIsoTensorComplex_inv_tensorComplexSection X A B W.left t r c h a b
  exact ((congrArg (fun y ↦ ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).map
        ((tensorTotalIsoTensorComplex X A B).inv.f c)).val.app (op W)
      (((tensorComplexOverIso X U A B).inv.f c).val.app (op W) y)) hA).trans
    (congrArg (((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).map
      ((tensorTotalIsoTensorComplex X A B).inv.f c)).val.app (op W)) hB)).trans hC

/-- The isomorphism `Tot(A ⊗_O B)|_U ≅ Tot(A|_U ⊗_{O|_U} B|_U)` sends `a ⊗ b` to `a ⊗ b`. -/
lemma tensorTotalOverIso_hom_tensorTotalSectionAt
    (W : (X.over U).C) (t r c : ℤ) (h : t + r = c)
    (a : ((restrictComplex X A U).X t).val.obj (op W))
    (b : ((restrictComplex X B U).X r).val.obj (op W)) :
    ((tensorTotalOverIso X U A B).hom.f c).val.app (op W)
        (tensorTotalSectionAt X A B W.left t r c h a b) =
      tensorTotalSectionAt (X.over U) (restrictComplex X A U) (restrictComplex X B U)
        W t r c h a b :=
  iso_hom_val_app_of_inv _ c (op W) _ _
    (tensorTotalOverIso_inv_tensorTotalSectionAt X U A B W t r c h a b)

end AlgebraicGeometry.RingedSite

end
