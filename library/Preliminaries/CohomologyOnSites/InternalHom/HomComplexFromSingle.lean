/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/HomComplexFromSingle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforward
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.Algebra.Homology.Additive
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexTerms
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomDegreeProjectionEvaluation
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomVariance
import Preliminaries.Categories.Adjunction.PiProduct

/-!
# The internal Hom complex out of a module in degree zero

Let `(C, O)` be a ringed site, `M` an `O`-module and `F` a complex of `O`-modules. The complex
`SheafHom(M[0], F)` is `SheafHom(M, -)` applied to the terms of `F`.

## Main definitions

* `AlgebraicGeometry.RingedSite.homDegreeIsoSingleSource`: the isomorphism
  `SheafHom(M[0], F)^n ≅ SheafHom(M, F^n)`.
* `AlgebraicGeometry.RingedSite.sheafHomComplexSingleSourceIso`: the isomorphism of complexes.
* `AlgebraicGeometry.RingedSite.sheafHomComplexSingleIso`: the isomorphism
  `SheafHom(A[0], B[0]) ≅ SheafHom(A, B)[0]`.

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.SheafOfModules.InternalHom (internalHomSecondFunctor)

universe u

namespace AlgebraicGeometry.RingedSite

variable (Y : RingedSite.{u, u, u}) (M : SheafOfModules.{u} (ringSheaf Y.O))
  (F : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ)

/-- The functor `SheafHom(M, -)` is additive. -/
instance internalHomSecondFunctor_additive : (internalHomSecondFunctor Y.J Y.O M).Additive where
  map_add {A B f g} := by
    ext U s
    refine PresheafOfModules.hom_ext fun W ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
    rfl

/-- The projection of `SheafHom(M[0], F)^n` to the factor `SheafHom(M, F^n)` is an isomorphism. -/
theorem isIso_homDegreeProjection_singleSource (n : ℤ) :
    IsIso (homDegreeProjection Y
      ((single (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ) 0).obj M) F n 0) :=
  isIso_fan_proj_of_isZero _ (homDegreeIsLimit Y _ F n) 0 fun q hq ↦
    internalHomSheaf_isZero_of_isZero Y
      (isZero_single_obj_X (ComplexShape.up ℤ) 0 M (-q) (by lia))

/-- The isomorphism `SheafHom(M[0], F)^n ≅ SheafHom(M, F^n)`. -/
def homDegreeIsoSingleSource (n : ℤ) :
    (sheafHomComplex Y ((single (SheafOfModules.{u} (ringSheaf Y.O))
        (ComplexShape.up ℤ) 0).obj M) F).obj.X n ≅
      (internalHomSecondFunctor Y.J Y.O M).obj (F.X n) :=
  have := isIso_homDegreeProjection_singleSource Y M F n
  asIso (homDegreeProjection Y _ F n 0) ≪≫
    (internalHomSecondFunctor Y.J Y.O M).mapIso (F.XIsoOfEq (sub_zero n))

/-- `homDegreeIsoSingleSource` on sections. -/
theorem homDegreeIsoSingleSource_hom_app (n : ℤ) (U V : Y.C) (i : V ⟶ U)
    (s : ((sheafHomComplex Y ((single (SheafOfModules.{u} (ringSheaf Y.O))
      (ComplexShape.up ℤ) 0).obj M) F).obj.X n).val.obj (op U))
    (y : M.val.obj (op V)) :
    ((homDegreeIsoSingleSource Y M F n).hom.val.app (op U) s).app (op (Over.mk i)) y =
      (F.XIsoOfEq (sub_zero n)).hom.val.app (op V)
        (applyHomSectionOver Y (sheafHomComplex Y _ F) U V i n (-0) (n - 0) (by lia) s y) :=
  rfl

/-- `homDegreeIsoSingleSource` carries the differential of `SheafHom(M[0], F)` to postcomposition
with the differential of `F`. -/
theorem d_homDegreeIsoSingleSource_hom_app (n : ℤ) (U V : Y.C) (i : V ⟶ U)
    (s : ((sheafHomComplex Y ((single (SheafOfModules.{u} (ringSheaf Y.O))
      (ComplexShape.up ℤ) 0).obj M) F).obj.X n).val.obj (op U))
    (y : M.val.obj (op V)) :
    (F.d n (n + 1)).val.app (op V)
        (((homDegreeIsoSingleSource Y M F n).hom.val.app (op U) s).app (op (Over.mk i)) y) =
      ((homDegreeIsoSingleSource Y M F (n + 1)).hom.val.app (op U)
        (((sheafHomComplex Y _ F).obj.d n (n + 1)).val.app (op U) s)).app (op (Over.mk i)) y := by
  have hz : (((single (SheafOfModules.{u} (ringSheaf Y.O))
      (ComplexShape.up ℤ) 0).obj M).d (-0) (-0 + 1)).val.app (op V) y = 0 :=
    congrArg (fun φ : (((single (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ) 0).obj M).X
      (-0) ⟶ _) ↦ φ.val.app (op V) y) (HomologicalComplex.single_obj_d _ _ _ _ _)
  have key : F.d (n - 0) (n + 1 - 0) ≫ (F.XIsoOfEq (sub_zero (n + 1))).hom =
      (F.XIsoOfEq (sub_zero n)).hom ≫ F.d n (n + 1) := by
    rw [HomologicalComplex.d_comp_XIsoOfEq_hom, HomologicalComplex.XIsoOfEq_hom_comp_d]
  rw [homDegreeIsoSingleSource_hom_app, homDegreeIsoSingleSource_hom_app,
    applyHomSectionOver_differential Y _ U V i n (-0) (n - 0) (n + 1 - 0) (by lia) (by lia)
      s y, hz, show applyHomSectionOver Y (sheafHomComplex Y _ F) U V i n (-0 + 1) (n + 1 - 0)
      (by lia) s 0 = 0 from map_zero _, smul_zero, add_zero]
  exact (congrArg (fun f : F.X (n - 0) ⟶ F.X (n + 1) ↦ f.val.app (op V)
    (applyHomSectionOver Y (sheafHomComplex Y _ F) U V i n (-0) (n - 0) (by lia) s y))
    key).symm

/-- The complex `SheafHom(M[0], F)` is `SheafHom(M, -)` applied to the terms of `F`. -/
def sheafHomComplexSingleSourceIso :
    (sheafHomComplex Y ((single (SheafOfModules.{u} (ringSheaf Y.O))
        (ComplexShape.up ℤ) 0).obj M) F).obj ≅
      ((internalHomSecondFunctor Y.J Y.O M).mapHomologicalComplex (ComplexShape.up ℤ)).obj F :=
  Hom.isoOfComponents (homDegreeIsoSingleSource Y M F) (by
    rintro n _ rfl
    ext U s
    refine PresheafOfModules.hom_ext fun W ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
    exact d_homDegreeIsoSingleSource_hom_app Y M F n U.unop W.unop.left W.unop.hom s y)

variable (A B : SheafOfModules.{u} (ringSheaf Y.O))

/-- The isomorphism `SheafHom(A[0], B[0]) ≅ SheafHom(A, B)[0]`. -/
def sheafHomComplexSingleIso :
    (sheafHomComplex Y ((single _ (ComplexShape.up ℤ) 0).obj A)
        ((single _ (ComplexShape.up ℤ) 0).obj B)).obj ≅
      (single _ (ComplexShape.up ℤ) 0).obj (internalHomSheaf Y A B) :=
  sheafHomComplexSingleSourceIso Y A _ ≪≫
    (singleMapHomologicalComplex (internalHomSecondFunctor Y.J Y.O A) (ComplexShape.up ℤ) 0).app B

variable {A} {A' : SheafOfModules.{u} (ringSheaf Y.O)}

/-- `sheafHomComplexSingleIso` is natural in the source. -/
theorem sheafHomComplexSingleIso_naturality_source (ι : A' ⟶ A) :
    homMap Y ((single (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ) 0).map ι)
        (𝟙 ((single _ (ComplexShape.up ℤ) 0).obj B)) ≫ (sheafHomComplexSingleIso Y A' B).hom =
      (sheafHomComplexSingleIso Y A B).hom ≫
        (single _ (ComplexShape.up ℤ) 0).map (internalHomPre Y ι) := by
  refine to_single_hom_ext ?_
  rw [comp_f, comp_f]
  refine (homDegreeMap_homDegreeProjection_assoc Y _ 0 0 _).trans
    (congrArg (homDegreeProjection Y _ _ 0 0 ≫ ·) ?_)
  ext U s
  rfl

end AlgebraicGeometry.RingedSite

end
