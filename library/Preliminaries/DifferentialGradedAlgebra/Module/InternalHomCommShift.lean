/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedTriangulated
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedFunctorCriterion
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedHomFunctor
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedHomOrthogonal
public import Preliminaries.DifferentialGradedAlgebra.Module.ExactFunctor
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomShiftFunctor
public import Preliminaries.DifferentialGradedAlgebra.Module.PropertyIResolutionExists
public import Preliminaries.Tags.StacksAttribute

/-!
# Exactness of internal Hom and of derived Hom

Let `N` be a differential graded `(A, B)`-bimodule.  The functors `Hom(N, -) : K(B, d) ⥤ K(A, d)`
and `R Hom(N, -) : D(B, d) ⥤ D(A, d)` commute with the shift and are exact.

## Main results

* `DifferentialGradedModule.homHomotopyCategoryFunctor_isTriangulated`: `Hom(N, -)` is exact.
* `DifferentialGradedModule.derivedHomFunctor_isTriangulated`: `R Hom(N, -)` is exact.

## References

* [Stacks Project, Tag 0FQR](https://stacks.math.columbia.edu/tag/0FQR)
* [Stacks Project, Tag 09LH](https://stacks.math.columbia.edu/tag/09LH)
* [Stacks Project, Tag 09LI](https://stacks.math.columbia.edu/tag/09LI)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] (A B : DifferentialGradedAlgebra.{u, u} R)
  (N : DifferentialGradedModule.{u, u, u} B) (L : BimoduleStructure A B N)

private def shiftZeroCompare (P : DifferentialGradedModule.{u, u, u} B) :
    shift ((homModuleFunctor A B N L).obj P) 0 ⟶
      (homModuleFunctor A B N L).obj (shift P 0) :=
  (shiftFunctorZero (DifferentialGradedModule A) ℤ).hom.app
      ((homModuleFunctor A B N L).obj P) ≫
    (homModuleFunctor A B N L).map
      ((shiftFunctorZero (DifferentialGradedModule B) ℤ).inv.app P)

private theorem isShiftComparison_shiftZeroCompare (P : DifferentialGradedModule.{u, u, u} B) :
    HomModuleData.IsShiftComparison 0 (homModulePresentation A B N L P)
      (homModulePresentation A B N L (shift P 0)) (shiftZeroCompare A B N L P) := by
  intro n p f x
  let v : ((homModuleFunctor A B N L).obj P).grading n :=
    ⟨f.1, mem_grading_congr (show n + 0 = n by lia) f.property⟩
  let h := (shiftFunctorZero (DifferentialGradedModule B) ℤ).inv.app P
  have hval : (shiftZeroCompare A B N L P).toFun f.1 =
      (((homModuleFunctor A B N L).map h).gradedMap n v).1 :=
    congrArg ((homModuleFunctor A B N L).map h).toFun
      (shiftFunctorZero_hom_toFun ((homModuleFunctor A B N L).obj P) f.1)
  refine Eq.trans (homogeneousEquiv_val_apply_congr
    (homModulePresentation A B N L (shift P 0)) (rfl : n = n) _
    (((homModuleFunctor A B N L).map h).gradedMap n v) hval x) ?_
  refine Eq.trans (homModuleFunctor_map_homogeneousEquiv_apply A B N L h n v x) ?_
  refine Eq.trans (shiftFunctorZero_inv_toFun P _) ?_
  exact homogeneousEquiv_val_apply_congr (homModulePresentation A B N L P)
    (show n = n + 0 by lia) v f rfl x

private def shiftAddCompare (P : DifferentialGradedModule.{u, u, u} B) (a b : ℤ) :
    shift ((homModuleFunctor A B N L).obj P) (a + b) ⟶
      (homModuleFunctor A B N L).obj (shift P (a + b)) :=
  (shiftFunctorAdd (DifferentialGradedModule A) a b).hom.app
      ((homModuleFunctor A B N L).obj P) ≫
    (CategoryTheory.shiftFunctor (DifferentialGradedModule A) b).map
      (homPresentationShiftIso A B N L P a).hom ≫
    (homPresentationShiftIso A B N L (shift P a) b).hom ≫
    (homModuleFunctor A B N L).map
      ((shiftFunctorAdd (DifferentialGradedModule B) a b).inv.app P)

private theorem isShiftComparison_shiftAddCompare (P : DifferentialGradedModule.{u, u, u} B)
    (a b : ℤ) :
    HomModuleData.IsShiftComparison (a + b) (homModulePresentation A B N L P)
      (homModulePresentation A B N L (shift P (a + b))) (shiftAddCompare A B N L P a b) := by
  intro n p f x
  set F := homModuleFunctor A B N L
  set φ₁ := (homPresentationShiftIso A B N L P a).hom
  set φ₂ := (homPresentationShiftIso A B N L (shift P a) b).hom
  let addInv := (shiftFunctorAdd (DifferentialGradedModule B) a b).inv.app P
  let f1 : (homModulePresentation A B N L P).module.grading (n + b + a) :=
    ⟨f.1, mem_grading_congr (show n + (a + b) = n + b + a by lia) f.property⟩
  let f2 : (homModulePresentation A B N L (shift P a)).module.grading (n + b) :=
    ⟨φ₁.toFun f1.1, φ₁.map_grading (n + b) f1.1 f1.property⟩
  let w : (homModulePresentation A B N L (shift (shift P a) b)).module.grading n :=
    ⟨φ₂.toFun f2.1, φ₂.map_grading n f2.1 f2.property⟩
  have hval : (shiftAddCompare A B N L P a b).toFun f.1 = ((F.map addInv).gradedMap n w).1 :=
    congrArg (fun z ↦ (F.map addInv).toFun (φ₂.toFun (φ₁.toFun z)))
      (shiftFunctorAdd_hom_toFun (F.obj P) a b f.1)
  refine Eq.trans (homogeneousEquiv_val_apply_congr
    (homModulePresentation A B N L (shift P (a + b))) (rfl : n = n) _
    ((F.map addInv).gradedMap n w) hval x) ?_
  refine Eq.trans (homModuleFunctor_map_homogeneousEquiv_apply A B N L addInv n w x) ?_
  refine Eq.trans (shiftFunctorAdd_inv_toFun P a b _) ?_
  refine Eq.trans (HomModuleData.isShiftComparison_shiftComparison b
    (homModulePresentation A B N L (shift P a))
    (homModulePresentation A B N L (shift (shift P a) b)) n p f2 x) ?_
  refine Eq.trans (HomModuleData.isShiftComparison_shiftComparison a
    (homModulePresentation A B N L P) (homModulePresentation A B N L (shift P a))
    (n + b) p f1 x) ?_
  exact homogeneousEquiv_val_apply_congr (homModulePresentation A B N L P)
    (show n + b + a = n + (a + b) by lia) f1 f rfl x

private theorem commShiftIsoZero_inv_app_eq (P : DifferentialGradedModule.{u, u, u} B) :
    (Functor.CommShift.isoZero (homModuleFunctor A B N L) ℤ).inv.app P =
      shiftZeroCompare A B N L P := by
  simp [Functor.CommShift.isoZero, shiftZeroCompare]

private theorem commShiftIsoAdd_inv_app_eq (P : DifferentialGradedModule.{u, u, u} B) (a b : ℤ) :
    (Functor.CommShift.isoAdd (homModuleFunctorShiftIso A B N L a).symm
        (homModuleFunctorShiftIso A B N L b).symm).inv.app P =
      shiftAddCompare A B N L P a b :=
  Functor.CommShift.isoAdd_inv_app ..

/-- The functor `Hom(N, -)` of differential graded modules commutes with the shift. -/
@[stacks 0FQR]
instance homModuleFunctorCommShift : (homModuleFunctor A B N L).CommShift ℤ where
  commShiftIso k := (homModuleFunctorShiftIso A B N L k).symm
  commShiftIso_zero := by
    ext P
    refine (Iso.inv_eq_inv (homPresentationShiftIso A B N L P 0)
      ((Functor.CommShift.isoZero (homModuleFunctor A B N L) ℤ).app P).symm).2 ?_
    refine HomModuleData.shiftComparison_unique (homPresentationShiftIso_apply A B N L P 0) ?_
    rw [Iso.symm_hom, Iso.app_inv, commShiftIsoZero_inv_app_eq]
    exact isShiftComparison_shiftZeroCompare A B N L P
  commShiftIso_add a b := by
    ext P
    refine (Iso.inv_eq_inv (homPresentationShiftIso A B N L P (a + b))
      ((Functor.CommShift.isoAdd (homModuleFunctorShiftIso A B N L a).symm
        (homModuleFunctorShiftIso A B N L b).symm).app P).symm).2 ?_
    refine HomModuleData.shiftComparison_unique
      (homPresentationShiftIso_apply A B N L P (a + b)) ?_
    rw [Iso.symm_hom, Iso.app_inv, commShiftIsoAdd_inv_app_eq]
    exact isShiftComparison_shiftAddCompare A B N L P a b

/-- The functor `Hom(N, -)` of homotopy categories commutes with the shift. -/
instance homHomotopyCategoryFunctorCommShift : (homHomotopyCategoryFunctor A B N L).CommShift ℤ :=
  commShiftOfQuotientIso (homModuleFunctor A B N L) (homHomotopyDescent N L).symm

/-- The isomorphism between the functors `Hom(N, -)` on modules and on homotopy categories is
compatible with the shift. -/
instance homHomotopyDescent_commShift : NatTrans.CommShift (homHomotopyDescent N L).hom ℤ :=
  have : NatTrans.CommShift (homHomotopyDescent N L).symm.hom ℤ :=
    commShift_hom_of_quotientIso (homModuleFunctor A B N L) (homHomotopyDescent N L).symm
  NatTrans.CommShift.of_iso_inv (homHomotopyDescent N L).symm ℤ

/-- Postcomposition with `δ : P ⟶ P'[k]`, as a homogeneous map of degree `k`, corresponds to
postcomposition with the homomorphism `δ`. -/
private theorem homPresentationShiftIso_map_toHomogeneousMap {P P' : DifferentialGradedModule B}
    {k : ℤ} (δ : P ⟶ shift P' k) (z : ((homModuleFunctor A B N L).obj P).M) :
    (homPresentationShiftIso A B N L P' k).hom.toFun
        (((homDGFunctor A B N L).map δ.toHomogeneousMap).1 z) =
      ((homModuleFunctor A B N L).map δ).toFun z := by
  induction z using DirectSum.Decomposition.inductionOn
    ((homModuleFunctor A B N L).obj P).grading with
  | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans (map_zero _).symm)
  | add x y hx hy =>
    exact (congrArg _ (map_add _ x y)).trans
      ((map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm))
  | @homogeneous p u =>
    set e := (homPresentationShiftIso A B N L P' k).hom
    let w : (homModulePresentation A B N L P').module.grading (p + k) :=
      ⟨((homDGFunctor A B N L).map δ.toHomogeneousMap).1 u.1,
        ((homDGFunctor A B N L).map δ.toHomogeneousMap).2.1 p u.1 u.property⟩
    have h : (⟨e.toFun w.1, e.map_grading p w.1 w.2⟩ :
        (homModulePresentation A B N L (shift P' k)).module.grading p) =
        ((homModuleFunctor A B N L).map δ).gradedMap p u := by
      refine ((homModulePresentation A B N L (shift P' k)).homogeneousEquiv p).injective
        (homogeneousMap_ext fun q y ↦ ?_)
      refine (homPresentationShiftIso_apply A B N L P' k p q w y).trans (Eq.trans ?_
        (homModuleFunctor_map_homogeneousEquiv_apply A B N L δ p u y).symm)
      refine (homogeneousEquiv_val_apply_congr (homModulePresentation A B N L P') (add_comm p k) w
        _ (homPostcompHomogeneousMap_apply A B N L (homModulePresentation A B N L P)
          (homModulePresentation A B N L P') k p δ.toHomogeneousMap u) y).trans ?_
      exact LinearMap.congr_fun (congrArg Subtype.val (LinearEquiv.apply_symm_apply
        ((homModulePresentation A B N L P').homogeneousEquiv (k + p)) _)) y
    exact congrArg Subtype.val h

/-- The functor `Hom(N, -)` from `K(B, d)` to `K(A, d)` is exact. -/
@[stacks 09LH]
instance homHomotopyCategoryFunctor_isTriangulated :
    (homHomotopyCategoryFunctor A B N L).IsTriangulated :=
  isTriangulated_of_quotientIso (homModuleFunctor A B N L) (homHomotopyDescent N L).symm
    fun {X _ _} _ _ c ↦ by
      refine ⟨c.map (homDGFunctor A B N L), (Iso.eq_comp_inv
        (homPresentationShiftIso A B N L X 1)).mpr (Hom.ext (LinearMap.ext fun z ↦ ?_))⟩
      refine Eq.trans ?_ (homPresentationShiftIso_map_toHomogeneousMap A B N L _ z)
      exact congrArg (homPresentationShiftIso A B N L X 1).hom.toFun
        (LinearMap.congr_fun (connectingHom_map_toFun (homDGFunctor A B N L) c) z)

/-- The functor `Hom_B(N, -) : K(B, d) ⥤ D(A, d)` commutes with shifts. -/
instance homToDerivedCategoryCommShift : (homToDerivedCategory A B N L).CommShift ℤ :=
  inferInstanceAs
    ((homHomotopyCategoryFunctor A B N L ⋙ (quasiIsomorphisms A).Q).CommShift ℤ)

/-- The functor `RHom(N, -)` commutes with shifts. -/
instance derivedHomFunctorCommShift : (derivedHomData A B N L).functor.CommShift ℤ :=
  have := (derivedHomData A B N L).isRightDerived
  Functor.IsRightDerivedFunctor.commShift (derivedHomData A B N L).functor
    (derivedHomData A B N L).comparison (quasiIsomorphisms B) ℤ

/-- The morphism `Hom_B(N, M) ⟶ RHom(N, M)`, natural in the object `M` of `K(B, d)`, commutes with
shifts. -/
instance derivedHomComparisonCommShift :
    NatTrans.CommShift (derivedHomData A B N L).comparison ℤ :=
  have := (derivedHomData A B N L).isRightDerived
  Functor.IsRightDerivedFunctor.natTrans_commShift (derivedHomData A B N L).functor
    (derivedHomData A B N L).comparison (quasiIsomorphisms B) ℤ

/-- The functor `Hom_B(N, -) : K(B, d) ⥤ D(A, d)` is exact. -/
instance homToDerivedCategory_isTriangulated : (homToDerivedCategory A B N L).IsTriangulated :=
  inferInstanceAs
    ((homHomotopyCategoryFunctor A B N L ⋙ (quasiIsomorphisms A).Q).IsTriangulated)

variable {A B} in
/-- Every object of `D(B, d)` is isomorphic to an object `I` such that `Hom_{K(B, d)}(M, I) = 0` for
all acyclic `M`. -/
theorem exists_rightOrthogonal_resolution (B : DifferentialGradedAlgebra.{u, u} R)
    (X : (quasiIsomorphisms.{u, u, u} B).Localization) :
    ∃ I : HomotopyCategory.{u, u, u} B, (acyclic B).rightOrthogonal I ∧
      Nonempty ((quasiIsomorphisms B).Q.obj I ≅ X) := by
  obtain ⟨I, s, hs, hI⟩ := exists_trW_rightOrthogonal_of_exists_quasiIso_rightOrthogonal B
    (exists_quasiIso_rightOrthogonal_acyclic B) ((quasiIsomorphisms B).Q.objPreimage X)
  rw [acyclic_trW_eq_quasiIsomorphisms B] at hs
  have hqs : IsIso ((quasiIsomorphisms B).Q.map s) :=
    Localization.inverts (quasiIsomorphisms B).Q (quasiIsomorphisms B) s hs
  exact ⟨I, hI, ⟨(asIso ((quasiIsomorphisms B).Q.map s)).symm ≪≫
    (quasiIsomorphisms B).Q.objObjPreimageIso X⟩⟩

/-- The functor `RHom(N, -) : D(B, d) ⥤ D(A, d)` is exact. -/
instance derivedHomFunctor_isTriangulated :
    (derivedHomData A B N L).functor.IsTriangulated := by
  have hres := (derivedHomData A B N L).isRightDerived
  refine Functor.isTriangulated_of_leftExtension (derivedHomData A B N L).functor
    (derivedHomData A B N L).comparison fun X Y φ ↦ ?_
  obtain ⟨I, hI, ⟨eI⟩⟩ := exists_rightOrthogonal_resolution B X
  obtain ⟨J, hJ, ⟨eJ⟩⟩ := exists_rightOrthogonal_resolution B Y
  obtain ⟨g, hg⟩ := (bijective_q_map_of_rightOrthogonal hJ I).surjective
    (eI.hom ≫ φ ≫ eJ.inv)
  obtain ⟨Z, k, δ, hT⟩ := Pretriangulated.distinguished_cocone_triangle g
  have hZ : (acyclic B).rightOrthogonal Z :=
    (acyclic B).rightOrthogonal.ext_of_isTriangulatedClosed₃ _ hT hI hJ
  refine ⟨Pretriangulated.Triangle.mk g k δ, hT,
    DerivedHomData.isIso_comparison_app_of_rightOrthogonal A B L (derivedHomData A B N L)
      (exists_quasiIso_rightOrthogonal_acyclic B) hI,
    DerivedHomData.isIso_comparison_app_of_rightOrthogonal A B L (derivedHomData A B N L)
      (exists_quasiIso_rightOrthogonal_acyclic B) hJ,
    DerivedHomData.isIso_comparison_app_of_rightOrthogonal A B L (derivedHomData A B N L)
      (exists_quasiIso_rightOrthogonal_acyclic B) hZ, ⟨Arrow.isoMk eI eJ ?_⟩⟩
  simp [hg]

end DifferentialGradedModule

end
