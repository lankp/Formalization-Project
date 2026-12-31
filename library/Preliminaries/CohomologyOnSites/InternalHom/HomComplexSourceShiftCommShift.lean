/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/HomComplexSourceShiftCommShift.lean and
DerivedHomSourceCommShift.lean of the same folder
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Shift.OppositeShift
public import Preliminaries.CohomologyOnSites.InternalHom.Bifunctor
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexShift

/-!
# The internal Hom complex commutes with the shift of its source

Let `(C, O)` be a ringed site and `M` a complex of `O`-modules. The functor
`SheafHom(-, M) : K(O)ᵒᵖ ⥤ K(O)` commutes with the shift, by the isomorphisms
`SheafHom(K[-n], M) ≅ SheafHom(K, M)[n]`.

## Main definitions

* `AlgebraicGeometry.RingedSite.sheafHomComplexFlipCommShift`: this structure.

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
* [Stacks Project, Tag 0FNN](https://stacks.math.columbia.edu/tag/0FNN)
-/

@[expose] public noncomputable section

open CategoryTheory DCAG.CategoryTheory.OppositeShift DCAG.SheafOfModules.Tensor Opposite
open scoped CategoryTheory.Pretriangulated.Opposite

namespace AlgebraicGeometry.RingedSite

universe u

variable (X : RingedSite.{u, u, u}) (M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The isomorphism `SheafHom(K[-n], M) ≅ SheafHom(K, M)[n]`, natural in `K`. -/
def sheafHomOpCommShiftIso (n : ℤ) :
    shiftFunctor (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)ᵒᵖ n ⋙
        (sheafHomComplexBifunctor X).flip.obj M ≅
      (sheafHomComplexBifunctor X).flip.obj M ⋙ shiftFunctor _ n :=
  NatIso.ofComponents
    (fun K ↦ (sheafHomSourceShiftIso X (K := K.unop) (M := M) (-n) n (by lia)).symm)
    fun {K _} f ↦ sheafHomSourceShiftIso_inv_naturality X (K := K.unop) (-n) n (by lia)
      f.unop (𝟙 M)

/-- The inverse of `sheafHomOpCommShiftIso` is `SheafHom(K, M)[n] ≅ SheafHom(K[-n], M)`. -/
lemma sheafHomOpCommShiftIso_inv_app (n : ℤ)
    (K : (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)ᵒᵖ) :
    (sheafHomOpCommShiftIso X M n).inv.app K =
      (sheafHomSourceShiftIso X (K := K.unop) (M := M) (-n) n (by lia)).hom := rfl

/-- `sheafHomOpCommShiftIso` for `n = 0`. -/
private theorem sheafHomOpCommShiftIso_zero :
    sheafHomOpCommShiftIso X M 0 =
      Functor.CommShift.isoZero ((sheafHomComplexBifunctor X).flip.obj M) ℤ := by
  refine Iso.ext_inv <| NatTrans.ext <| funext fun K ↦ ?_
  rw [Functor.CommShift.isoZero_inv_app]
  have h : (sheafHomSourceShiftIso X (K := K.unop) (M := M) 0 0 (by lia)).hom =
      (shiftFunctorZero _ ℤ).hom.app (sheafHomComplex X K.unop M).obj ≫
        homMap X ((shiftFunctorZero _ ℤ).hom.app K.unop) (𝟙 M) := by
    rw [← sheafHomSourceShiftIso_zero X (K := K.unop) (M := M), Category.assoc, homMap_comp,
      Iso.hom_inv_id_app, Category.comp_id, homMap_id, Category.comp_id]
  exact h.trans <| congrArg (fun k ↦ _ ≫ homMap X k (𝟙 M)) (shiftFunctorZero_op_inv_app_unop K).symm

/-- `sheafHomOpCommShiftIso` for a sum. -/
private theorem sheafHomOpCommShiftIso_add (a b : ℤ) :
    sheafHomOpCommShiftIso X M (a + b) =
      Functor.CommShift.isoAdd (sheafHomOpCommShiftIso X M a) (sheafHomOpCommShiftIso X M b) := by
  refine Iso.ext_inv <| NatTrans.ext <| funext fun K ↦ ?_
  rw [Functor.CommShift.isoAdd_inv_app, ← shiftFunctorAdd'_eq_shiftFunctorAdd]
  refine (sheafHomSourceShiftIso_add X (K := K.unop) (M := M) (-a) (-b) (-(a + b)) a b (a + b)
    (by lia) (by lia) (by lia) (by lia)).trans ?_
  exact congrArg (fun k ↦ _ ≫ _ ≫ _ ≫ homMap X k (𝟙 M)) (shiftFunctorAdd_op_inv_app_unop K a b).symm

/-- `SheafHom(-, M)` commutes with the shift. -/
instance sheafHomComplexFlipCommShift : ((sheafHomComplexBifunctor X).flip.obj M).CommShift ℤ where
  commShiftIso := sheafHomOpCommShiftIso X M
  commShiftIso_zero := by exact sheafHomOpCommShiftIso_zero X M
  commShiftIso_add := by exact sheafHomOpCommShiftIso_add X M

end AlgebraicGeometry.RingedSite

end
