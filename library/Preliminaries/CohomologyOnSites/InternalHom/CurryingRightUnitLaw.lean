/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CurryingRightUnitLaw.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.CurryingUnitLaw
public import Preliminaries.CohomologyOnSites.TensorComplex.UnitRightFactorCollapse

/-!
# The currying isomorphism for `L = O[0]`

Let `X` be a ringed site and let `A`, `M` be complexes of `O`-modules. The isomorphisms
`SheafHom(O[0], M) ≅ M` and `Tot(A ⊗ O[0]) ≅ A` are compatible with the currying isomorphism
`SheafHom(A, SheafHom(O[0], M)) ≅ SheafHom(Tot(A ⊗ O[0]), M)`.

## Main results

* `AlgebraicGeometry.RingedSite.homMap_structureSheafHomIso_inv_comp_sheafHomTensorCurryIso'`: this
  compatibility.

## References

* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
* [Stacks Project, Tag 0FNG](https://stacks.math.columbia.edu/tag/0FNG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf tensorComplex)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  ringSheafOverSectionsCommRing

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

variable (A M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The isomorphism `Tot(A ⊗ O[0]) ≅ A` takes `a ⊗ 1` to `a`. -/
private lemma structureSheafComplexTensorRightIso_hom_f_val_app_one (c : ℤ) (W : X.C)
    (a : (A.X c).val.obj (op W)) :
    ((structureSheafComplexTensorRightIso X A).hom.f c).val.app (op W)
        (tensorComplexSection X c 0 c (add_zero c) a (structureSheafOne X W)) = a :=
  rightUnitor_hom_f_val_app_one X A c W a

/-- The curried section of `s`, as a section of `SheafHom(A, SheafHom(O[0], M))`, is `s` after
`Tot(A ⊗ O[0]) ≅ A`. -/
lemma curryFun_homMap_structureSheafHomIso_inv (n : ℤ) (U : X.C)
    (s : ((sheafHomComplex X A M).obj.X n).val.obj (op U)) :
    curryFun X U
        (((homMap X (𝟙 A) (structureSheafHomIso X M).inv).f n).val.app (op U) s) =
      ((homMap X (structureSheafComplexTensorRightIso X A).hom (𝟙 M)).f n).val.app (op U) s := by
  refine homSection_tensor_ext X U fun c d hcd t r htr W g a k ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr
  · obtain rfl : c = t := by lia
    subst hcd
    obtain ⟨k, rfl⟩ : ∃ k' : (ringSheaf X.O).obj.obj (op W),
        (k' : ((structureSheafComplex X).X 0).val.obj (op W)) = k := ⟨k, rfl⟩
    have hks : (k • structureSheafOne X W :
        ((structureSheafComplex X).X 0).val.obj (op W)) = k := by
      exact mul_one k
    rw [← hks, tensorComplexSection_smul_right, applyHomSectionOver_smul_right,
      applyHomSectionOver_smul_right, applyHomSectionOver_curryFun,
      ← curryRule_degree X U _ c 0 (c + n) (c + n) rfl (by lia) g a (structureSheafOne X W),
      applyHomSectionOver_homMap, id_f_val_app_apply,
      applyHomSection_structureSheafHomIso_inv, applyHomSectionOver_homMap,
      structureSheafComplexTensorRightIso_hom_f_val_app_one, id_f_val_app_apply]
  · rw [structureSheafComplex_section_eq_zero X W hr k]
    have h0 : tensorComplexSection X (K := A) (L := structureSheafComplex X) t r c htr a 0 = 0 := by
      simpa using tensorComplexSection_smul_right X t r c htr (0 : (ringSheaf X.O).obj.obj (op W)) a
        (0 : ((structureSheafComplex X).X r).val.obj (op W))
    rw [h0]
    exact (map_zero _).trans (map_zero _).symm

/-- The composition `SheafHom(A, M) ≅ SheafHom(A, SheafHom(O[0], M)) ≅ SheafHom(Tot(A ⊗ O[0]), M)`
is induced by `Tot(A ⊗ O[0]) ≅ A`. -/
theorem homMap_structureSheafHomIso_inv_comp_sheafHomTensorCurryIso' :
    homMap X (𝟙 A) (structureSheafHomIso X M).inv ≫
        (sheafHomTensorCurryIso X A (structureSheafComplex X) M).hom =
      homMap X (structureSheafComplexTensorRightIso X A).hom (𝟙 M) := by
  exact HomologicalComplex.hom_ext _ _ fun n ↦ sheafOfModules_hom_ext_apply fun V s ↦
    curryFun_homMap_structureSheafHomIso_inv X A M n V.unop s

end AlgebraicGeometry.RingedSite

end
