/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CurryingUnitLaw.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.CurryingIsomorphism
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
public import Preliminaries.CohomologyOnSites.TensorComplex.UnitLeftFactorCollapse

/-!
# The currying isomorphism for `K = O[0]`

Let `X` be a ringed site and let `L`, `M` be complexes of `O`-modules. The isomorphisms
`SheafHom(O[0], SheafHom(L, M)) ≅ SheafHom(L, M)` and `Tot(O[0] ⊗ L) ≅ L` are compatible with the
currying isomorphism `SheafHom(O[0], SheafHom(L, M)) ≅ SheafHom(Tot(O[0] ⊗ L), M)`.

## Main results

* `AlgebraicGeometry.RingedSite.structureSheafHomIso_inv_comp_sheafHomTensorCurryIso'`: this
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

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The value at `1` of the section of `SheafHom(O[0], I)` given by a section `s` of `I` is the
restriction of `s`. -/
lemma applyHomSectionOver_structureSheafHomIso_inv_one
    (I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    {U W : X.C} (g : W ⟶ U) (n : ℤ)
    (s : (I.X n).val.obj (op U)) :
    applyHomSectionOver X (sheafHomComplex X (structureSheafComplex X) I) U W g n 0 n (zero_add n)
        (((structureSheafHomIso X I).inv.f n).val.app (op U) s) (structureSheafOne X W) =
      restrictSection X g s := by
  rw [← structureSheafOne_restrict X g, applyHomSectionOver_map,
    applyHomSection_structureSheafHomIso_inv]

variable (L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The isomorphism `Tot(O[0] ⊗ L) ≅ L` takes `1 ⊗ l` to `l`. -/
private lemma structureSheafComplexTensorLeftIso_hom_f_val_app_one (c : ℤ) (W : X.C)
    (l : (L.X c).val.obj (op W)) :
    ((structureSheafComplexTensorLeftIso X L).hom.f c).val.app (op W)
        (tensorComplexSection X 0 c c (zero_add c) (structureSheafOne X W) l) = l :=
  leftUnitor_hom_f_val_app_one X L c W l

/-- The curried section of `s`, as a section of `SheafHom(O[0], SheafHom(L, M))`, is `s` after
`Tot(O[0] ⊗ L) ≅ L`. -/
lemma curryFun_structureSheafHomIso_inv (n : ℤ) (U : X.C)
    (s : ((sheafHomComplex X L M).obj.X n).val.obj (op U)) :
    curryFun X U
        (((structureSheafHomIso X (sheafHomComplex X L M).obj).inv.f n).val.app (op U) s) =
      ((homMap X (structureSheafComplexTensorLeftIso X L).hom (𝟙 M)).f n).val.app (op U) s := by
  refine homSection_tensor_ext X U fun c d hcd t r htr W g k l ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht
  · obtain rfl : c = r := by lia
    obtain ⟨k, rfl⟩ : ∃ k' : (ringSheaf X.O).obj.obj (op W),
        (k' : ((structureSheafComplex X).X 0).val.obj (op W)) = k := ⟨k, rfl⟩
    have hks : (k • structureSheafOne X W :
        ((structureSheafComplex X).X 0).val.obj (op W)) = k := by
      exact mul_one k
    rw [← hks, tensorComplexSection_smul_left, applyHomSectionOver_smul_right,
      applyHomSectionOver_smul_right, applyHomSectionOver_curryFun,
      ← curryRule_degree X U _ 0 c d n (zero_add n) hcd g (structureSheafOne X W) l,
      applyHomSectionOver_structureSheafHomIso_inv_one, ← applyHomSectionOver_restrict,
      applyHomSectionOver_homMap, structureSheafComplexTensorLeftIso_hom_f_val_app_one,
      id_f_val_app_apply]
  · rw [structureSheafComplex_section_eq_zero X W ht k]
    have h0 : tensorComplexSection X (K := structureSheafComplex X) (L := L) t r c htr 0 l = 0 := by
      simpa using tensorComplexSection_smul_left X t r c htr (0 : (ringSheaf X.O).obj.obj (op W))
        (0 : ((structureSheafComplex X).X t).val.obj (op W)) l
    rw [h0]
    exact (map_zero _).trans (map_zero _).symm

/-- The composition `SheafHom(L, M) ≅ SheafHom(O[0], SheafHom(L, M)) ≅ SheafHom(Tot(O[0] ⊗ L), M)`
is induced by `Tot(O[0] ⊗ L) ≅ L`. -/
theorem structureSheafHomIso_inv_comp_sheafHomTensorCurryIso' :
    (structureSheafHomIso X (sheafHomComplex X L M).obj).inv ≫
        (sheafHomTensorCurryIso X (structureSheafComplex X) L M).hom =
      homMap X (structureSheafComplexTensorLeftIso X L).hom (𝟙 M) := by
  exact HomologicalComplex.hom_ext _ _ fun n ↦ sheafOfModules_hom_ext_apply fun V s ↦
    curryFun_structureSheafHomIso_inv X L M n V.unop s

end AlgebraicGeometry.RingedSite

end
