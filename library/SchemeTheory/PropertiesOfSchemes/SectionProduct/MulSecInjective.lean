/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionProduct/MulSecInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.MonoidalUnitBridge
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.MulSecFormula

/-!
# Multiplication by a nonvanishing global section is injective on sections

## Main results

* `DCAG.SectionProduct.eq_zero_of_tensorSection_eq_zero`: let `σ` be a global section of an
  invertible module `M`. Multiplication by `σ`, `Γ(F, U) → Γ(F ⊗ M, U)`, is injective for every open
  `U` on which `σ` vanishes nowhere.
* `DCAG.SectionProduct.isInvertible_stacks`: the two definitions of an invertible module agree.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open DCAG.SheafOfModules.TensorStalkRingedSpace
open DCAG.SheafOfModules.TensorSheafification
open DCAG.NonvanishingSpelling
open DCAG.SectionTensorFormula (tensorSection)

universe u

namespace DCAG.SectionProduct

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {X : Scheme.{u}}

/-- An invertible module in the sense of `DCAG.Ample.IsInvertibleModule` is invertible in the sense
of `DCAG.SheafOfModules.IsInvertible`. -/
theorem isInvertible_stacks (M : X.Modules) [DCAG.Ample.IsInvertibleModule X M] :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property M := by
  obtain ⟨F, hF, ⟨u⟩⟩ :=
    (‹DCAG.Ample.IsInvertibleModule X M› :
      DCAG.SheafOfModules.IsInvertible X.presheaf
        (structureSheafRing X.toRingedSpace).property M).exists_tensorFunctor
  exact ⟨F, hF, ⟨{ ι := u.ι, bijective := u.bijective }⟩⟩

/-- An invertible module `M` has a module `N` such that the tensor product sheaf of `M` and `N` is
isomorphic to the structure sheaf. -/
theorem exists_tensorSheaf_iso_unit (M : X.Modules) [DCAG.Ample.IsInvertibleModule X M] :
    ∃ N : X.Modules, Nonempty (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.presheaf, X.IsSheaf⟩).obj M).obj N ≅
      _root_.SheafOfModules.unit (structureSheafRing X.toRingedSpace)) :=
  have := isInvertible_stacks M
  (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit
    (O := X.presheaf) (hO := (structureSheafRing X.toRingedSpace).property) M).mp ‹_›

/-- The unit of sheafification at the structure sheaf, followed by the isomorphism from the monoidal
unit to it, is the identity. -/
theorem toSheafify_comp_unitIso_hom_val (X : Scheme.{u}) :
    toSheafify X.presheaf (hStruct X)
          (_root_.SheafOfModules.unit X.ringCatSheaf).val ≫
        (_root_.AlgebraicGeometry.SheafOfModules.unitIso X.presheaf (hStruct X)).hom.val =
      𝟙 (_root_.SheafOfModules.unit X.ringCatSheaf).val :=
  (sheafifyAdjunction X.presheaf (hStruct X)).right_triangle_components
    (_root_.SheafOfModules.unit X.ringCatSheaf)

/-- The morphism from the monoidal unit given by a global section `s` sends the section `1` over `U`
to the value of `s` over `U`. -/
theorem app_monoidalUnitSection_ofUnitHom (M : X.Modules) (s : M.sections) (U : X.Opens) :
    (ofUnitHom (M.unitHomEquiv.symm s)).app U (monoidalUnitSection X U) = s.eval (op U) :=
  have h1 : (ofUnitHom (M.unitHomEquiv.symm s)).app U (monoidalUnitSection X U) =
      (M.unitHomEquiv.symm s).val.app (op U)
        ((toSheafify X.presheaf (hStruct X)
              (_root_.SheafOfModules.unit X.ringCatSheaf).val ≫
            (_root_.AlgebraicGeometry.SheafOfModules.unitIso X.presheaf
              (hStruct X)).hom.val).app (op U) (1 : Γ(X, U))) := rfl
  have h2 := congrArg
    (fun α : (_root_.SheafOfModules.unit X.ringCatSheaf).val ⟶
        (_root_.SheafOfModules.unit X.ringCatSheaf).val ↦
      (M.unitHomEquiv.symm s).val.app (op U) (α.app (op U) (1 : Γ(X, U))))
    (toSheafify_comp_unitIso_hom_val X)
  have h3 : (M.unitHomEquiv.symm s).val.app (op U) (1 : Γ(X, U)) = s.eval (op U) :=
    congrArg (fun r : M.sections ↦ r.eval (op U)) (M.unitHomEquiv.apply_symm_apply s)
  h1.trans (h2.trans h3)

/-- Multiplication of `m` by a global section `s` is the product of `m` and the value of `s` over
`U`. -/
theorem mulSec_ofUnitHom_eq_tensorSection (F M : X.Modules) (s : M.sections) {U : X.Opens}
    (m : Γ(F, U)) :
    DCAG.TensorSectionNonvanishing.mulSec F (ofUnitHom (M.unitHomEquiv.symm s)) m =
      tensorSection F M m (s.eval (op U)) :=
  (mulSec_eq_tensorSection F M (ofUnitHom (M.unitHomEquiv.symm s)) m).trans
    (congrArg (fun n : Γ(M, U) ↦ tensorSection F M m n)
      (app_monoidalUnitSection_ofUnitHom M s U))

/-- A section of a module all of whose germs vanish is zero. -/
theorem eq_zero_of_germ_eq_zero (F : X.Modules) {U : X.Opens} (t : Γ(F, U))
    (h : ∀ y, ∀ hy : y ∈ U, (F.presheaf.germ U y hy).hom t = 0) : t = 0 :=
  TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u}) ⟨F.val.presheaf, F.isSheaf⟩ U t 0
    fun y hy ↦ (h y hy).trans (map_zero (F.presheaf.germ U y hy).hom).symm

/-- Let `σ` be a global section of an invertible module `M` that vanishes nowhere on `U`. A section
`t` of `F` over `U` is zero if its product with `σ` is zero. -/
theorem eq_zero_of_tensorSection_eq_zero (F M : X.Modules)
    [DCAG.Ample.IsInvertibleModule X M] (σ : Γ(M, ⊤)) {U : X.Opens}
    (hU : ∀ y ∈ U, y ∈ DCAG.Ample.nonvanishingLocus M σ) {t : Γ(F, U)}
    (ht : tensorSection F M t (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op σ) = 0) :
    t = 0 := by
  obtain ⟨N, ⟨ψ⟩⟩ := exists_tensorSheaf_iso_unit M
  have hW : ∀ y ∈ U, y ∈ DCAG.SheafOfModules.nonvanishingLocus (X := X.toRingedSpace) M
      ((sectionsEquiv X M).symm σ) :=
    fun y hy ↦ (stalkNonvanishingLocus_symm_eq X M σ).ge (hU y hy)
  have hzero : (DCAG.TensorSectionNonvanishing.mulRight F
      (ofUnitHom (M.unitHomEquiv.symm ((sectionsEquiv X M).symm σ)))).app U t = 0 :=
    (mulSec_ofUnitHom_eq_tensorSection F M ((sectionsEquiv X M).symm σ) t).trans ht
  refine eq_zero_of_germ_eq_zero F t fun y hy ↦ ?_
  refine (bijective_mapFun_mulRight_unitHomEquiv_symm F M N ψ
    ((sectionsEquiv X M).symm σ) hy hW).1 ?_
  rw [DCAG.ModuleStalk.mapFun_germ, hzero, map_zero]
  exact (map_zero (DCAG.ModuleStalk.map (DCAG.TensorSectionNonvanishing.mulRight F
    (ofUnitHom (M.unitHomEquiv.symm ((sectionsEquiv X M).symm σ)))) y)).symm

end DCAG.SectionProduct
