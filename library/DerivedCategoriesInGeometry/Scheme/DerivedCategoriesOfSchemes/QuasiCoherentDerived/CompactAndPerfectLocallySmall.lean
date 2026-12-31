/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/QuasiCoherentDerived/CompactAndPerfectLocallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings,
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildePerfect
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.MoreOnAlgebra.Perfect.CompactObjectAnyModel

/-!
# Compact and perfect objects of `D_QCoh(𝒪_X)` on an affine scheme

Let `R` be a ring.  An object of `D_QCoh(𝒪_{Spec R})` is compact if and only if it is perfect in
`D(𝒪_{Spec R})`: the affine case of [Stacks, Tag 09M1], for every choice of the derived categories
of `R`-modules and of `𝒪_{Spec R}`-modules.

## Main results

* `AlgebraicGeometry.isCompactObject_iff_isPerfect_spec_of_model`: on `Spec R`, compact objects of
  `D_QCoh` are the perfect ones.

## References

* [Stacks Project, Tag 09M1](https://stacks.math.columbia.edu/tag/09M1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe w₁ w₂ u

namespace AlgebraicGeometry

variable (R : CommRingCat.{u}) [hS : HasDerivedCategory.{w₁} (Spec R).Modules]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} R)]

/-- The functor `D(R) ⥤ D_QCoh(𝒪_{Spec R})` induced by `M ↦ M̃` is additive. -/
instance derivedTilde_additive : (derivedTilde R).Additive :=
  have : (derivedTilde R ⋙ ObjectProperty.ι
      (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf))).Additive :=
    inferInstanceAs ((tilde.functor R).mapDerivedCategory).Additive
  Functor.additive_of_comp_faithful (derivedTilde R)
    (ObjectProperty.ι (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)))

/-- **Compact is perfect on an affine scheme** ([Stacks, Tag 09M1], the affine case).  An object of
`D_QCoh(𝒪_{Spec R})` is compact, for direct sums indexed by types in `Type u`, if and only if it is
perfect in `D(𝒪_{Spec R})`. -/
@[stacks 09M1 "affine case"]
theorem isCompactObject_iff_isPerfect_spec_of_model
    (K : DCAG.Duality.quasiCoherentDerivedCategory (Spec R)) :
    IsCompactObject.{u} K ↔
      @DCAG.Cohomology.PerfectComplexes.IsPerfect (Spec R).toRingedSpace hS K.obj := by
  let M := (derivedTilde R).asEquivalence.inverse.obj K
  have hKe : (derivedTilde R).obj M ≅ K := (derivedTilde R).asEquivalence.counitIso.app K
  have hKobj : (tilde.functor R).mapDerivedCategory.obj M ≅ K.obj :=
    (ObjectProperty.ι (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf))).mapIso hKe
  exact Iff.trans ⟨isCompactObject_of_iso hKe, isCompactObject_of_iso hKe.symm⟩
    ((isCompactObject_iff_isCompactObject_obj (derivedTilde R) M).symm.trans
      ((DCAG.Perfect.AnyModel.isPerfect_iff_isCompactObject_max.{u, u} M).symm.trans
        ((isPerfect_tilde_iff_of_model M).symm.trans
          ⟨fun h ↦ @DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso.{u, w₁}
              (Spec R).toRingedSpace hS _ _ hKobj h,
            fun h ↦ @DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso.{u, w₁}
              (Spec R).toRingedSpace hS _ _ hKobj.symm h⟩)))

end AlgebraicGeometry

end
