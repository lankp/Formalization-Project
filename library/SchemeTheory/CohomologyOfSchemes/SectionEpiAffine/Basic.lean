/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionEpiAffine/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.DerivedCategories.CartanEilenbergResolutions.Basic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.SurjectiveOnSections
public import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.DerivedCategories.RightDerivedDeltaEpi
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives
public import SchemeTheory.Schemes.QcohLimits.Basic

/-!
# Sections of an epimorphism over an affine open

* `DCAG.SectionEpiAffine.surjective_app_of_shortExact`: let `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` be a short exact
  sequence of modules on a scheme with `M₁` quasi-coherent. Over an affine open, every section of
  `M₃` is the image of a section of `M₂`.
* `DCAG.SectionEpiAffine.surjective_app_of_isAffineOpen`: an epimorphism of quasi-coherent modules
  is surjective on sections over an affine open.

## References

* [Stacks Project, Tag 01EU](https://stacks.math.columbia.edu/tag/01EU)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.SectionEpiAffine

variable (X : Scheme.{u})

/-- Let `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` be a short exact sequence of modules with `M₁` quasi-coherent. The
map from the sections of `M₂` to those of `M₃` over an affine open is an epimorphism. -/
theorem epi_secF_map_of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U) :
    Epi ((secF X.ringCatSheaf U).map S.g) :=
  have key (T : ShortComplex (SheafOfModules.{u} X.ringCatSheaf)) (hT : T.ShortExact)
      (h : IsZero (((secF X.ringCatSheaf U).rightDerived 1).obj T.X₁)) :
      Epi ((secF X.ringCatSheaf U).map T.g) :=
    DCAG.Cohomology.RightDerivedDelta.epi_map_g_of_isZero_rightDerived_one hT _ h
  key S hS (DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X S.X₁ U hU 1 one_pos)

/-- Let `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` be a short exact sequence of modules with `M₁` quasi-coherent. Over
an affine open, every section of `M₃` is the image of a section of `M₂`. -/
theorem surjective_app_of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (S.g.val.app (op U)) :=
  (AddCommGrpCat.epi_iff_surjective _).1 (epi_secF_map_of_shortExact X hS U hU)

/-- An epimorphism of quasi-coherent modules is surjective on sections over an affine open. -/
theorem surjective_app_of_isAffineOpen {M N : X.Modules} (ψ : M ⟶ N)
    [M.IsQuasicoherent] [N.IsQuasicoherent] [Epi ψ] (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (ψ.val.app (op U)) :=
  have : (kernel ψ).IsQuasicoherent := DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel ψ
  surjective_app_of_shortExact X (S := .mk (kernel.ι ψ) ψ (kernel.condition ψ))
    { exact := ShortComplex.exact_kernel ψ } U hU

end DCAG.SectionEpiAffine

end
