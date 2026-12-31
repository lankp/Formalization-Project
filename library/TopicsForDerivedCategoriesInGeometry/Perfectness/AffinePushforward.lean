/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.ChartDerivedSectionsPushforward
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Affine
public import TopicsForDerivedCategoriesInGeometry.Perfectness.AffineModules

/-!
# Direct images along morphisms of affine spaces

For a morphism `Spec A ⟶ Spec R` the derived direct image of the complex associated with a complex
of `A`-modules is associated with the same complex, read over `R`.

## Main results

* `DCAG.Perfectness.nonempty_push_representedAffineDerivedAssociated_iso`.

## References

* [Stacks Project, Tag 08FA](https://stacks.math.columbia.edu/tag/08FA)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Perfectness

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {V T : BigFppfOver B S hS}
  [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]

/-- **Direct image along a morphism of affine spaces is restriction of scalars**: for `g : V ⟶ T`
with `V = Spec A` and `T = Spec R`, and a complex `K` of `A`-modules, `Rg_*` of the object of
`D(𝒪_V)` associated with `K` is the object of `D(𝒪_T)` associated with `K`, read as a complex of
`R`-modules. -/
theorem nonempty_push_representedAffineDerivedAssociated_iso (g : V ⟶ T)
    (hg : Space.IsAffineHom B S hS (representedSpaceMap B S hS g).hom)
    (K : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj V, ⊤))) :
    Nonempty ((push (representedSpaceMap B S hS g)).obj
        ((representedAffineDerivedAssociated B S hS V).obj K) ≅
      (representedAffineDerivedAssociated B S hS T).obj
        (((ModuleCat.restrictScalars
          (representedAffineCommRingCatHom B S hS g).hom).mapDerivedCategory).obj K)) := by
  let E := (representedAffineDerivedAssociated B S hS V).obj K
  have hE : Dqc _ ((push (representedSpaceMap B S hS g)).obj E) := dqc_push_of_isAffineHom _ hg
    (qcohDerived_representedAffineDerivedAssociated_obj B S hS V K)
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS T _ hE
  have := isIso_representedAffineDerivedAdjunction_unit B S hS V
  exact ⟨(asIso ((representedAffineDerivedAdjunction B S hS T).counit.app _)).symm ≪≫
    (representedAffineDerivedAssociated B S hS T).mapIso
      (((representedAffineDerivedSectionsRestrictIso g _ rfl).app E).symm ≪≫
        ((ModuleCat.restrictScalars
          (representedAffineCommRingCatHom B S hS g).hom).mapDerivedCategory).mapIso
            (asIso ((representedAffineDerivedAdjunction B S hS V).unit.app K)).symm)⟩

end DCAG.Perfectness
