/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedProjectionFormula
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaIso
public import TopicsForDerivedCategoriesInGeometry.Duality.BaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Diagonal
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Characterizations

/-!
# The transform of the structure sheaf of a section

Let `f₁ : Y₁ ⟶ Z`, `f₂ : Y₂ ⟶ Z` be morphisms of algebraic spaces and `a : Z ⟶ Y₁` a section of
`f₁`. Let `j = (a ∘ f₂, 1) : Y₂ ⟶ Y₁ ×_Z Y₂` be the base change of `a` along the first projection.
If `a` is quasi-compact and quasi-separated and `f₂` is flat, the transform with kernel `K` carries
`Ra_*𝒪_Z` to the restriction `Lj^*K`: by flat base change `Lp₁^*Ra_*𝒪_Z ≅ Rj_*𝒪_{Y₂}`, and by the
projection formula `Rp₂_*(Rj_*𝒪_{Y₂} ⊗ K) ≅ R(p₂j)_*Lj^*K = Lj^*K`. For `Z` the spectrum of a field,
`Ra_*𝒪_Z` is the skyscraper sheaf of a rational point `a` of `Y₁`, and `Lj^*K` is the restriction of
`K` to `{a} × Y₂`.

## Main definitions

* `DCAG.IntegralTransform.sectionFibre`: the morphism `j`.

## Main results

* `DCAG.IntegralTransform.nonempty_transformOver_push_section_iso`: `Φ_K(Ra_*𝒪_Z) ≅ Lj^*K`.

## References

* [Stacks Project, Tag 08IR](https://stacks.math.columbia.edu/tag/08IR)
* [Stacks Project, Tag 08IN](https://stacks.math.columbia.edu/tag/08IN)

## Tags

integral transform, skyscraper sheaf, base change
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Z Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ Z) (f₂ : Y₂ ⟶ Z) (a : Z ⟶ Y₁) (ha : a ≫ f₁ = 𝟙 Z)

/-- The morphism `j = (a ∘ f₂, 1) : Y₂ ⟶ Y₁ ×_Z Y₂`, for a section `a` of `f₁`. -/
def sectionFibre : Y₂ ⟶ pullback f₁ f₂ :=
  pullback.lift (f₂ ≫ a) (𝟙 Y₂) (by rw [Category.assoc, ha, Category.comp_id, Category.id_comp])

/-- The morphism `j = (a ∘ f₂, 1) : Y₂ ⟶ Y₁ ×_Z Y₂` attached to a section `a` of `f₁`, followed by
the first projection, is `f₂ ≫ a`. -/
@[reassoc (attr := simp)]
theorem sectionFibre_fst : sectionFibre f₁ f₂ a ha ≫ pullback.fst f₁ f₂ = f₂ ≫ a :=
  pullback.lift_fst _ _ _

/-- The morphism `j = (a ∘ f₂, 1) : Y₂ ⟶ Y₁ ×_Z Y₂` attached to a section `a` of `f₁` is a section
of the second projection. -/
@[reassoc (attr := simp)]
theorem sectionFibre_snd : sectionFibre f₁ f₂ a ha ≫ pullback.snd f₁ f₂ = 𝟙 Y₂ :=
  pullback.lift_snd _ _ _

/-- The morphism `j` is the base change of the section `a` along the first projection. -/
theorem isPullback_sectionFibre :
    IsPullback f₂ (sectionFibre f₁ f₂ a ha) a (pullback.fst f₁ f₂) := by
  refine IsPullback.of_bot ?_ (sectionFibre_fst f₁ f₂ a ha).symm
    (IsPullback.of_hasPullback f₁ f₂)
  rw [sectionFibre_snd, ha]
  exact IsPullback.of_vert_isIso ⟨by simp⟩

/-- **The transform of the structure sheaf of a section is the restriction of the kernel**:
`Φ_K(Ra_*𝒪_Z) ≅ Lj^*K` for a quasi-compact and quasi-separated section `a` of `f₁`, `f₂` flat and
`K` with quasi-coherent cohomology.
Flat base change (AxiomMath, Stacks, Tag 08IR) and the projection formula (Stacks, Tag 08IN). -/
theorem nonempty_transformOver_push_section_iso (hqc : IsQuasiCompact B S hS a.hom)
    (hqs : IsQuasiSeparated B S hS a.hom) (hfl : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : Dqc _ K) :
    Nonempty ((transformOver f₁ f₂ K).obj ((push a).obj (structureObj Z)) ≅
      (pull (sectionFibre f₁ f₂ a ha)).obj K) := by
  let j := sectionFibre f₁ f₂ a ha
  have sq := isPullback_sectionFibre f₁ f₂ a ha
  have hjqc : IsQuasiCompact B S hS j.hom := isQuasiCompact_hom_of_isPullback sq hqc
  have hjqs : IsQuasiSeparated B S hS j.hom := isQuasiSeparated_hom_of_isPullback sq hqs
  have hp : IsFlatHom (pullback.fst f₁ f₂) :=
    isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ f₂).flip hfl
  have := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS _ _ _ _ sq hqc hqs
    (Duality.torIndependent_of_isFlat a hp) (structureObj Z) (Dqc_structureObj Z)
  -- `Lp₁^*Ra_*𝒪 ≅ Rj_*𝒪`
  let e₁ : (pull (pullback.fst f₁ f₂)).obj ((push a).obj (structureObj Z)) ≅
      (push j).obj (structureObj Y₂) :=
    asIso (smallEtaleDerivedModuleBaseChangeMap B S hS a (pullback.fst f₁ f₂) j f₂ sq.w
      (structureObj Z)) ≪≫
    (push j).mapIso (smallEtaleDerivedModulePullbackUnitIso f₂)
  -- `Rj_*𝒪 ⊗ K ≅ Rj_*Lj^*K`
  have := isIso_smallEtaleProjectionFormulaMap B S hS j hjqc hjqs (structureObj Y₂)
    (Dqc_structureObj Y₂) K hK
  let e₂ : tensorObj ((push j).obj (structureObj Y₂)) K ≅ (push j).obj ((pull j).obj K) :=
    asIso (smallEtaleProjectionFormulaMap B S hS j (structureObj Y₂) K) ≪≫
      (push j).mapIso ((tensorLeftUnitor Y₂).app ((pull j).obj K))
  exact ⟨eqToIso (spanTransform_obj _ _ K _) ≪≫
    (push (pullback.snd f₁ f₂)).mapIso (((tensor _).mapIso e₁).app K ≪≫ e₂) ≪≫
    (sectionPushIso j (pullback.snd f₁ f₂) (sectionFibre_snd f₁ f₂ a ha)).app ((pull j).obj K)⟩

end DCAG.IntegralTransform
