/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RelativelyPerfectClosedFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.Relative
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.RelativeSubcategory
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleStructureSheafPerfect
public import Preliminaries.CohomologyOnSites.DerivedTensor.Existence
public import Preliminaries.CohomologyOnSites.TorAmplitude.IndependenceOfDerivedTensor
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.RelativeOverField
public import Preliminaries.CohomologyOnSites.EtaleCohomology.ConstructibleComplexes.StalkwiseFiniteTor
public import Preliminaries.SitesAndSheaves.Point.LocalizedPoint
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkBridge
public import Preliminaries.CohomologyOnSites.TorAmplitude.LocallyFiniteTorDimension
public import Preliminaries.SitesAndSheaves.QuasiCompact
public import Preliminaries.CohomologyOnSites.TorAmplitude.Stalks
public import Preliminaries.SitesAndSheaves.QuasiCompact.ModuleFilteredColimitSections
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCoveringSet
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkStructureMap
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineChartModel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingFieldSpace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAtGeometricPoint
public import SchemeTheory.MoreOnFlatness.FlatteningStratification.AffineFlatness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkCohomologyMap
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CohenMacaulay.Source
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.AssociatedShiftFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DimensionFunctionAtLocalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffineAssociatedModuleStalk
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorIndependenceEtaleLocal
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UbiquityDualizingComplexes.FlatBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorIndependenceSchemeComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.JacobsonFibre
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.TorAmplitudeHenselization
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineChartModelBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectThickening
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Ideal.Over
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsAdjunctionComp
public import Mathlib.RingTheory.Jacobson.Ideal
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.ModulesOnSites.RingedSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.DimensionSemicontinuity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.SmoothOverField
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import Preliminaries.SetTheory.Monomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LargeEnoughFields
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeDecency
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactQuasiSeparatedOverAffine
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelativeDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPointEtaleLift
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import SchemeTheory.Descent.EtaleLocal.Properties
import Preliminaries.Tags.StacksAttribute

/-!
# Relative perfectness from the closed fibre over a Jacobson pair

Let `(R, I)` be a ring with an ideal contained in its Jacobson radical, `𝒮 = Spec R`,
`𝒮₀ = Spec (R/I)`, and let `f : X ⟶ 𝒮` be a proper, flat morphism of algebraic spaces, locally
of finite presentation, with `X₀ = 𝒮₀ ×_𝒮 X`. A pseudo-coherent object `E` of `D(𝒪_X)` whose
derived restriction to `X₀` is `𝒮₀`-perfect is `𝒮`-perfect. This is Stacks 0DL5.

## References

* [Stacks Project, Lemma 76.54.5 (Tag 0DL5)](https://stacks.math.columbia.edu/tag/0DL5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Pullbacks of presheaves on `BigFppfOver B S hS`, given directly: instance search for them
times out under Lean v4.35.0. -/
local instance (priority := high) hasPullbacks_presheaf_relativelyPerfectClosedFibre :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

local instance (priority := high) hasPullback_presheaf_relativelyPerfectClosedFibre
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  (hasPullbacks_presheaf_relativelyPerfectClosedFibre B S hS).has_limit _

/-! ### An affine étale chart by the spectrum of a ring -/

/-- **An affine étale chart by a spectrum.** A quasi-compact algebraic space has a surjective
étale chart `h_{Spec A} ⟶ X` by the spectrum of a ring, as an object of the big fppf site. -/
theorem exists_specFppfOver_surjective_etale_chart (X : AlgebraicSpaces B S hS)
    (hqc : IsQuasiCompactSpace B S hS X.1) :
    ∃ (A : Type u) (_ : CommRing A) (hA : B.Contains (Spec (CommRingCat.of A)))
      (gA : B.obj hA ⟶ B.obj hS)
      (φ : (⟨yoneda.obj (specFppfOver B S hS hA gA), isAlgebraicSpace_yoneda B S hS _⟩ :
        AlgebraicSpaces B S hS) ⟶ X),
      IsEtale B S hS φ.hom ∧ Function.Surjective (pointsMap B S hS _ φ.hom) := by
  obtain ⟨U, a, hUaff, hsurj, het⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hqc
  let e := ((BigFppfOver.toScheme B S hS).obj U).isoSpec
  have hA : B.Contains (Spec (CommRingCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) :=
    lt_of_le_of_lt (Scheme.size_le_of_mono_quasiCompact e.inv) U.left.2
  let gA : B.obj hA ⟶ B.obj hS := ObjectProperty.homMk e.inv ≫ U.hom
  let eV : specFppfOver B S hS hA gA ≅ U :=
    Over.isoMk (B.inclusion.preimageIso e.symm) (B.inclusion.map_injective (by
      rw [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
      rfl))
  refine ⟨_, inferInstance, hA, gA, ObjectProperty.homMk (yoneda.map eV.hom ≫ a), ?_, ?_⟩
  · intro U' ψ hψ
    have h₁ : (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map eV.hom) :=
      (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ eV.hom).2 inferInstance
    have := isMultiplicative_presheaf_etale B S hS
    have h₂ := MorphismProperty.comp_mem _ ψ _ hψ h₁
    simpa [Category.assoc] using het U' (ψ ≫ yoneda.map eV.hom) h₂
  · have ha := (surjective_iff_surjective_pointsMap B S hS X.1 X.2 U a).1 hsurj
    intro x
    obtain ⟨y, rfl⟩ := ha x
    refine ⟨pointsMap B S hS _ (yoneda.map eV.inv) y, ?_⟩
    have h1 := pointsMap_comp_apply B S hS (yoneda.map eV.inv) (yoneda.map eV.hom ≫ a) y
    rw [← Functor.map_comp_assoc, eV.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp] at h1
    exact h1.symm

/-- The identity of a represented algebraic space is étale after every represented base change. -/
alias presheaf_etale_id_yoneda := etale_presheaf_id_yoneda

/-! ### Stacks 0DL5 -/

section Main

attribute [local instance] Algebra.TensorProduct.rightAlgebra pointTopology
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
-- `AlgebraicGeometry.Space.exists_isBoundedAboveFiniteFree_etaleModulePullback_iso` and the stalk
-- computations it feeds are stated at the standard model of `D(𝒪_X)`.
end Main

end AlgebraicGeometry.Space

end
