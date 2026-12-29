/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteSurjectiveAffineSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.RightDerivedDelta
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageCartesian
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageHigherRank
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageInduction
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentHomColimitChartTransport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSectionApproximation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PointsAndCoverings.ChangeOfBaseScheme
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.RightExactGlobalSectionsSeparated
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallEtaleRelocalize
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartSeparatedFinitePoints
public import SchemeTheory.CohomologyOfSchemes.AmpleH1Vanishing.SectionsEpi
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyCollapse
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageSectionsOverChart
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitSituation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeTfae
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsRightExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.PointsOfFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SeparatedAffineBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCoveringSet
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SpecGlobalFunctions
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ZariskiMainTheoremQuasiFinite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentAbelian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FinitePreimageStructureSheaf
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentIrreducibleIdealInjection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforwardExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPointsInjective
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageFiltration
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentFiniteProduct
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentIntersectionPushforward
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSchemeTheoreticSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GenericTrivialization
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealCoproductGenericIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealSupportIrreducible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentIdealMeet
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchemeTheoreticSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealProductPowers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineBaseChangeChart
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPushforwardAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangePasting
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage
public import Preliminaries.ModulesOnSites.IdealSubsheafLocal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.IdealSheafDataFromCartesian
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineOverlaps
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import Preliminaries.CommutativeAlgebra.Descent.FaithfullyFlatModules
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleSectionsInjective
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperRepresentableDirectImageCoherence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardExactSequence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.SubmoduleKer

/-!
# A Noetherian algebraic space with a finite surjection from an affine scheme is affine

Stacks 07VP: let `f : Y ⟶ X` be a finite surjective morphism of algebraic spaces over a scheme
`S`, with `Y` affine and `X` Noetherian.  Then `X` is affine.

## Main results

* `AlgebraicGeometry.Space.isZero_rightDerived_globalSectionsFunctor_of_isAffineSpace`: the
  higher cohomology of a quasi-coherent module on an affine algebraic space vanishes.

## Implementation notes

The source applies Stacks 07UT, whose hypothesis (1) — closure under extensions — is all that
`H¹(X, −) = 0` satisfies.  Here the same argument is run through Stacks 07US with the filtration
of Stacks 07UR and the Noetherian induction
`AlgebraicGeometry.Space.forall_property_idealPushforward_of_step`; at a reduced irreducible `Z`
the comparison of `ℐ` with `𝒢 = f'_*𝒪_{Z'}` is made through a generic trivialization
`ψ : 𝒥^{⊕ r} ⟶ 𝒢` with `𝒥 ⊆ ℐ`, whose cokernel is killed by some `𝒥ᵏ` (Stacks 07UK), so that
`𝒥ᵏ𝒢 = f'_*(f'⁻¹𝒥ᵏ · 𝒪_{Z'})` (Stacks 0GF8) lies in the image of `ψ`.  This replaces the
extension of an inverse by Stacks 07UM and the Artin–Rees step of the source.

The structure sheaf appears in two spellings, `AlgebraicGeometry.Space.structureRingSheaf` and
`AlgebraicGeometry.Space.smallEtaleRingSheaf`, which are definitionally but not reducibly equal;
the statements about inverse-image ideals and base change of charts are in the second spelling,
as Stacks 0GF8 is, and the others in the first.

## References

* [Stacks Project, Tag 07VP](https://stacks.math.columbia.edu/tag/07VP)
* [Stacks Project, Tag 07UT](https://stacks.math.columbia.edu/tag/07UT)
* [Stacks Project, Tag 0GF7](https://stacks.math.columbia.edu/tag/0GF7)
* [Stacks Project, Tag 0GF8](https://stacks.math.columbia.edu/tag/0GF8)
* [Stacks Project, Tag 0D2U](https://stacks.math.columbia.edu/tag/0D2U)
* [Stacks Project, Tag 0D2V](https://stacks.math.columbia.edu/tag/0D2V)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.Cohomology.SiteModules

universe w v₁ u₁ u

namespace DCAG.Sites

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {O : Sheaf J CommRingCat.{u}}

/-- A sheaf of ideals lies in its product with the structure sheaf: a section `a` is `a · 1`. -/
theorem le_idealSmul_top (I : IdealSubsheaf O) :
    I ≤ idealSmul I (⊤ : (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
        O)).Submodule) := by
  intro Z a ha
  have h := smul_mem_idealSmul (N := (⊤ : (SheafOfModules.unit
    (DCAG.SheafOfModules.Tensor.ringSheaf O)).Submodule)) I ha
    (m := (1 : (DCAG.SheafOfModules.Tensor.ringSheaf O).obj.obj Z))
    (by rw [DCAG.SheafOfModules.toSubmodule_top]; trivial)
  convert h using 1
  exact (mul_one (show (DCAG.SheafOfModules.Tensor.ringSheaf O).obj.obj Z from a)).symm

/-- The product of a sheaf of ideals with the structure sheaf is the sheaf of ideals. -/
theorem idealSmul_top_eq (I : IdealSubsheaf O) :
    idealSmul I (⊤ : (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf O)).Submodule) =
        I :=
  le_antisymm (idealSmul_le_left I ⊤) (le_idealSmul_top I)

end DCAG.Sites

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Cohomology on affine algebraic spaces and along affine morphisms -/

section Cohomology

attribute [local instance 5000] SheafOfModules.instAbelian

/-- Zero objects transfer along an isomorphism of their images under faithful zero-preserving
functors to `AddCommGrpCat`. -/
private theorem isZero_of_isZero_of_iso_forget₂ {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] (G₁ : C₁ ⥤ AddCommGrpCat.{u + 1})
    (G₂ : C₂ ⥤ AddCommGrpCat.{u + 1}) [G₁.PreservesZeroMorphisms] [G₂.Faithful]
    [G₂.PreservesZeroMorphisms] {A : C₁} {B : C₂} (e : G₁.obj A ≅ G₂.obj B) (h : IsZero A) :
    IsZero B :=
  isZero_of_faithful G₂ ((Functor.map_isZero G₁ h).of_iso e.symm)

/-- **The higher cohomology of a quasi-coherent module on an affine algebraic space vanishes.**
The space is isomorphic to the algebraic space of an affine scheme of the site, the isomorphism
is an affine morphism, so Stacks 0D2U moves the cohomology to that scheme, where it vanishes. -/
theorem isZero_rightDerived_globalSectionsFunctor_of_isAffineSpace (X : AlgebraicSpaces B S hS)
    (hX : IsAffineSpace B S hS X.1) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) (i : ℕ) (hi : 0 < i) :
    have := enoughInjectives_modules B S hS X.1 X.2
    IsZero (((globalSectionsFunctor.{u + 1, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived i).obj F) := by
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  obtain ⟨V, hV, ⟨e⟩⟩ := hX
  let f : X ⟶ _root_.AlgebraicGeometry.schemeSpace V := ObjectProperty.homMk e.hom
  have hf : IsAffineHom B S hS f.hom := isAffineHom_of_isIso e.hom
  have := hasInjectiveResolutions_modules B S hS (_root_.AlgebraicGeometry.schemeSpace V).1
    (_root_.AlgebraicGeometry.schemeSpace V).2
  exact isZero_of_isZero_of_iso_forget₂ (forget₂ _ AddCommGrpCat.{u + 1})
    (forget₂ _ AddCommGrpCat.{u + 1}) (cohomologyIsoOfIsAffineHom B S hS f hf F hF i).symm
    (isZero_rightDerived_globalSectionsFunctor_of_isAffine B S hS V hV _
      (isQuasicoherentOnSite_modulePushforward_of_isAffineHom' f hf hF) i hi)

end Cohomology

/-! ### The step of the Noetherian induction -/

section Step

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
end Step

end AlgebraicGeometry.Space
