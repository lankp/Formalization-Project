/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HProjective/QuasiProjectiveOfHQuasiProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Assembly
public import SchemeTheory.ConstructionsOfSchemes.TwistInvertibleOverBase.Basic
public import SchemeTheory.MorphismsOfSchemes.HProjective.AffineBase
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.HProjective
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleAffineBase.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.Immersion
public import SchemeTheory.MorphismsOfSchemes.StalkwiseGeneration.Ample
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers

/-!
# H-quasi-projective morphisms are quasi-projective

## Main results

* `DCAG.HProjective.isRelativelyAmple_projectiveSpaceTwistingSheaf`: the module `𝒪(1)` on `ℙⁿ_S` is
  ample relative to `S`.
* `AlgebraicGeometry.isQuasiProjective_of_isHQuasiProjective`: an H-quasi-projective morphism is
  quasi-projective.

## References

* [Stacks Project, Tag 01VH](https://stacks.math.columbia.edu/tag/01VH)
* [Stacks Project, Tag 01VY](https://stacks.math.columbia.edu/tag/01VY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Ample DCAG.AmpleProjectiveImmersion

universe u

namespace DCAG.HProjective

/-- For an affine open `V` of `S`, the morphism from the preimage of `V` in `ℙⁿ_S` to `ℙⁿ_ℤ` is
affine. -/
theorem isAffineHom_preimage_ι_comp_toIntegralAtUniverse (n : ℕ) {S : Scheme.{u}}
    (V : S.Opens) (hV : IsAffineOpen V) :
    IsAffineHom (((projectiveSpaceOver n S ↘ S) ⁻¹ᵁ V).ι ≫
      projectiveSpaceOver.toIntegralAtUniverse n S) := by
  have : IsAffine V.toScheme := hV
  have hbase : IsPullback (projectiveSpaceOver n S ↘ S)
      (projectiveSpaceOver.toIntegralAtUniverse n S) (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n)) := IsPullback.of_hasPullback _ _
  have hterm : IsAffineHom (V.ι ≫ terminal.from S) := by
    rw [show V.ι ≫ terminal.from S = terminal.from V.toScheme from terminal.hom_ext _ _]
    infer_instance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    ((isPullback_morphismRestrict (projectiveSpaceOver n S ↘ S) V).paste_vert hbase) hterm

/-- The module `𝒪(1)` is ample on the preimage in `ℙⁿ_S` of an affine open of `S`. -/
theorem isAmple_preimage_projectiveSpaceTwistingSheaf (n : ℕ) {S : Scheme.{u}}
    (V : S.Opens) (hV : IsAffineOpen V) :
    IsAmple ((projectiveSpaceOver n S ↘ S) ⁻¹ᵁ V).toScheme
      ((modulePullback ((projectiveSpaceOver n S ↘ S) ⁻¹ᵁ V).ι.toLRSHom.toShHom).obj
        (projectiveSpaceTwistingSheaf n S)) := by
  have := isAffineHom_preimage_ι_comp_toIntegralAtUniverse n V hV
  refine (DCAG.RelativeVeryAmple.isAmple_congr _ _
    (hN := DCAG.InvertiblePullback.isInvertibleModule_pullback
      ((projectiveSpaceOver n S ↘ S) ⁻¹ᵁ V).ι (projectiveSpaceTwistingSheaf n S))
    (hN' := DCAG.InvertiblePullback.isInvertibleModule_pullback
      (((projectiveSpaceOver n S ↘ S) ⁻¹ᵁ V).ι ≫
        projectiveSpaceOver.toIntegralAtUniverse n S) (twistingSheafAtUniverse.{u} n))
    (DCAG.RelativeVeryAmple.modulePullbackPairIso
      ((projectiveSpaceOver n S ↘ S) ⁻¹ᵁ V).ι
      (projectiveSpaceOver.toIntegralAtUniverse n S) (twistingSheafAtUniverse.{u} n))).mpr
    (DCAG.AmplePullback.isAmple_modulePullback_of_isAffineHom _ _
      (DCAG.ProjectiveSpace.isAmple_twistingSheaf_one (ULift.{u} ℤ) n))

/-- The module `𝒪(1)` on `ℙⁿ_S` is ample relative to `S`. -/
@[sga "6 VIII 3.1" "special case"]
theorem isRelativelyAmple_projectiveSpaceTwistingSheaf (n : ℕ) (S : Scheme.{u}) :
    DCAG.RelativeAmple.IsRelativelyAmple (projectiveSpaceOver n S ↘ S)
      (projectiveSpaceTwistingSheaf n S) := by
  have := isProper_projectiveSpaceOver n S
  exact ⟨inferInstance, isAmple_preimage_projectiveSpaceTwistingSheaf n⟩

end DCAG.HProjective

namespace AlgebraicGeometry

/-- An H-quasi-projective morphism is quasi-projective ([Stacks, Tag 01VY]). -/
@[stacks 01VY]
theorem isQuasiProjective_of_isHQuasiProjective {X S : Scheme.{u}} (f : X ⟶ S)
    (hf : IsHQuasiProjective f) : IsQuasiProjective f := by
  obtain ⟨n, i, hi, hqc, hif⟩ := hf
  have := isProper_projectiveSpaceOver n S
  have hft : LocallyOfFiniteType f := by rw [← hif]; infer_instance
  have hqcf : QuasiCompact f := by rw [← hif]; infer_instance
  exact ⟨⟨hft, hqcf⟩, (Scheme.Modules.pullback i).obj (projectiveSpaceTwistingSheaf n S),
    inferInstance, DCAG.RelativeVeryAmple.isRelativelyAmple_of_hasRelativeTwistImmersion f _ hqcf
      ⟨projectiveSpaceOver n S, projectiveSpaceOver n S ↘ S, projectiveSpaceTwistingSheaf n S,
        inferInstance, i, hi, hif,
        DCAG.HProjective.isRelativelyAmple_projectiveSpaceTwistingSheaf n S, ⟨Iso.refl _⟩⟩⟩

end AlgebraicGeometry
