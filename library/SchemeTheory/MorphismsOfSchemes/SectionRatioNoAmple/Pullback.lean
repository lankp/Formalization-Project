/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionRatioNoAmple/Pullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionRatioNoAmple.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtensionNoAmple.Pullback
public import SchemeTheory.PropertiesOfSchemes.AmpleQuasiAffinePullback.Basic
public import SchemeTheory.MorphismsOfSchemes.HProjective.AffineBase
public import SchemeTheory.MorphismsOfSchemes.AmpleImmersionReduction.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pullback of an ample invertible module along a quasi-affine morphism

Let `f : X ⟶ S` be a quasi-affine morphism and `M` an ample invertible module on `S`. Then `X` is
quasi-compact and quasi-separated, the pullback `f^* M` satisfies the surjectivity half of
[Stacks, Tag 01PW], and `f^* M` is ample. Consequently a quasi-affine morphism locally of finite
type to a base carrying an ample invertible module is H-quasi-projective, given
[Stacks, Tag 01VS] in either of the forms
`DCAG.VeryAmplePowersUniformDegree.ImmersionTwistGapUniform` or
`DCAG.QuasiProjectiveChartRoute.ChartImmersionUniform`.

## Main results

* `DCAG.SectionRatioNoAmple.compactSpace_and_quasiSeparatedSpace_of_isQuasiAffineHom`: the
  source of a quasi-affine morphism to a base with an ample invertible module is quasi-compact and
  quasi-separated.
* `DCAG.SectionRatioNoAmple.isSectionRatio_pullbackModule_of_isAmple`: the surjectivity half of
  [Stacks, Tag 01PW] holds for `f^* M`.
* `DCAG.SectionRatioNoAmple.basicOpenIsPow_pullbackModule_of_isAmple`: every basic open of a
  nonvanishing open of a power of `f^* M` is the nonvanishing open of a global section of a power
  of `f^* M`.
* `DCAG.SectionRatioNoAmple.isAmple_modulePullback_of_isQuasiAffineHom`: the pullback of an
  ample invertible module along a quasi-affine morphism is ample.
* `DCAG.SectionRatioNoAmple.isHQuasiProjective_of_isAmple_base_of_isQuasiAffineHom` and
  `DCAG.SectionRatioNoAmple.isHQuasiProjective_of_isQuasiProjective_of_isQuasiAffineHom`: over a
  base with an ample invertible module, a quasi-affine morphism locally of finite type, or
  quasi-projective, is H-quasi-projective, given
  `DCAG.VeryAmplePowersUniformDegree.ImmersionTwistGapUniform`.

## References

* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
* [Stacks Project, Tag 087S](https://stacks.math.columbia.edu/tag/087S)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01SL](https://stacks.math.columbia.edu/tag/01SL)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open RingedSpaceModuleAdjunction
open DCAG.Ample DCAG.AmpleTheory
open DCAG.SectionExtensionNoAmple (hasPointwiseNonvanishing_pullbackModule_of_isAmple)

universe u

namespace DCAG.SectionRatioNoAmple

section Pullback

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : S.Modules) [IsInvertibleModule S M]

/-- If `f : X ⟶ S` is quasi-affine and `S` carries an ample invertible module, then `X` is
quasi-compact and quasi-separated. -/
theorem compactSpace_and_quasiSeparatedSpace_of_isQuasiAffineHom [IsQuasiAffineHom f]
    (hM : IsAmple S M) : CompactSpace X ∧ QuasiSeparatedSpace X := by
  have : CompactSpace S := DCAG.Ample.IsAmple.compactSpace S M hM
  have : QuasiSeparatedSpace S := DCAG.AmplePullbackPart1.quasiSeparatedSpace_of_isAmple M hM
  exact ⟨QuasiCompact.compactSpace_of_compactSpace f, quasiSeparatedSpace_of_quasiSeparated f⟩

/-- The surjectivity half of [Stacks, Tag 01PW] for the pullback of an ample invertible module
along a quasi-affine morphism: every function on a nonvanishing open `X_s` of a power of `f^* M` is
a ratio of two global sections of a power of `f^* M`. -/
theorem isSectionRatio_pullbackModule_of_isAmple [IsQuasiAffineHom f] (hM : IsAmple S M) :
    DCAG.SectionExtension.IsSectionRatio X (DCAG.AmpleLocallyClosed.pullbackModule f M) := by
  obtain ⟨_, _⟩ := compactSpace_and_quasiSeparatedSpace_of_isQuasiAffineHom f M hM
  exact isSectionRatio_of_hasPointwiseNonvanishing _
    (hasPointwiseNonvanishing_pullbackModule_of_isAmple f M hM)

/-- For a quasi-affine morphism `f` and an ample invertible module `M`, every basic open of a
nonvanishing open of a power of `f^* M` is the nonvanishing open of a global section of a power of
`f^* M`. -/
theorem basicOpenIsPow_pullbackModule_of_isAmple [IsQuasiAffineHom f] (hM : IsAmple S M) :
    DCAG.AmpleQuasiAffinePullback.BasicOpenIsPow X
      (DCAG.AmpleLocallyClosed.pullbackModule f M) := by
  exact DCAG.SectionExtension.basicOpenIsPow_of_isSectionRatio X _
    (isSectionRatio_pullbackModule_of_isAmple f M hM)

/-- The pullback of an ample invertible module along a quasi-affine morphism is ample. -/
@[stacks 0892 "part (2)", ega "II 5.1.12" "absolute case"]
theorem isAmple_modulePullback_of_isQuasiAffineHom [IsQuasiAffineHom f] (hM : IsAmple S M) :
    IsAmple X ((modulePullback f.toLRSHom.toShHom).obj M) :=
  DCAG.AmpleQuasiAffinePullback.isAmple_modulePullback_of_isQuasiAffineHom f M
    (basicOpenIsPow_pullbackModule_of_isAmple f M hM) hM

end Pullback

/-! ### H-quasi-projectivity of quasi-affine morphisms -/

section HQuasiProjective

/-- A quasi-affine morphism locally of finite type to a base carrying an ample invertible module
is H-quasi-projective, given [Stacks, Tag 01VS] in the form
`DCAG.VeryAmplePowersUniformDegree.ImmersionTwistGapUniform`. -/
theorem isHQuasiProjective_of_isAmple_base_of_isQuasiAffineHom
    (hgap : DCAG.VeryAmplePowersUniformDegree.ImmersionTwistGapUniform.{u})
    {X S : Scheme.{u}} (f : X ⟶ S)
    [IsQuasiAffineHom f] [LocallyOfFiniteType f] (M : S.Modules)
    [IsInvertibleModule S M] (hM : IsAmple S M) :
    DCAG.HProjective.IsHQuasiProjective f :=
  DCAG.QuasiProjectiveCompactification.isHQuasiProjective_of_isAmple f _
    (isAmple_modulePullback_of_isQuasiAffineHom f M hM) inferInstance
    ((DCAG.PowerFamilyBridge.immersionTwistGap_iff f _).mpr (hgap X S f _))

end HQuasiProjective

end DCAG.SectionRatioNoAmple

end
