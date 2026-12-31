/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionRatioNoAmple/Pullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.MorphismsOfSchemes.AmpleImmersionReduction.Basic
public import SchemeTheory.MorphismsOfSchemes.HProjective.AffineBase
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.PropertiesOfSchemes.AmpleQuasiAffinePullback.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.PropertiesOfSchemes.SectionExtensionNoAmple.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtensionNoAmple.Pullback
public import SchemeTheory.PropertiesOfSchemes.SectionRatioNoAmple.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Ample modules and quasi-affine morphisms

Let `f : X ⟶ S` be a quasi-affine morphism and `ℳ` an ample invertible module on `S`.

## Main results

* `DCAG.SectionRatioNoAmple.isAmple_modulePullback_of_isQuasiAffineHom`: `f^* ℳ` is ample.
* `DCAG.SectionRatioNoAmple.isHQuasiProjective_of_isAmple_base_of_isQuasiAffineHom`: if `f` is
  locally of finite type, then it is H-quasi-projective.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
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

/-- The source of a quasi-affine morphism to a scheme with an ample invertible module is
quasi-compact and quasi-separated. -/
theorem compactSpace_and_quasiSeparatedSpace_of_isQuasiAffineHom [IsQuasiAffineHom f]
    (hM : IsAmple S M) : CompactSpace X ∧ QuasiSeparatedSpace X := by
  have : CompactSpace S := DCAG.Ample.IsAmple.compactSpace S M hM
  have : QuasiSeparatedSpace S := DCAG.AmplePullbackPart1.quasiSeparatedSpace_of_isAmple M hM
  exact ⟨QuasiCompact.compactSpace_of_compactSpace f, quasiSeparatedSpace_of_quasiSeparated f⟩

/-- Let `f` be quasi-affine and `ℳ` ample. Every function on an open `X_s`, for a global section `s`
of a power of `f^* ℳ`, is a quotient of global sections of a power of `f^* ℳ` ([Stacks, Tag 01PW]).
-/
theorem isSectionRatio_pullbackModule_of_isAmple [IsQuasiAffineHom f] (hM : IsAmple S M) :
    DCAG.SectionExtension.IsSectionRatio X (DCAG.AmpleLocallyClosed.pullbackModule f M) := by
  obtain ⟨_, _⟩ := compactSpace_and_quasiSeparatedSpace_of_isQuasiAffineHom f M hM
  exact isSectionRatio_of_hasPointwiseNonvanishing _
    (hasPointwiseNonvanishing_pullbackModule_of_isAmple f M hM)

/-- Let `f` be quasi-affine and `ℳ` ample. For a global section `s` of a power of `f^* ℳ` and a
function `a` on `X_s`, the open `D(a)` of `X_s` is `X_t` for a global section `t` of a power of `f^*
ℳ`. -/
theorem basicOpenIsPow_pullbackModule_of_isAmple [IsQuasiAffineHom f] (hM : IsAmple S M) :
    DCAG.AmpleQuasiAffinePullback.BasicOpenIsPow X
      (DCAG.AmpleLocallyClosed.pullbackModule f M) := by
  exact DCAG.SectionExtension.basicOpenIsPow_of_isSectionRatio X _
    (isSectionRatio_pullbackModule_of_isAmple f M hM)

/-- The pullback of an ample invertible module along a quasi-affine morphism is ample ([Stacks, Tag
0892]). -/
@[stacks 0892 "part (2)", ega "II 5.1.12" "absolute case"]
theorem isAmple_modulePullback_of_isQuasiAffineHom [IsQuasiAffineHom f] (hM : IsAmple S M) :
    IsAmple X ((modulePullback f.toLRSHom.toShHom).obj M) :=
  DCAG.AmpleQuasiAffinePullback.isAmple_modulePullback_of_isQuasiAffineHom f M
    (basicOpenIsPow_pullbackModule_of_isAmple f M hM) hM

end Pullback

section HQuasiProjective

/-- A quasi-affine morphism locally of finite type to a scheme with an ample invertible module is
H-quasi-projective. -/
theorem isHQuasiProjective_of_isAmple_base_of_isQuasiAffineHom
    {X S : Scheme.{u}} (f : X ⟶ S)
    [IsQuasiAffineHom f] [LocallyOfFiniteType f] (M : S.Modules)
    [IsInvertibleModule S M] (hM : IsAmple S M) :
    IsHQuasiProjective f :=
  DCAG.QuasiProjectiveCompactification.isHQuasiProjective_of_isAmple f _
    (isAmple_modulePullback_of_isQuasiAffineHom f M hM) inferInstance

end HQuasiProjective

end DCAG.SectionRatioNoAmple
