/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/DiagonalFibreDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; names, texts,
proofs.
-/
module

public import Preliminaries.SheavesOfModules.PicardGroup.PullbackHom
public import SchemeTheory.Divisors.DivisorPicardClass
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
import Preliminaries.Tags.EgaSgaAttribute
import SchemeTheory.Divisors.IdealSheafPullbackComap
import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated

/-!
# The divisor of a section of a smooth relative curve

Let $X \to S$ be separated and smooth of relative dimension one. A section of $X \to S$ and the
diagonal of $X \times_S X$ are closed immersions whose images are effective Cartier divisors.

## Main results

* `AlgebraicGeometry.isEffectiveCartierDivisor_ker_section`: the image of a section of a separated
  smooth relative curve is an effective Cartier divisor.
* `AlgebraicGeometry.isEffectiveCartierDivisor_ker_diagonal`: the diagonal of a separated smooth
  relative curve is an effective Cartier divisor.
* `DCAG.Divisors.pullbackPicardClass_negativeTwist'`: the ideal sheaf of an effective Cartier
  divisor pulls back to the ideal sheaf of its inverse image, on Picard classes.

## References

* [Stacks Project, Tag 0B9D](https://stacks.math.columbia.edu/tag/0B9D)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Divisors

universe u

namespace AlgebraicGeometry

variable {S X : Scheme.{u}} {f : X ⟶ S}

/-- The image of a section of a separated morphism smooth of relative dimension one is a relative
effective Cartier divisor. -/
theorem isRelativeEffectiveCartierDivisor_ker_section [IsSeparated f]
    [SmoothOfRelativeDimension 1 f] (t : S ⟶ X) (ht : t ≫ f = 𝟙 S) :
    IsRelativeEffectiveCartierDivisor f t.ker := by
  have : IsClosedImmersion t :=
    DCAG.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_of_section f t ht
  have : IsIso (t.toImage ≫ t.imageι ≫ f) := by
    rw [Scheme.Hom.toImage_imageι_assoc, ht]
    infer_instance
  have : IsIso (t.ker.subschemeι ≫ f) := IsIso.of_isIso_comp_left t.toImage (t.imageι ≫ f)
  have : DCAG.Morphisms.IsFiniteLocallyFree (t.ker.subschemeι ≫ f) :=
    (DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).2
      ⟨inferInstance, inferInstance, inferInstance⟩
  exact isRelativeEffectiveCartierDivisor_of_isFiniteLocallyFree f _

/-- The image of a section of a separated morphism smooth of relative dimension one is an effective
Cartier divisor. -/
@[sga "4 XVII 6.3.8" "partial"]
theorem isEffectiveCartierDivisor_ker_section [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (t : S ⟶ X) (ht : t ≫ f = 𝟙 S) : IsEffectiveCartierDivisor t.ker :=
  (isRelativeEffectiveCartierDivisor_ker_section t ht).1

variable (f) in
/-- The diagonal of a separated morphism smooth of relative dimension one is an effective Cartier
divisor. -/
theorem isEffectiveCartierDivisor_ker_diagonal [IsSeparated f] [SmoothOfRelativeDimension 1 f] :
    IsEffectiveCartierDivisor (pullback.diagonal f).ker :=
  have : SmoothOfRelativeDimension 1 (pullback.snd f f) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback f f) inferInstance
  isEffectiveCartierDivisor_ker_section (f := pullback.snd f f) _ (pullback.diagonal_snd f)

end AlgebraicGeometry

namespace DCAG.Divisors

open _root_.AlgebraicGeometry

/-- The ideal sheaf `𝒪(-D)` of an effective Cartier divisor is an invertible module. -/
theorem isInvertible_negativeTwist' {Y : Scheme.{u}} (D : Y.IdealSheafData)
    (hD : IsEffectiveCartierDivisor D) :
    DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf (negativeTwist' D) :=
  have := hD
  isInvertible_negativeTwist_picard D

/-- Let `D` be an effective Cartier divisor on `Y` and `h : Z ⟶ Y` a morphism such that the inverse
image `E` of `D` is an effective Cartier divisor. Then `h^*𝒪(-D)` and `𝒪(-E)` have the same class in
the Picard group of `Z`. -/
theorem pullbackPicardClass_negativeTwist' {Y Z : Scheme.{u}} (h : Z ⟶ Y) (D : Y.IdealSheafData)
    (E : Z.IdealSheafData) (hDE : D.comap h = E) (hD : IsEffectiveCartierDivisor D)
    (hE : IsEffectiveCartierDivisor E) :
    DCAG.SheafOfModules.pullbackPicardClass h (negativeTwist' D)
        (isInvertible_negativeTwist' D hD) =
      Z.picardClass (negativeTwist' E) (isInvertible_negativeTwist' E hE) := by
  subst hDE
  exact (Z.picardClass_eq_iff _ _ _ _).mpr ⟨pullbackIdealSheafComapIso h D hE⟩

end DCAG.Divisors

end
