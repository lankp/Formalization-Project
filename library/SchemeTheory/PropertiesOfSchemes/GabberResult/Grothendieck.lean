/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/GabberResult/Grothendieck.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import SchemeTheory.PropertiesOfSchemes.GabberResult.Abelian

/-!
# Filtered colimits of quasi-coherent modules

## Main results

* `AlgebraicGeometry.quasicoherent_hasFilteredColimitsOfSize`: quasi-coherent modules on a scheme
  have filtered colimits.
* `AlgebraicGeometry.quasicoherent_hasExactFilteredColimitsOfShape`: these are exact.
* `AlgebraicGeometry.quasicoherentModules_isGrothendieckAbelian_of_hasSeparator`: if the category of
  quasi-coherent modules on a scheme has a separator, then it is a Grothendieck abelian category.

## References

* [Stacks Project, Tag 077P](https://stacks.math.columbia.edu/tag/077P)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry Scheme.Modules

namespace AlgebraicGeometry

/-- Quasi-coherent modules on a scheme have filtered colimits. -/
lemma quasicoherent_hasFilteredColimitsOfSize (X : Scheme.{u}) :
    HasFilteredColimitsOfSize.{u, u}
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory :=
  ⟨fun J _ _ ↦ by
    have : (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsClosedUnderColimitsOfShape J :=
      DCAG.AlgebraicGeometry.QuasicoherentColimits.isClosedUnderColimitsOfShape X
    exact Limits.hasColimitsOfShape_of_closedUnderColimits J _⟩

/-- Filtered colimits of quasi-coherent modules on a scheme are exact. -/
lemma quasicoherent_hasExactFilteredColimitsOfShape (X : Scheme.{u})
    (J : Type u) [Category.{u, u} J] [IsFiltered J]
    [HasColimitsOfShape J (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory] :
    HasExactColimitsOfShape J
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory := by
  let P : ObjectProperty (SheafOfModules X.ringCatSheaf) :=
    SheafOfModules.isQuasicoherent X.ringCatSheaf
  have : Abelian P.FullSubcategory := instAbelianQuasicoherentModules X
  let U : SheafOfModules X.ringCatSheaf := SheafOfModules.unit X.ringCatSheaf
  have hU : U.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X
  have : P.IsClosedUnderKernels := ⟨by
    rintro _ ⟨f, k, hk, ⟨hX, hY⟩⟩
    exact P.prop_of_iso (IsLimit.conePointUniqueUpToIso (kernelIsKernel f) hk)
      (@DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel X _ _ f hX hY)⟩
  have : P.ContainsZero :=
    ⟨⟨kernel (𝟙 U), isZero_kernel_of_mono (𝟙 U), P.prop_kernel (𝟙 U) hU hU⟩⟩
  have : P.IsClosedUnderBinaryProducts := isClosedUnderBinaryProducts_isQuasicoherent X
  have : P.IsClosedUnderFiniteProducts :=
    ObjectProperty.IsClosedUnderFiniteProducts.mk'
  have : PreservesFiniteLimits P.ι := by
    have : HasBinaryBiproducts P.FullSubcategory :=
      HasBinaryBiproducts.of_hasBinaryProducts
    have := P.preservesKernels_ι
    exact P.ι.preservesFiniteLimits_of_preservesKernels
  have : P.IsClosedUnderColimitsOfShape J :=
    DCAG.AlgebraicGeometry.QuasicoherentColimits.isClosedUnderColimitsOfShape X
  have : CreatesColimitsOfShape J P.ι :=
    Limits.createsColimitsOfShapeFullSubcategoryInclusion J P
  have : PreservesColimitsOfShape J P.ι :=
    preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape P.ι
  exact HasExactColimitsOfShape.domain_of_functor J P.ι

/-- If the category of quasi-coherent modules on a scheme has a separator, then it is a Grothendieck
abelian category. -/
lemma quasicoherentModules_isGrothendieckAbelian_of_hasSeparator (X : Scheme.{u})
    [HasSeparator (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory] :
    IsGrothendieckAbelian.{u}
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory where
  hasFilteredColimitsOfSize := quasicoherent_hasFilteredColimitsOfSize X
  ab5OfSize :=
    haveI := quasicoherent_hasFilteredColimitsOfSize X
    ⟨fun J _ _ ↦ quasicoherent_hasExactFilteredColimitsOfShape X J⟩

end AlgebraicGeometry
