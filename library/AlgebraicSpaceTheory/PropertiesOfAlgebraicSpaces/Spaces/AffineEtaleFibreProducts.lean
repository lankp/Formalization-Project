/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineEtaleFibreProducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Fibre products of affine étale charts

## Main results

* `AlgebraicGeometry.Space.preservesPullbacks_smallEtaleToScheme`: the fibre products of étale
  charts are those of the schemes.
* `AlgebraicGeometry.Space.isAffineChart_isClosedUnderIsomorphisms`: a chart that is isomorphic to
  an affine one is affine.
* `AlgebraicGeometry.Space.isAffineChart_isClosedUnderLimitsOfShape_walkingCospan`: a fibre product
  of affine charts over an affine chart is affine.
* `AlgebraicGeometry.Space.AffineEtale.instHasPullbacks`: the affine étale site of `F` has fibre
  products.
* `AlgebraicGeometry.Space.AffineEtale.instPreservesPullbacksToScheme`: the fibre products of affine
  étale charts are those of the schemes.
* `AlgebraicGeometry.Space.AffineEtale.etale_toScheme_map`: a morphism of affine étale charts is
  étale as a morphism of schemes.
* `AlgebraicGeometry.Space.AffineEtale.flat_toScheme_map`: a morphism of affine étale charts is flat
  as a morphism of schemes.

## References

* [Stacks Project, Tag 03EC](https://stacks.math.columbia.edu/tag/03EC)
* [Stacks Project, Tag 0H01](https://stacks.math.columbia.edu/tag/0H01)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The fibre products of étale charts are those of the schemes. -/
instance preservesPullbacks_smallEtaleToScheme :
    PreservesLimitsOfShape WalkingCospan
      (SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS) := by
  apply comp_preservesLimitsOfShape

/-- A chart that is isomorphic to an affine one is affine. -/
instance isAffineChart_isClosedUnderIsomorphisms :
    (IsAffineChart B S hS F).IsClosedUnderIsomorphisms :=
  ⟨fun {X Y} e hX ↦ by
    let H := SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS
    let _ : IsAffine (H.obj X) := hX
    exact IsAffine.of_isIso (H.map e.inv)⟩

/-- A fibre product of affine charts over an affine chart is affine. -/
instance isAffineChart_isClosedUnderLimitsOfShape_walkingCospan :
    (IsAffineChart B S hS F).IsClosedUnderLimitsOfShape WalkingCospan := by
  let H := SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS
  apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
  rintro X ⟨D, hD⟩
  let _ : IsAffine (H.obj (D.obj WalkingCospan.left)) := hD _
  let _ : IsAffine (H.obj (D.obj WalkingCospan.right)) := hD _
  let _ : IsAffine (H.obj (D.obj WalkingCospan.one)) := hD _
  have hpb : IsPullback (H.map (limit.π D WalkingCospan.left))
      (H.map (limit.π D WalkingCospan.right))
      (H.map (D.map WalkingCospan.Hom.inl))
      (H.map (D.map WalkingCospan.Hom.inr)) :=
    IsPullback.of_isLimit_cone (isLimitOfPreserves H (limit.isLimit D))
  exact IsAffine.of_isPullback hpb

namespace AffineEtale

/-- The affine étale site of `F` has fibre products. -/
instance instHasPullbacks : HasPullbacks (AffineEtale B S hS F) :=
  inferInstanceAs (HasPullbacks (IsAffineChart B S hS F).FullSubcategory)

/-- The fibre products of affine étale charts are those of the schemes. -/
instance instPreservesPullbacksToScheme :
    PreservesLimitsOfShape WalkingCospan (toScheme B S hS F) := by
  change PreservesLimitsOfShape WalkingCospan
    (inclusion B S hS F ⋙ (SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS))
  apply comp_preservesLimitsOfShape

/-- A morphism of affine étale charts is étale as a morphism of schemes. -/
theorem etale_toScheme_map {U V : AffineEtale B S hS F} (f : U ⟶ V) :
    Etale ((toScheme B S hS F).map f) :=
  etale_toScheme_toOver_map B S hS F ((inclusion B S hS F).map f)

/-- A morphism of affine étale charts is flat as a morphism of schemes. -/
theorem flat_toScheme_map {U V : AffineEtale B S hS F} (f : U ⟶ V) :
    Flat ((toScheme B S hS F).map f) :=
  (Etale.iff_flat_and_formallyUnramified.mp (etale_toScheme_map B S hS F f)).1

end AffineEtale

end AlgebraicGeometry.Space

end
