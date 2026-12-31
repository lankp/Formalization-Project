/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/AffineOverBaseDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Affineness over a base, read on an affine étale chart

A morphism from an affine algebraic space to an affine object of the site is affine. A morphism
`X ⟶ Y` of algebraic spaces is affine if its base change along a surjective étale morphism from an
affine scheme `W` to `Y` is an affine algebraic space.

## Main results

* `AlgebraicGeometry.Space.isAffineHom_of_isAffineSpace_source`: a morphism from an affine algebraic
  space to an affine object of the site is affine.
* `AlgebraicGeometry.Space.isAffineHom_of_isAffineSpace_pullback_of_etaleChart`: let `p : X ⟶ Y` be
  a morphism of algebraic spaces over `S` and `a : W ⟶ Y` a surjective étale morphism with `W` an
  affine object of the site. If `X ×_Y W` is an affine algebraic space, then `p` is affine.

## References

* [Stacks Project, Tag 0A0R](https://stacks.math.columbia.edu/tag/0A0R)
* [Stacks Project, Tag 084R](https://stacks.math.columbia.edu/tag/084R)
* [Stacks Project, Tag 07SQ](https://stacks.math.columbia.edu/tag/07SQ)
* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
* [Stacks Project, Tag 086X](https://stacks.math.columbia.edu/tag/086X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism from an affine algebraic space to an affine object of the site is affine. -/
theorem isAffineHom_of_isAffineSpace_source {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAffineSpace B S hS F) {W : BigFppfOver B S hS}
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj W)) (h : F ⟶ yoneda.obj W) :
    IsAffineHom B S hS h := by
  obtain ⟨V, hV, ⟨e⟩⟩ := hF
  have hmap : yoneda.map (yoneda.preimage (e.inv ≫ h)) = e.inv ≫ h := yoneda.map_preimage _
  have h₁ : IsAffineHom B S hS (e.inv ≫ h) := by
    rw [← hmap]
    have _ := hV
    have _ := hW
    exact isAffineHom_of_presheaf
      ((AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
        @_root_.AlgebraicGeometry.IsAffineHom.{u} _).mpr
        (_root_.AlgebraicGeometry.isAffineHom_of_isAffine _))
  simpa using isAffineHom_iso_comp (F' := F) e.hom h₁

/-- Let `p : X ⟶ Y` be a morphism of algebraic spaces over `S` and `a : W ⟶ Y` a surjective étale
morphism with `W` an affine object of the site. If `X ×_Y W` is an affine algebraic space, then `p`
is affine. -/
theorem isAffineHom_of_isAffineSpace_pullback_of_etaleChart
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (p : X ⟶ Y) {W : BigFppfOver B S hS}
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj W)) (a : yoneda.obj W ⟶ Y)
    (hsurj : IsSurjective B S hS a) (hetale : IsEtale B S hS a)
    (hpb : IsAffineSpace B S hS (pullback p a)) :
    IsAffineHom B S hS p := by
  refine ((isAffineHom_tfae_of_isAlgebraicSpace B S hS p hX hY).out 4 2).1 ?_
  exact ⟨W, a, hsurj, hetale,
    isAffineHom_of_isAffineSpace_source B S hS hpb hW (pullback.snd p a)⟩

end AlgebraicGeometry.Space

end
