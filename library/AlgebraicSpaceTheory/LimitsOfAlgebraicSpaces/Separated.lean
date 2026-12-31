/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/Separated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.Perfect.Limits
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Separated algebraic spaces and étale charts

An algebraic space `F` over `S` with a surjective étale chart `U ⟶ F` is separated over `S` if and
only if `U ×_F U ⟶ U ×_S U` is a closed immersion.

## Main results

* `AlgebraicGeometry.Space.isSeparated_of_isAffineHom`: an affine morphism is separated.
* `AlgebraicGeometry.Space.isClosedImmersion_kernelPairToProd_of_isSeparatedOver` and
  `AlgebraicGeometry.Space.isSeparatedOver_of_isClosedImmersion_kernelPairToProd`: the two
  implications.

## References

* [Stacks Project, Tag 02X5](https://stacks.math.columbia.edu/tag/02X5)
* [Stacks Project, Tag 03BS](https://stacks.math.columbia.edu/tag/03BS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An affine morphism of algebraic spaces is separated. -/
theorem isSeparated_of_isAffineHom {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsAffineHom B S hS f) : IsSeparated B S hS f := by
  obtain ⟨hrep, haff⟩ :=
    ((isAffineHom_tfae_of_isAlgebraicSpace B S hS f hX hY).out 2 1).mp hf
  refine (isSeparated_iff_presheaf B S hS f hX hY hrep).2 ?_
  refine MorphismProperty.relative_monotone (fun V W g hg ↦ ?_) f haff
  have : _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map g) := hg
  exact _root_.AlgebraicGeometry.IsSeparated.of_isAffineHom _

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- If `F` is separated over `S`, then `U ×_F U ⟶ U ×_S U` is a closed immersion for each
representable `U ⟶ F`. -/
theorem isClosedImmersion_kernelPairToProd_of_isSeparatedOver
    (hsep : IsSeparatedOver B S hS F) {U : BigFppfOver B S hS} {q : yoneda.obj U ⟶ F}
    (hq : yoneda.relativelyRepresentable q) :
    _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (kernelPairToProd B S hS hq)) := by
  have hker : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (yoneda.map (kernelPairToProd B S hS hq)) :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) _).of_isPullback
      (isPullback_kernelPairToProd B S hS hq) hsep
  exact MorphismProperty.of_relative_map
    (P := MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) (F := yoneda) hker

/-- An algebraic space `F` over `S` is separated over `S` if `U ×_F U ⟶ U ×_S U` is a closed
immersion for one surjective étale chart `U ⟶ F`. -/
theorem isSeparatedOver_of_isClosedImmersion_kernelPairToProd
    (hF : IsAlgebraicSpace B S hS F) {U : BigFppfOver B S hS} {q : yoneda.obj U ⟶ F}
    (hqSurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) q)
    (hqEtale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) q)
    (hR : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map
        (kernelPairToProd B S hS (hF.diagonal_representable.of_diag q)))) :
    IsSeparatedOver B S hS F := by
  have := DCAG.Descent.isLocalAtTarget_fppfPrecoverage
    (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
  exact presheaf_diag_of_kernelPair B S hS _ hF.diagonal_representable
    ((hF.diagonal_representable.of_diag q).isPullback' q) hqSurj hqEtale hR

end AlgebraicGeometry.Space
