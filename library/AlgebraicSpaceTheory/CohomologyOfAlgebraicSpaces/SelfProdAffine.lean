/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/SelfProdAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.DiagonalComplementObj
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Morphisms from affine algebraic spaces to algebraic spaces separated over `ℤ`

## Main results

* `AlgebraicGeometry.Space.isAffineHom_of_isAffineSpace_source_of_isAbsolutelySeparated`: they are
  affine.

## References

* [Stacks Project, Tag 08GB](https://stacks.math.columbia.edu/tag/08GB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism from an affine algebraic space to an algebraic space that is separated over `ℤ` is
affine. -/
theorem isAffineHom_of_isAffineSpace_source_of_isAbsolutelySeparated
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (hF : IsAffineSpace B S hS F) (hG : IsAbsolutelySeparated B S hS G) :
    IsAffineHom B S hS f := by
  obtain ⟨T, hT, ⟨e⟩⟩ := hF
  have _ : MorphismProperty.ContainsIdentities
      (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  have _ : MorphismProperty.RespectsIso
      (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have _ : MorphismProperty.ContainsIdentities
      (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)) :=
    MorphismProperty.ContainsIdentities.inverseImage (BigFppfOver.toScheme B S hS)
  have _ : MorphismProperty.RespectsIso
      (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)) :=
    MorphismProperty.RespectsIso.inverseImage _ (BigFppfOver.toScheme B S hS)
  have hiso : IsAffineHom B S hS e.hom :=
    isAffineHom_of_presheaf (MorphismProperty.presheaf_of_isIso _ e.hom)
  have hcomp : IsAffineHom B S hS (e.inv ≫ f) :=
    isAffineHom_of_affine_source_of_isAbsolutelySeparated B S hS ⟨T, hT⟩ (e.inv ≫ f) hG
  have hf : e.hom ≫ e.inv ≫ f = f := by rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
  exact hf ▸ isAffineHom_comp B S hS e.hom (e.inv ≫ f) hiso hcomp

end AlgebraicGeometry.Space

end
