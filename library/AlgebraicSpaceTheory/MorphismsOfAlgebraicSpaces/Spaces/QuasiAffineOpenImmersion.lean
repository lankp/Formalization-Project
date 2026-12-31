/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiAffineDirectImageFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.Perfect.ResolutionPropertyQuasiAffine
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Separated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageAlgebraModule
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs

/-!
# Quasi-compact open immersions are quasi-affine

## Main results

* `AlgebraicGeometry.Space.isQuasiAffineHom_of_isOpenImmersion`: a quasi-compact open immersion of
  algebraic spaces is quasi-affine.

## References

* [Stacks Project, Tag 086S](https://stacks.math.columbia.edu/tag/086S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A quasi-compact open immersion of algebraic spaces is quasi-affine. -/
theorem isQuasiAffineHom_of_isOpenImmersion {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : F ⟶ G)
    (hoi : IsOpenImmersion B S hS g) (hgqc : IsQuasiCompact B S hS g) :
    IsQuasiAffineHom B S hS g := by
  intro Z k
  obtain ⟨W, snd, fst, hsq⟩ := hoi.1 k
  have hoiW : _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map snd) := hoi.2 k fst snd hsq
  have e : yoneda.obj W ≅ pullback k g := hsq.isoPullback ≪≫ pullbackSymmetry g k
  have hZaff : IsAffine ((BigFppfOver.toScheme B S hS).obj
    ((BigAffineFppf.inclusion B S hS).obj Z)) := Z.property
  have hWcompact : CompactSpace ((BigFppfOver.toScheme B S hS).obj W) :=
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS <| isQuasiCompactSpace_of_iso B S hS
      e.symm (hgqc _ (isAlgebraicSpace_yoneda B S hS _)
        (isQuasiCompactSpace_yoneda_of_isAffine B S hS _ hZaff) k)
  have hZqa : Scheme.IsQuasiAffine ((BigFppfOver.toScheme B S hS).obj
    ((BigAffineFppf.inclusion B S hS).obj Z)) := inferInstance
  exact ⟨W, Scheme.IsQuasiAffine.of_isImmersion ((BigFppfOver.toScheme B S hS).map snd), ⟨e⟩⟩

end AlgebraicGeometry.Space

end
