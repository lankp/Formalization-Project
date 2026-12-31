/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatAtPointBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import Preliminaries.MoreOnAlgebra.BaseChange
import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.AlgebraicAndFormalGeometry.PuncturedSpectrumPicard.PuncturedSpectrumFirstHalf
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowup
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat.AtAPoint
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
import SchemeTheory.Divisors.Meromorphic.RegularSections
import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.PointwiseBaseChange
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalPullback
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
import SchemeTheory.MoreOnFlatness.Morphisms.Flat.PointwiseOpenLocus
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationCancellation
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformLocalGenerators
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts

/-!
# Affine charts for the inverse image of an effective Cartier divisor

## Main results

* `AlgebraicGeometry.Space.exists_affine_chartPair_isRegular_span_definingIdealAt`: a morphism to a
  space with an effective Cartier divisor has, at every point of the source, affine étale charts on
  which one nonzerodivisor generates the ideal of the divisor.

## References

* [Stacks Project, Tag 083X](https://stacks.math.columbia.edu/tag/083X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `f : Y ⟶ X` be a morphism of algebraic spaces and let `D` be a closed subspace of `X` whose
inverse image in every étale chart is an effective Cartier divisor. At every point of every étale
chart of `Y` there is a commutative square of affine étale charts over `f` such that a
nonzerodivisor `a` generates the ideal of `D` on the chart of `X`; its pullback generates the ideal
of the inverse image of `D` on the chart of `Y`. -/
theorem exists_affine_chartPair_isRegular_span_definingIdealAt
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (D : ClosedSubspaces B S hS X.1)
    (hD : HasEffectiveCartierEtalePullbacks B S hS X D)
    (V : SmallEtale B S hS Y.1) (z : (BigFppfOver.toScheme B S hS).obj V.1.left) :
    ∃ (T : SmallEtale B S hS Y.1) (π : T ⟶ V) (U : SmallEtale B S hS X.1)
        (p : T.1.left ⟶ U.1.left) (a : Γ((BigFppfOver.toScheme B S hS).obj U.1.left, ⊤)),
      yoneda.map p ≫ U.1.hom = T.1.hom ≫ f.hom ∧
      IsAffine ((BigFppfOver.toScheme B S hS).obj T.1.left) ∧
      IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) ∧
      IsSMulRegular Γ((BigFppfOver.toScheme B S hS).obj U.1.left, ⊤) a ∧
      definingIdealAt B S hS Y ⟨D.1.preimage f.hom,
          isClosedSubspace_preimage B S hS f.hom D.1 X.2 Y.2 D.2⟩ (op T) =
        Ideal.span {((BigFppfOver.toScheme B S hS).map p).appTop.hom a} ∧
      ∃ w : (BigFppfOver.toScheme B S hS).obj T.1.left,
        (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS Y.1).map π) w = z := by
  obtain ⟨U₀, g₀, hg₀S, hg₀E⟩ := X.2.exists_atlas
  obtain ⟨V₁, π₁, q₁, hq₁, z₁, hz₁⟩ :=
    exists_chart_over B S hS f V ⟨CostructuredArrow.mk g₀, hg₀E⟩ hg₀S z
  obtain ⟨U', m, a, hU'aff, hreg, hgen, y', hy'⟩ :=
    exists_openChart_isRegular_span_definingIdealAt_of_etalePullbacks B S hS X D hD
      ⟨CostructuredArrow.mk g₀, hg₀E⟩ ((BigFppfOver.toScheme B S hS).map q₁ z₁)
  obtain ⟨T₂, π₂, p₂, hp₂, -, w₂, hw₂, -⟩ :=
    exists_chart_pullback B S hS f V₁ q₁ hq₁ m z₁ y' hy'.symm
  obtain ⟨T₃, π₃, hT₃aff, w₃, hw₃⟩ := exists_affine_chart_at B S hS Y.1 T₂ w₂
  have hp₃ : yoneda.map ((SmallEtale.toOver B S hS Y.1).map π₃ ≫ p₂) ≫ U'.1.hom =
      T₃.1.hom ≫ f.hom := by
    rw [Functor.map_comp, Category.assoc, hp₂, ← Category.assoc]
    exact congrArg (fun φ ↦ φ ≫ f.hom) (CostructuredArrow.w (π₃.hom))
  have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj U'.1.left) := hU'aff
  have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₃.1.left) := hT₃aff
  refine ⟨T₃, π₃ ≫ π₂ ≫ π₁, U', (SmallEtale.toOver B S hS Y.1).map π₃ ≫ p₂, a, hp₃,
    hT₃aff, hU'aff, hreg.left.isSMulRegular, ?_, w₃, ?_⟩
  · rw [definingIdealAt_preimage_eq_map B S hS f D U' T₃
      ((SmallEtale.toOver B S hS Y.1).map π₃ ≫ p₂) hp₃, hgen]
    refine (Ideal.map_span ((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS Y.1).map π₃ ≫ p₂)).appTop.hom {a}).trans ?_
    congr 1
    exact Set.image_singleton
  · rw [Functor.map_comp, Functor.map_comp, Scheme.Hom.comp_apply,
      Functor.map_comp, Functor.map_comp, Scheme.Hom.comp_apply, hw₃, hw₂, hz₁]

end AlgebraicGeometry.Space

end
