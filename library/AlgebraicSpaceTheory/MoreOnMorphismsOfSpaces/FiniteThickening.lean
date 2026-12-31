/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FiniteProperQuasiFinite
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedAffineBase
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionCoverRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceDeterminedByPoints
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
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Finite morphisms and thickenings

A proper morphism of algebraic spaces is finite as soon as its restriction to a closed subspace with
the same points is finite.

## Main results

* `AlgebraicGeometry.Space.isFinite_of_isThickening_of_isFinite_ι_comp`

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 4.3.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 09ZX, 0A4X.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS}

/-- Let `f : X ⟶ Y` be a proper morphism of algebraic spaces and `X` a thickening of the closed
subspace `G`.  If the restriction of `f` to `G` is finite, so is `f`.  Over a field-valued point of
`Y`, the fibre of `X` is a thickening of the fibre of `G` (AxiomMath's Stacks 09ZX), so the two have
the same point space, which is discrete; a proper morphism with discrete fibres is finite
(AxiomMath's Stacks 0A4X). -/
theorem isFinite_of_isThickening_of_isFinite_ι_comp (f : X ⟶ Y) (hf : IsProper B S hS f.hom)
    {G : Subfunctor X.1} (hG : IsThickening B S hS X G) (hfin : IsFinite B S hS (G.ι ≫ f.hom)) :
    IsFinite B S hS f.hom := by
  have (F₁ F₂ F₃ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (a : F₁ ⟶ F₃) (b : F₂ ⟶ F₃) : HasPullback a b :=
    HasLimitsOfShape.has_limit _
  have h := (isFinite_tfae B S hS X.2 Y.2 f.hom).out 1 3
  refine h.2 ⟨hf, fun p ↦ ?_⟩
  have h' := (isFinite_tfae B S hS hG.1.1 Y.2 (G.ι ≫ f.hom)).out 1 3
  have hd := (h'.1 hfin).2 p
  let t := yonedaEquiv.symm p.value
  let P : AlgebraicSpaces B S hS := ⟨pullback t f.hom,
    isAlgebraicSpace_pullback B S hS t f.hom (isAlgebraicSpace_yoneda B S hS _) X.2 Y.2⟩
  let s : P ⟶ X := ObjectProperty.homMk (pullback.snd t f.hom)
  have hh := isHomeomorph_pointsMap_ι_of_isThickening B S hS (isThickening_preimage B S hS G s hG)
  have sq := (Subfunctor.isPullback_preimage s.hom G).flip.paste_horiz
    (IsPullback.of_hasPullback t f.hom)
  let e := sq.isoPullback
  have : DiscreteTopology (points B S hS (G.preimage s.hom).toFunctor) :=
    DiscreteTopology.of_continuous_injective (continuous_pointsMap B S hS e.hom)
      (Function.LeftInverse.injective (g := pointsMap B S hS _ e.inv) fun x ↦ by
        rw [← pointsMap_comp_apply, e.hom_inv_id, pointsMap_id, id])
  exact DiscreteTopology.of_continuous_injective hh.homeomorph.symm.continuous
    hh.homeomorph.symm.injective

end AlgebraicGeometry.Space
