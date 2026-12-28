/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Defs
public import StacksFrontier.AlgebraicGeometry.Spaces.RelationFibers
import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.AffineDiagonal
import StacksFrontier.AlgebraicGeometry.Spaces.Decent.ResidualSpaceClosedPoint
import StacksFrontier.AlgebraicGeometry.Spaces.Decent.ResidualSpaceFactorization
import StacksFrontier.AlgebraicGeometry.Spaces.HigherDirectImageUniformBound
import StacksFrontier.AlgebraicGeometry.Spaces.SpectralPoints

/-!
# Affine étale charts

Affine étale charts of a quasi-compact algebraic space, also over a chart of the target of a
morphism, and representatives of closed points that are closed immersions.

## Main definitions

* `RelativelyPerfect.IsQcqsScheme`: a quasi-compact quasi-separated scheme of the site: an object of
  `BigFppfOver B S hS` whose underlying scheme is quasi-compact and quasi-separated.

## Main results

* `RelativelyPerfect.isQcqsScheme_of_isAffine`: an affine scheme of the site is quasi-compact and
  quasi-separated.
* `RelativelyPerfect.isQuasiCompactSpace_yonedaSpace`: the algebraic space of a quasi-compact scheme
  of the site is quasi-compact (AxiomMath's `isQuasiCompact_yoneda_of_compact`).
* `RelativelyPerfect.exists_affine_etale_chart`: Stacks 03H6: a quasi-compact algebraic space has an
  étale surjective chart from an affine scheme of the site (AxiomMath's
  `isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover` and
  `presheafSurjective_iff_isSurjective_yoneda`).
* `RelativelyPerfect.exists_affine_etale_surjective_square`: a morphism `f : Y ⟶ X` of algebraic
  spaces with `Y` quasi-compact and `X` quasi-compact and quasi-separated has a commutative square
  `q ≫ f = g ≫ p` with `p : U ⟶ X` and `q : V ⟶ Y` étale surjective morphisms from affine schemes.
* `BaseChange.exists_representative_isClosedImmersion`: a closed point has a closed-immersion
  representative (Stacks 06QZ, 0H1R, 0H1U): for `X` Noetherian and `p ∈ |X|` closed, there is a
  representative `x : Spec k ⟶ X` of `p` (the residual space) that is a closed immersion.

## References

* [Stacks Project](https://stacks.math.columbia.edu)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace FourierMukai.RelativelyPerfect

/-- A **quasi-compact quasi-separated scheme** of the site: an object of `BigFppfOver B S hS`
whose underlying scheme is quasi-compact and quasi-separated. -/
def IsQcqsScheme (U : BigFppfOver B S hS) : Prop :=
  CompactSpace ((BigFppfOver.toScheme B S hS).obj U) ∧
    QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U)

/-- An affine scheme of the site is quasi-compact and quasi-separated. -/
theorem isQcqsScheme_of_isAffine {U : BigFppfOver B S hS}
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U)) : IsQcqsScheme U :=
  ⟨inferInstance, inferInstance⟩

/-- The algebraic space of a quasi-compact scheme of the site is quasi-compact (AxiomMath's
`isQuasiCompact_yoneda_of_compact`). -/
theorem isQuasiCompactSpace_yonedaSpace {U : BigFppfOver B S hS}
    (hU : CompactSpace ((BigFppfOver.toScheme B S hS).obj U)) :
    IsQuasiCompactSpace B S hS (yonedaSpace B S hS U).1 :=
  isQuasiCompact_yoneda_of_compact B S hS U hU

/-- **Stacks 03H6**: a quasi-compact algebraic space has an étale surjective chart from an affine
scheme of the site (AxiomMath's `isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover` and
`presheafSurjective_iff_isSurjective_yoneda`). -/
theorem exists_affine_etale_chart (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) :
    ∃ (U : BigFppfOver B S hS) (p : yonedaSpace B S hS U ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧ IsEtale B S hS p.hom ∧
        IsSurjective B S hS p.hom := by
  obtain ⟨U, p, hU, hsurj, hét⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hXqc
  exact ⟨U, ObjectProperty.homMk p, hU, hét,
    (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 U p).1 hsurj⟩

/-- A morphism `f : Y ⟶ X` of algebraic spaces with `Y` quasi-compact and `X` quasi-compact and
quasi-separated has a commutative square `q ≫ f = g ≫ p` with `p : U ⟶ X` and `q : V ⟶ Y` étale
surjective morphisms from affine schemes. -/
theorem exists_affine_etale_surjective_square {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) :
    ∃ (U V : BigFppfOver B S hS) (p : yonedaSpace B S hS U ⟶ X) (q : yonedaSpace B S hS V ⟶ Y)
      (g : yonedaSpace B S hS V ⟶ yonedaSpace B S hS U),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧
        IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧
          IsEtale B S hS p.hom ∧ IsSurjective B S hS p.hom ∧
            IsEtale B S hS q.hom ∧ IsSurjective B S hS q.hom ∧ q ≫ f = g ≫ p := by
  obtain ⟨U, p, hU, hp, hpsurj⟩ := exists_affine_etale_chart X hXqc
  have hUqc := isQuasiCompactSpace_yonedaSpace (isQcqsScheme_of_isAffine hU).1
  have sq := IsPullback.of_hasPullback f p
  have hWqc : IsQuasiCompactSpace B S hS (pullback f p).1 :=
    AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact B S hS Y.2 hYqc _
      (isQuasiCompact_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS sq.flip)
        (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal
          X.2 hXqs hUqc
          p.hom))
  obtain ⟨V, t, hV, ht, htsurj⟩ := exists_affine_etale_chart (pullback f p) hWqc
  refine ⟨U, V, p, t ≫ pullback.fst f p, t ≫ pullback.snd f p, hU, hV, hp, hpsurj,
    isEtale_comp B S hS ht (isEtale_of_isPullback B S hS _ _ _ _ sq.flip hp),
    isSurjective_comp B S hS htsurj (isSurjective_of_isPullback B S hS sq.flip hpsurj), ?_⟩
  rw [Category.assoc, Category.assoc, pullback.condition]

end FourierMukai.RelativelyPerfect

namespace FourierMukai.BaseChange

variable (B S hS) in
/-- **A closed point has a closed-immersion representative** (Stacks 06QZ, 0H1R, 0H1U): for `X`
Noetherian and `p ∈ |X|` closed, there is a representative `x : Spec k ⟶ X` of `p` (the residual
space) that is a closed immersion.  `X` is decent (Stacks 03I8; AxiomMath's
`isDecentSpace_of_isAbsolutelyQuasiSeparated`), so `p` has a monomorphic field-valued
representative, the residual space at `p` (AxiomMath's `isResidualSpaceAt_fieldMorphism_of_mono`),
which is a closed immersion as `p` is closed (AxiomMath's
`IsResidualSpaceAt.isClosed_singleton_iff_isClosedImmersion`). -/
theorem exists_representative_isClosedImmersion
    {X : AlgebraicSpaces B S hS} (hN : IsNoetherianSpace X) (p : Pts X) (hp : IsClosedPt p) :
    ∃ x : Representative X, x.Represents p ∧
      IsClosedImmersion B S hS (fieldMorphism B S hS X.1 x) := by
  obtain ⟨x₀, hpx, hmono, -⟩ :=
    isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS X.1 X.2 hN.2.1 p
  let x : Representative X := x₀
  have hres := isResidualSpaceAt_fieldMorphism_of_mono B S hS p x hpx hmono
  exact ⟨x, hpx, (hres.isClosed_singleton_iff_isClosedImmersion B S hS X.2 hN.2.2).1 hp⟩

end FourierMukai.BaseChange
