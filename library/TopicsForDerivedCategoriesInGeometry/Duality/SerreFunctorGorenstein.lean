/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.RightAdjointBoundedCoherent
public import TopicsForDerivedCategoriesInGeometry.Duality.Gorenstein
public import TopicsForDerivedCategoriesInGeometry.Duality.SerreFunctorInvertible

/-!
# Gorenstein morphisms and relative Serre functors

Let `f : Y ⟶ X` be a proper flat morphism of Noetherian algebraic spaces.  Then `Perf(Y)` has an
`f`-Serre functor if and only if `f` is Gorenstein.

## Main results

* `DCAG.Duality.nonempty_serreFunctor_iff_isGorenstein`: `Perf(Y)` has an `f`-Serre functor if and
  only if `f` is Gorenstein, for `f` proper and flat ([GL26b, Lemma 4.4]).

## References

* [GL26b, Lemmas 4.3 and 4.4]
* [GL26, Lemma 2.22]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open CategoryTheory.MonoidalCategory DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.Duality

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  {f : Y ⟶ X}

/-- **Lemma 4.4** (`lem:Gorenstein_iff_serre_functor_relative`).  Let `f : Y ⟶ X` be a proper flat
morphism of Noetherian algebraic spaces.  Then `Perf(Y)` has an `f`-Serre functor if and only if
`f` is Gorenstein.

Source statement: Let $f\colon Y \to X$ be a proper flat morphism of Noetherian algebraic spaces.
Then $\operatorname{Perf}(Y)$ admits an $f$-Serre functor if, and only if, $f$ is Gorenstein.

Gorenstein morphisms are AxiomMath's `Space.IsGorenstein`.  The proof uses that `f` is Gorenstein if
and only if `f^! 𝒪_X` is invertible (`isGorenstein_iff_isInvertible_upperShriek_structureQcObj`),
the isomorphism `f^× ≅ f^!` for proper `f` ([GL26, Lemma 2.22]) and
`nonempty_serreFunctor_iff_isInvertible`.  The
space `Y` is Noetherian because it is proper over `X`. -/
@[paper GL26b "lem:Gorenstein_iff_serre_functor_relative"]
theorem nonempty_serreFunctor_iff_isGorenstein (hX : IsNoetherianSpace X)
    (hfp : IsProperHom f) (hfl : IsFlatHom f) :
    Nonempty (SerreFunctor f) ↔ Space.IsGorenstein B S hS f.hom := by
  let := Mates.monoidalD Y
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hX hfp
  have hf := BaseChange.isNoethSepFpHom_of_isProperHom hY hX hfp
  let c := Compactification.ofIsProper f hfp
  obtain ⟨e⟩ := nonempty_upperTimes_iso_upperShriek_of_isProperHom hf hfp c
  let i := (Dqc Y).ι.mapIso (e.app (IntegralTransform.structureQcObj X))
  rw [isGorenstein_iff_isInvertible_upperShriek_structureQcObj hX hfp hfl c,
    nonempty_serreFunctor_iff_isInvertible hf.isQcqsHom hY hX hfp]
  exact ⟨isInvertible_of_iso i, isInvertible_of_iso i.symm⟩

end DCAG.Duality
