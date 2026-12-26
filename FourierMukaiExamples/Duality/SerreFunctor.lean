/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Duality.SerreFunctorInvertible
import FourierMukaiExamples.RelativelyQuasiPerfect.IdentityMorphism

/-!
# Relative Serre functors: the identity morphism

For the identity of a Noetherian algebraic space `X`, `𝟙^× 𝒪_X ≅ 𝒪_X` is invertible, so `Perf(X)`
has a relative Serre functor over `X`: the functor `P ↦ P ⊗^L 𝒪_X`, isomorphic to the identity.

## Main results

* `FourierMukai.Examples.nonempty_serreFunctor_id`: `Perf(X)` has a `𝟙`-Serre functor.

## References

* [GL26b, Definition 4.1]
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace

namespace FourierMukai.Examples

open FourierMukai.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] Mates.monoidalD

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

/-- The perfect complexes on a Noetherian algebraic space `X` have a relative Serre functor over
`X`. -/
theorem nonempty_serreFunctor_id (X : AlgebraicSpaces B S hS) (hX : IsNoetherianSpace hZ X) :
    Nonempty (SerreFunctor (𝟙 X)) := by
  have hf : IsQcqsHom hZ (𝟙 X) :=
    isQcqsHom_id hZ hX.1 hX.2.1
  have hp : IsProperHom (𝟙 X) := isProperHom_id X
  refine (nonempty_serreFunctor_iff_isInvertible hf hX hX hp).2 ?_
  let i := (Dqc X).ι.mapIso
    ((RelativelyQuasiPerfect.upperTimesIdIso X hf).app (IntegralTransform.structureQcObj X))
  exact isInvertible_of_iso (X := IntegralTransform.structureObj X) i.symm
    (CategoryTheory.MonoidalCategory.isInvertible_unit (C := D B S hS X))

end FourierMukai.Examples
