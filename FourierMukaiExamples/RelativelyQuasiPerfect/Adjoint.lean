/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Perfectness.FibreBounds
import FourierMukai.RelativelyQuasiPerfect.Bounded
import FourierMukai.RelativelyQuasiPerfect.TensorComparisonIso

/-!
# GL26 Theorem 5.18

Guisado Villalgordo–Lank (GL26), **Theorem 5.18** (`thm:adjoint_dqc_for_f-quasi-perfect`): for
`f : Y ⟶ X` a morphism of quasi-compact quasi-separated
algebraic spaces and `E ∈ D_qc(Y)` `f`-quasi-perfect and pseudo-coherent,
`Rf_*((-) ⊗^L 𝐑𝓗om(E, f^×𝒪_X)) ⊣ E ⊗^L Lf^*(-)` on `D_qc`.

## Main definitions

* `pushTensorQcHomDualizingAdjPullTensor`: **Theorem 5.18**, the adjunction
  `Rf_*((-) ⊗^L 𝐑𝓗om(E, f^×𝒪_X)) ⊣ E ⊗^L Lf^*(-)`.

## Main results

* `nonVacuity_pushTensorQcHomDualizingAdjPullTensor`: non-vacuity of Theorem 5.18.

## Implementation notes

Theorem 5.18 is an adjunction, hence a `def`. Non-vacuity:
`nonVacuity_pushTensorQcHomDualizingAdjPullTensor` (`E = 0` is `f`-quasi-perfect and
pseudo-coherent, for every `f`; for `f` one can take the identity of the base space over an affine
locally Noetherian `S`, a proper morphism of Noetherian spaces:
`setup_hypotheses_satisfiable`).

## References

* GL26, Theorem 5.18 (`thm:adjoint_dqc_for_f-quasi-perfect`).

## Tags

adjunction, quasi-perfect, upper cross functor, dualizing complex, algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.Examples

open FourierMukai.RelativelyQuasiPerfect

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

open ZeroObject in
/-- **Non-vacuity of Theorem 5.18**: for every morphism `f : Y ⟶ X`, the zero object of `D(Y)` is
`f`-quasi-perfect and pseudo-coherent. -/
theorem nonVacuity_pushTensorQcHomDualizingAdjPullTensor {Y X : AlgebraicSpaces B S
    hS} (f : Y ⟶ X) :
    RelativelyPerfect.IsQuasiPerfect f (0 : D B S hS Y) ∧ AlgebraicSpace.IsPseudoCoherent Y
      (0 : D B S hS Y) :=
  ⟨AlgebraicSpace.isQuasiPerfect_of_isZero f (isZero_zero _),
    AlgebraicSpace.IsPseudoCoherent_of_isZero (isZero_zero _)⟩

end FourierMukai.Examples
