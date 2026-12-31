/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/
TensorComparisonChainIdentityBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorComparisonChainIdentityPieces
public import Preliminaries.MoreOnAlgebra.Tor.InDegree

/-!
# Base change of a tensor product of complexes on pure tensors

An isomorphism `(R' ⊗_R K) ⊗_{R'} (R' ⊗_R P) ≅ R' ⊗_R (K ⊗_R P)` of complexes with
`CochainComplex.DerivedTensor.IsTensorBaseChangeIso` maps `(1 ⊗ k) ⊗ (1 ⊗ z)` to `1 ⊗ (k ⊗ z)`.

## Main results

* `Dualizing.isTensorBaseChangeIso_apply_bcTmulC`

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DCAG.DerivedHom
open CochainComplex.DerivedExtensionScalars CochainComplex.DerivedTensor
open scoped ChangeOfRings

namespace Dualizing

universe uR uRp w

attribute [local instance] extendScalarsAdditiveOfRingHom

variable {R : Type uR} {R' : Type uRp} [CommRing R] [CommRing R'] [Algebra R R']

/-- A base change isomorphism of the tensor product of `K` and `P` maps `(1 ⊗ k) ⊗ (1 ⊗ z)` to
`1 ⊗ (k ⊗ z)`. -/
theorem isTensorBaseChangeIso_apply_bcTmulC (K P : CochainComplex (ModuleCat.{max w uR uRp} R) ℤ)
    (e : tensorComplex.{uRp, max uR w}
        ((extensionOfScalarsCochain.{uR, uRp, w} (algebraMap R R')).obj K)
        ((extensionOfScalarsCochain.{uR, uRp, w} (algebraMap R R')).obj P) ≅
      (extensionOfScalarsCochain.{uR, uRp, w} (algebraMap R R')).obj
        (tensorComplex.{uR, max uRp w} K P))
    (he : IsTensorBaseChangeIso.{uR, uRp, w} (algebraMap R R') K P e)
    (a b n : ℤ) (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b) = n)
    (k : K.X a) (z : P.X b) :
    (e.hom.f n).hom ((HomologicalComplex.ιMapBifunctor
        (((ModuleCat.extendScalars.{uR, uRp, max w uR uRp}
          (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (((ModuleCat.extendScalars.{uR, uRp, max w uR uRp}
          (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
        (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max w uR uRp} R')
            (ComplexShape.up ℤ) a b n hab).hom
      ((bcTmulC.{uR, uRp, max w uR uRp} (algebraMap R R') K a 1 k) ⊗ₜ[R']
        (bcTmulC.{uR, uRp, max w uR uRp} (algebraMap R R') P b 1 z))) =
    bcTmulC.{uR, uRp, max w uR uRp} (algebraMap R R')
      (HomologicalComplex.mapBifunctor K P
          (CochainComplex.Tor.moduleTensorBifunctor.{uR, max w uR uRp} R)
        (ComplexShape.up ℤ)) n 1
      ((HomologicalComplex.ιMapBifunctor K P
          (CochainComplex.Tor.moduleTensorBifunctor.{uR, max w uR uRp} R)
        (ComplexShape.up ℤ) a b n hab).hom (k ⊗ₜ[R] z)) := by
  have h := ConcreteCategory.congr_hom (he a b n hab)
    ((bcTmulC.{uR, uRp, max w uR uRp} (algebraMap R R') K a 1 k) ⊗ₜ[R']
        (bcTmulC.{uR, uRp, max w uR uRp} (algebraMap R R') P b 1 z))
  refine h.trans ?_
  have h2 := by
    let := (algebraMap R R').toAlgebra
    exact TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul (R := R) (A := R')
      (N := K.X a) (Q := P.X b) k z (1 : R') (1 : R')
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  refine (congrArg (ConcreteCategory.hom ((ModuleCat.extendScalars.{uR, uRp, max w uR uRp}
    (algebraMap R R')).map (HomologicalComplex.ιMapBifunctor K P
      (CochainComplex.Tor.moduleTensorBifunctor.{uR, max w uR uRp} R) (ComplexShape.up ℤ) a
          b n hab)))
    (?_ : _ = bcTmul.{uR, uRp, max w uR uRp} (algebraMap R R') 1 (k ⊗ₜ[R] z)))
  exact h2.trans (by rw [mul_one]; rfl)

end Dualizing
