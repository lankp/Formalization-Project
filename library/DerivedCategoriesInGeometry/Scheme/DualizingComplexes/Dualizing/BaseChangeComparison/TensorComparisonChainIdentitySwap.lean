/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorComparisonChainIdentitySwap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorComparisonChainIdentityPieces

/-!
# Extension of scalars around a square on pure tensors

For the square `R → A → A ⊗_R R' ← R' ← R` the two iterated extensions of scalars are isomorphic. On
complexes the isomorphism `Dualizing.chainExtendScalarsSwap` maps `1 ⊗ (u ⊗ k)` to `u ⊗ (1 ⊗ k)`.

## Main results

* `Dualizing.extendScalarsComp_swap_f_bcTmulC`: the value for a commutative square of ring maps.
* `Dualizing.chainExtendScalarsSwap_f_bcTmulC`: the value for the tensor product of algebras.

## Implementation notes

`Dualizing.extendScalarsComp_swap_f_bcTmulC_tensorProduct` repeats the first statement for
`B = A ⊗_R R'`: Lean's kernel does not identify the ring structure of `CommRing B` with that of the
tensor product in reasonable time.

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DCAG.DerivedHom
open CochainComplex.DerivedExtensionScalars CochainComplex.DerivedTensor
open scoped ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

universe uR uA uRp v

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} {R' : Type uRp} [CommRing R] [CommRing A] [CommRing R']
  [Algebra R A] [Algebra R R']

/-- For a commutative square of ring maps `h : A → B`, `i : R' → B` over `R`, the isomorphism of the
two iterated extensions of scalars maps `1 ⊗ (u ⊗ k)` to `h(u) ⊗ (1 ⊗ k)`. -/
theorem extendScalarsComp_swap_f_bcTmulC {B : Type (max uA uRp)} [CommRing B] (h : A →+* B)
    (i : R' →+* B) (hc : R →+* B) (hfh : h.comp (algebraMap R A) = hc)
    (hgi : i.comp (algebraMap R R') = hc)
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ) (u : A) (k : K.X a) :
    (((NatTrans.mapHomologicalComplex
      (RingTheory.TorIndependence.extendScalarsCompInvOfEq.{uR, uA, max uA uRp, max v uRp}
        (algebraMap R A) h hc hfh) (ComplexShape.up ℤ)).app K).f a ≫
    (((NatIso.mapHomologicalComplex
      (extendScalarsCompIsoOfEq.{uR, uRp, max uA uRp, max v uA} (algebraMap R R') i hc hgi)
      (ComplexShape.up ℤ)).app K).inv).f a).hom
      (bcTmulC.{uA, max uA uRp, max v uR uA uRp} h
        (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) a 1 (bcTmul.{uR, uA, max v uR uA uRp} (algebraMap R A) u k)) =
      bcTmulC.{uRp, max uA uRp, max v uR uA uRp} i
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
          (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) a (h u)
        (bcTmul.{uR, uRp, max v uR uA uRp} (algebraMap R R') 1 k) := by
  have h₁ := extendScalarsCompInvOfEq_app_bcTmul.{uR, uA, max uA uRp, max v uRp} (algebraMap R A)
    h hc hfh (K.X a) 1 u k
  rw [one_mul] at h₁
  have h₂ := extendScalarsCompIsoOfEq_inv_app_bcTmul.{uR, uRp, max uA uRp, max v uA}
    (algebraMap R R') i hc hgi (K.X a) (h u) k
  exact hom_comp_apply_eq_of_eq h₁ h₂

/-- `extendScalarsComp_swap_f_bcTmulC` for `B = A ⊗_R R'`. -/
theorem extendScalarsComp_swap_f_bcTmulC_tensorProduct (h : A →+* TensorProduct R A R')
    (i : R' →+* TensorProduct R A R') (hc : R →+* TensorProduct R A R')
    (hfh : h.comp (algebraMap R A) = hc)
    (hgi : i.comp (algebraMap R R') = hc)
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ) (u : A) (k : K.X a) :
    (((NatTrans.mapHomologicalComplex
      (RingTheory.TorIndependence.extendScalarsCompInvOfEq.{uR, uA, max uA uRp, max v uRp}
        (algebraMap R A) h hc hfh) (ComplexShape.up ℤ)).app K).f a ≫
    (((NatIso.mapHomologicalComplex
      (extendScalarsCompIsoOfEq.{uR, uRp, max uA uRp, max v uA} (algebraMap R R') i hc hgi)
      (ComplexShape.up ℤ)).app K).inv).f a).hom
      (bcTmulC.{uA, max uA uRp, max v uR uA uRp} h
        (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) a 1 (bcTmul.{uR, uA, max v uR uA uRp} (algebraMap R A) u k)) =
      bcTmulC.{uRp, max uA uRp, max v uR uA uRp} i
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
          (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) a (h u)
        (bcTmul.{uR, uRp, max v uR uA uRp} (algebraMap R R') 1 k) :=
  extendScalarsComp_swap_f_bcTmulC h i hc hfh hgi K a u k

/-- `chainExtendScalarsSwap` is the composite of the two isomorphisms of iterated extensions of
scalars. -/
theorem chainExtendScalarsSwap_eq (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) :
    chainExtendScalarsSwap.{uR, uA, uRp, v} K = (NatTrans.mapHomologicalComplex
      (RingTheory.TorIndependence.extendScalarsCompInvOfEq.{uR, uA, max uA uRp, max v uRp}
        (algebraMap R A)
        (algebraMap A (TensorProduct R A R')) (algebraMap R (TensorProduct R A R'))
        algebraMap_tensorProduct_comp_left) (ComplexShape.up ℤ)).app K ≫
    ((NatIso.mapHomologicalComplex
      (extendScalarsCompIsoOfEq.{uR, uRp, max uA uRp, max v uA} (algebraMap R R')
        (Algebra.TensorProduct.includeRight :
          R' →ₐ[R] TensorProduct R A R').toRingHom
        (algebraMap R (TensorProduct R A R')) algebraMap_tensorProduct_comp_right)
      (ComplexShape.up ℤ)).app K).inv := rfl

/-- `chainExtendScalarsSwap` in degree `a`. -/
theorem chainExtendScalarsSwap_f (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ) :
    (chainExtendScalarsSwap.{uR, uA, uRp, v} K).f a = ((NatTrans.mapHomologicalComplex
      (RingTheory.TorIndependence.extendScalarsCompInvOfEq.{uR, uA, max uA uRp, max v uRp}
        (algebraMap R A)
        (algebraMap A (TensorProduct R A R')) (algebraMap R (TensorProduct R A R'))
        algebraMap_tensorProduct_comp_left) (ComplexShape.up ℤ)).app K).f a ≫
    (((NatIso.mapHomologicalComplex
      (extendScalarsCompIsoOfEq.{uR, uRp, max uA uRp, max v uA} (algebraMap R R')
        (Algebra.TensorProduct.includeRight :
          R' →ₐ[R] TensorProduct R A R').toRingHom
        (algebraMap R (TensorProduct R A R')) algebraMap_tensorProduct_comp_right)
      (ComplexShape.up ℤ)).app K).inv).f a :=
  (congrArg (fun φ ↦ HomologicalComplex.Hom.f φ a) (chainExtendScalarsSwap_eq K)).trans
    (HomologicalComplex.comp_f _ _ a)

/-- `chainExtendScalarsSwap` maps `1 ⊗ (u ⊗ k)` to `u ⊗ (1 ⊗ k)`. -/
theorem chainExtendScalarsSwap_f_bcTmulC
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ)
    (u : A) (k : K.X a) :
    ((chainExtendScalarsSwap.{uR, uA, uRp, v} K).f a).hom
      (bcTmulC.{uA, max uA uRp, max v uR uA uRp} (algebraMap A (TensorProduct R A R'))
        (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) a 1 (bcTmul.{uR, uA, max v uR uA uRp} (algebraMap R A) u k)) =
      bcTmulC.{uRp, max uA uRp, max v uR uA uRp}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
          (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        a (algebraMap A (TensorProduct R A R') u)
        (bcTmul.{uR, uRp, max v uR uA uRp} (algebraMap R R') 1 k) := by
  rw [chainExtendScalarsSwap_f]
  exact extendScalarsComp_swap_f_bcTmulC_tensorProduct (algebraMap A (TensorProduct R A R'))
    (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
    (algebraMap R (TensorProduct R A R')) algebraMap_tensorProduct_comp_left
    algebraMap_tensorProduct_comp_right K a u k

end Dualizing
