/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorComparisonChainIdentityVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorComparisonChainIdentityPieces
public import Preliminaries.MoreOnAlgebra.Tor.InDegree

/-!
# Pure tensors killed by a map to a module in degree zero

Let `K` and `L` be complexes of `S`-modules and `q : L ⟶ M[0]` a morphism to a module in degree
zero. The induced map `K ⊗ L ⟶ K ⊗ M[0]` kills the tensors `k ⊗ z` with `z` of degree `b ≠ 0`.

## Main results

* `Dualizing.mapBifunctorMap_f_ι_tmul_eq_zero_of_single`: the statement above.

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DCAG.DerivedHom
open CochainComplex.DerivedExtensionScalars CochainComplex.DerivedTensor
open scoped ChangeOfRings

namespace Dualizing

/-- Let `q : L ⟶ M[0]` be a morphism to a module in degree zero. The map `K ⊗ L ⟶ K ⊗ M[0]` kills
`k ⊗ z` if the degree of `z` is not zero. -/
theorem mapBifunctorMap_f_ι_tmul_eq_zero_of_single.{u₁, w₁} {S : Type u₁} [CommRing S]
    (K : CochainComplex (ModuleCat.{max u₁ w₁} S) ℤ)
    {L : CochainComplex (ModuleCat.{max u₁ w₁} S) ℤ} {M : ModuleCat.{max u₁ w₁} S}
    (q : L ⟶ (CochainComplex.singleFunctor (ModuleCat.{max u₁ w₁} S) 0).obj M)
    (a b n : ℤ) (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b) = n)
    (hb : b ≠ 0) (k : K.X a) (z : L.X b) :
    ((HomologicalComplex.mapBifunctorMap (𝟙 K) q
        (CochainComplex.Tor.moduleTensorBifunctor.{u₁, w₁} S)
        (ComplexShape.up ℤ)).f n).hom
      ((HomologicalComplex.ιMapBifunctor K L (CochainComplex.Tor.moduleTensorBifunctor.{u₁, w₁} S)
          (ComplexShape.up ℤ)
        a b n hab).hom (k ⊗ₜ[S] z)) = 0 := by
  rw [mapBifunctorMap_f_ι_tmul]
  have hq : q.f b = 0 :=
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M b hb).eq_of_tgt _ _
  rw [hq, ModuleCat.hom_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]
  exact (HomologicalComplex.ιMapBifunctor _ _ (CochainComplex.Tor.moduleTensorBifunctor.{u₁, w₁} S)
      (ComplexShape.up ℤ)
    a b n hab).hom.map_zero

end Dualizing
