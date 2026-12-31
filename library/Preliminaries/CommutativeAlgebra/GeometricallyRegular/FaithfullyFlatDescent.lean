/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyRegular/FaithfullyFlatDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.Defs
public import Preliminaries.CommutativeAlgebra.RegularRing.FaithfullyFlatDescent

/-!
# Faithfully flat descent of geometric regularity

## Main results

* `Algebra.IsGeometricallyRegular.of_faithfullyFlat`: let `A → B` be a faithfully flat map of
  `k`-algebras. If `B` is geometrically regular over `k`, then so is `A`.

## References

* [Stacks 07NH](https://stacks.math.columbia.edu/tag/07NH)
-/

@[expose] public section

universe u v w

open scoped TensorProduct

namespace DCAG.GeometricallyRegular.FlatDescent

/-- Extending the scalars of `B` from `A` to `A ⊗[k] K` gives the base change of `B` from `k` to
`K`: the ring isomorphism `(A ⊗[k] K) ⊗[A] B ≃+* K ⊗[k] B`. -/
private def baseChangeCompRingEquiv (k A B K : Type*) [CommRing k] [CommRing A] [CommRing B]
    [CommRing K] [Algebra k A] [Algebra k B] [Algebra k K] [Algebra A B] [IsScalarTower k A B] :
    ((A ⊗[k] K) ⊗[A] B) ≃+* (K ⊗[k] B) :=
  ((Algebra.TensorProduct.comm A B (A ⊗[k] K)).symm.trans
    (Algebra.TensorProduct.cancelBaseChange k A A B K)).toRingEquiv.trans
      (Algebra.TensorProduct.comm k B K).toRingEquiv

/-- Regularity of a base change descends along a faithfully flat map: if `A → B` is a faithfully
flat map of `k`-algebras and `K` is a `k`-algebra with `K ⊗[k] B` regular, then `K ⊗[k] A` is
regular. -/
private theorem isRegularRing_tensorProduct_of_faithfullyFlat {k A K : Type*} (B : Type*)
    [CommRing k] [CommRing A] [CommRing B] [CommRing K] [Algebra k A] [Algebra k B] [Algebra k K]
    [Algebra A B] [IsScalarTower k A B] [Module.FaithfullyFlat A B] [IsRegularRing (K ⊗[k] B)] :
    IsRegularRing (K ⊗[k] A) :=
  have : IsRegularRing ((A ⊗[k] K) ⊗[A] B) := .of_ringEquiv (baseChangeCompRingEquiv k A B K).symm
  have : IsRegularRing (A ⊗[k] K) := .of_faithfullyFlat ((A ⊗[k] K) ⊗[A] B)
  .of_ringEquiv (Algebra.TensorProduct.comm k A K).toRingEquiv

/-- Let `k` be a field and let `A → B` be a faithfully flat map of `k`-algebras. If `B` is
geometrically regular over `k`, then so is `A`. -/
@[stacks 07NH]
theorem _root_.Algebra.IsGeometricallyRegular.of_faithfullyFlat {k : Type u} {A : Type v}
    (B : Type w)
    [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [Module.FaithfullyFlat A B] [Algebra.IsGeometricallyRegular k B] :
    Algebra.IsGeometricallyRegular k A :=
  ⟨fun _ ↦ isRegularRing_tensorProduct_of_faithfullyFlat B⟩

end DCAG.GeometricallyRegular.FlatDescent
