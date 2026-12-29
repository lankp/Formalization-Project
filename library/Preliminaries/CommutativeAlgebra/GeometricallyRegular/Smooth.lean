/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyRegular/Smooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.RegularRing

@[expose] public section

universe u v w

/-!
# Geometric regularity ascends along a smooth map of algebras

Let `k` be a field and let `A → B` be a smooth map of `k`-algebras. If `A` is geometrically regular
over `k`, then so is `B`.

## Main results

* `Algebra.IsGeometricallyRegular.of_smooth`: a smooth algebra over a geometrically
  regular `k`-algebra is geometrically regular over `k`.
* `Algebra.IsGeometricallyRegular.of_smooth`: the same statement, in the namespace `Algebra`.

## References

* [Stacks 07QF](https://stacks.math.columbia.edu/tag/07QF)
-/

open scoped TensorProduct

@[expose] public section

namespace DCAG.GeometricallyRegular.SmoothAscent

section BaseChangeComp

variable (k A B K : Type*) [CommSemiring k] [CommSemiring A] [CommSemiring B] [CommSemiring K]
  [Algebra k A] [Algebra k B] [Algebra k K] [Algebra A B] [IsScalarTower k A B]

/-- Extending the scalars of `B` from `A` to `A ⊗[k] K` gives the base change of `B` from `k` to
`K`: the isomorphism of `k`-algebras `(A ⊗[k] K) ⊗[A] B ≃ₐ[k] K ⊗[k] B`. -/
private def baseChangeCompAlgEquiv : ((A ⊗[k] K) ⊗[A] B) ≃ₐ[k] (K ⊗[k] B) :=
  (((Algebra.TensorProduct.comm A (A ⊗[k] K) B).trans
        (Algebra.TensorProduct.cancelBaseChange k A A B K)).restrictScalars k).trans
    (Algebra.TensorProduct.comm k B K)

end BaseChangeComp

/-- Regularity of a base change ascends along a smooth map: if `A → B` is a smooth map of
`k`-algebras and `K` is a `k`-algebra with `K ⊗[k] A` regular, then `K ⊗[k] B` is regular. -/
private theorem isRegularRing_tensorProduct_of_smooth {k : Type*} (A : Type*) {B K : Type*}
    [CommRing k] [CommRing A] [CommRing B] [CommRing K] [Algebra k A] [Algebra k B] [Algebra k K]
    [Algebra A B] [IsScalarTower k A B] [Algebra.Smooth A B] [IsRegularRing (K ⊗[k] A)] :
    IsRegularRing (K ⊗[k] B) :=
  have : IsRegularRing (A ⊗[k] K) :=
    .of_ringEquiv (Algebra.TensorProduct.comm k K A).toRingEquiv
  have : IsRegularRing ((A ⊗[k] K) ⊗[A] B) := Algebra.isRegularRing_of_smooth (A ⊗[k] K) _
  .of_ringEquiv (baseChangeCompAlgEquiv k A B K).toRingEquiv

/-- **Geometric regularity ascends along smooth maps of algebras.** Let `k` be a field and let
`A → B` be a smooth map of `k`-algebras. If `A` is geometrically regular over `k`, then so is
`B`. -/
@[stacks 07QF "The source's smooth `k`-algebra map `A → B` is `Algebra A B` with \
  `IsScalarTower k A B` and `Algebra.Smooth A B`, the latter being `(algebraMap A B).Smooth` by \
  `RingHom.smooth_algebraMap` and being Definition 00T2; geometric regularity \
  is `Algebra.IsGeometricallyRegular` (Definition 0382), which already implies the Noetherianness \
  Definition 0382 assumes. Named after the sibling 07NH, \
  `IsGeometricallyRegular.of_faithfullyFlat`. See the module docstring."]
public theorem _root_.Algebra.IsGeometricallyRegular.of_smooth {k : Type u} (A : Type v)
    {B : Type w}
    [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [Algebra.Smooth A B] [Algebra.IsGeometricallyRegular k A] :
    Algebra.IsGeometricallyRegular k B :=
  ⟨fun _ ↦ isRegularRing_tensorProduct_of_smooth A⟩

end DCAG.GeometricallyRegular.SmoothAscent

end

@[expose] public section

namespace Algebra

end Algebra

end
