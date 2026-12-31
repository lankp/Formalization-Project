/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyNormal/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Logic.Equiv.PartialEquiv
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Defs

/-!
# Localizations of geometrically normal algebras

## Main results

* `Algebra.IsGeometricallyNormal.of_isLocalization`: a localization of a geometrically normal
  algebra is geometrically normal.

## References

* [Stacks 06DE](https://stacks.math.columbia.edu/tag/06DE), Lemma 10.166.3, in the section
  "Geometrically normal algebras"; geometric normality is Definition 0380, a normal ring is
  Definition 00GV, and the underlying fact that a localization of a normal ring is normal is
  Lemma 037C.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra

/-- A localization of a geometrically normal algebra over a field is geometrically normal: if `A`
is geometrically normal over the field `k` and `A'` is the localization of `A` at a submonoid
`S ⊆ A`, regarded as a `k`-algebra through `A`, then `A'` is geometrically normal over `k`. -/
@[stacks 06DE]
theorem IsGeometricallyNormal.of_isLocalization {k : Type u} {A : Type v} {A' : Type w}
    [Field k] [CommRing A] [CommRing A'] [Algebra k A] [Algebra k A'] [Algebra A A']
    [IsScalarTower k A A'] [IsGeometricallyNormal k A] (S : Submonoid A) [IsLocalization S A'] :
    IsGeometricallyNormal k A' := by
  refine ⟨fun k' _ _ ↦ ?_⟩
  let : Algebra (k' ⊗[k] A) (k' ⊗[k] A') :=
    (Algebra.TensorProduct.map (AlgHom.id k k')
      (IsScalarTower.toAlgHom k A A')).toRingHom.toAlgebra
  have htower : IsScalarTower k' (k' ⊗[k] A) (k' ⊗[k] A') := by
    apply IsScalarTower.of_algebraMap_eq'
    ext x
    simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply]
  have hloc : IsLocalization (S.map (Algebra.TensorProduct.includeRight (R := k) (A := k')))
      (k' ⊗[k] A') :=
    IsLocalization.tensorProduct_tensorProduct_right k k' S A'
      (by ext a; simp [RingHom.algebraMap_toAlgebra])
  exact (IsGeometricallyNormal.isNormalRing_tensorProduct (k := k) (A := A) k').isLocalization
    (S.map (Algebra.TensorProduct.includeRight (R := k) (A := k'))) _

end Algebra
