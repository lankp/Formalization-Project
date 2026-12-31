/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ReducedPurelyInseparable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.AdjoinPthRoots
public import SchemeTheory.Varieties.Geometrically.Reduced
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Geometric reducedness and purely inseparable extensions

Over a field of positive characteristic, geometric reducedness at a point can be tested on finite
purely inseparable extensions, on the extension by all `p`-th roots, or on the perfect closure.

## Main results

* `AlgebraicGeometry.isGeometricallyReducedAt_tfae`: the equivalence of these conditions.

## References

* [Stacks Project, Tag 035Y](https://stacks.math.columbia.edu/tag/035Y)
-/

@[expose] public section

open CategoryTheory Limits CommRingCat

namespace AlgebraicGeometry

open scoped TensorProduct

universe u

/-- Let `k` be a field of characteristic `p > 0` and `x` a point of a scheme over `k`. The scheme is
geometrically reduced at `x` if and only if the local rings above `x` are reduced after base change
to every finite purely inseparable extension of `k`, equivalently to the extension by all `p`-th
roots, equivalently to the perfect closure. -/
@[stacks 035Y,
  ega "IV 6.7.7" "reduced: b), e), f)",
  ega "IV 4.6.1" "special case",
  ega "IV 4.6.12" "special case"]
theorem isGeometricallyReducedAt_tfae
    {k : Type u} [Field k] (p : ℕ) [CharP k p] (hp : p ≠ 0)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X) :
    [IsGeometricallyReducedAt f x,
      ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k']
          [IsPurelyInseparable k k'],
        let g : Spec (.of k') ⟶ Spec (.of k) :=
          Spec.map (CommRingCat.ofHom (algebraMap k k'))
        ∀ x' : (pullback f g : Scheme), pullback.fst f g x' = x →
          _root_.IsReduced ((pullback f g).presheaf.stalk x'),
      let g : Spec (.of (AdjoinPthRoots k)) ⟶ Spec (.of k) :=
        Spec.map (CommRingCat.ofHom (algebraMap k (AdjoinPthRoots k)))
      ∀ x' : (pullback f g : Scheme), pullback.fst f g x' = x →
        _root_.IsReduced ((pullback f g).presheaf.stalk x'),
      let g : Spec (.of (perfectClosure k (AlgebraicClosure k))) ⟶ Spec (.of k) :=
        Spec.map (CommRingCat.ofHom
          (algebraMap k (perfectClosure k (AlgebraicClosure k))))
      ∀ x' : (pullback f g : Scheme), pullback.fst f g x' = x →
        _root_.IsReduced ((pullback f g).presheaf.stalk x')].TFAE := by
  have expCharK : ExpChar k p :=
    ExpChar.prime ((CharP.char_is_prime_or_zero k p).resolve_right hp)
  have expCharPerf : ExpChar (perfectClosure k (AlgebraicClosure k)) p :=
    expChar_of_injective_algebraMap
      (algebraMap k (perfectClosure k (AlgebraicClosure k))).injective p
  let algebraKS : Algebra k ((Spec (.of k)).presheaf.stalk (f.base x)) :=
    StructureSheaf.stalkAlgebra k (f.base x)
  let algebraKX : Algebra k (X.presheaf.stalk x) :=
    ((f.stalkMap x).hom.comp
      (algebraMap k ((Spec (.of k)).presheaf.stalk (f.base x)))).toAlgebra
  have hring := Algebra.isGeometricallyReduced_tfae k p (X.presheaf.stalk x)
    (perfectClosure k (AlgebraicClosure k)) (AlgebraicClosure k)
  have hgeo := isGeometricallyReducedAt_iff_isGeometricallyReduced_stalk f x
  tfae_have 1 → 2 := fun h K _ _ _ _ ↦ h K
  tfae_have 1 → 3 := fun h ↦ h (AdjoinPthRoots k)
  tfae_have 1 → 4 := fun h ↦ h (perfectClosure k (AlgebraicClosure k))
  tfae_have 2 → 1 := by
    intro h
    apply hgeo.mpr ∘ (hring.out 1 6).mp
    intro K _ _ _ _
    exact isReduced_tensorProduct_of_forall_isReduced_stalk f x (h K)
  tfae_have 3 → 1 := fun h ↦ hgeo.mpr ((hring.out 2 6).mp
    (isReduced_tensorProduct_of_forall_isReduced_stalk f x h))
  tfae_have 4 → 1 := fun h ↦ hgeo.mpr ((hring.out 3 6).mp
    (isReduced_tensorProduct_of_forall_isReduced_stalk f x h))
  tfae_finish

end AlgebraicGeometry
