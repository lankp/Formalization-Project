module

public import StacksFrontier.Homology.KFlat.Closure
public import StacksFrontier.Homology.Tor.DerivedTensor

/-!
# The compatibility of the comparison of a derived tensor product datum over a ring with shifts

Let `R` be a commutative ring and `T` a derived tensor product datum on `D(R)`
(`CochainComplex.DerivedTensor.DerivedTensorProduct`, Stacks 064M): a bifunctor `tensor`, the
comparison `K ⊗^L L ≅ K ⊗ L` with the total tensor complex for K-flat complexes `K` and `L`, and
commutations `commShift_left`, `commShift_right` of `tensor` with the shifts in each variable.
The total tensor complex commutes with the shifts in each variable by Mathlib's
`CategoryTheory.Functor.map₂CochainComplex`, with the sign `(-1)^{pq}` of More on Algebra,
Section 0FNG on the second variable. The condition stated here is that the comparison commutes
with these shifts, at every pair of K-flat complexes (a translate of a K-flat complex is K-flat,
`CochainComplex.KFlat.kFlat_shift`). Nothing in the other fields of a datum forces it.

## Main definitions

* `CochainComplex.DerivedTensor.DerivedTensorProduct.ComparisonCommShift`: the condition, in the
  first variable (`left`) and in the second (`right`).

## References

* [Stacks Project, Tag 064M](https://stacks.math.columbia.edu/tag/064M)
* [Stacks Project, Tag 0FNG](https://stacks.math.columbia.edu/tag/0FNG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace CochainComplex.DerivedTensor.DerivedTensorProduct

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]

/-- **The comparison of a datum commutes with the shifts in each variable**: for K-flat
complexes `K`, `L` and `n : ℤ`, the comparison at `(K[n], L)` (respectively `(K, L[n])`), read
through the commutation of `Q` with the shift, followed by the commutation of the total tensor
complex with the shift, is the commutation of `tensor` with the shift followed by the shifted
comparison at `(K, L)`. -/
structure ComparisonCommShift (T : DerivedTensorProduct R) : Prop where
  /-- The comparison commutes with the shift in the first variable. -/
  left (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : CochainComplex.KFlat.{u, u} K)
      (hL : CochainComplex.KFlat.{u, u} L) (n : ℤ) :
    (T.tensor.map ((DerivedCategory.Q.commShiftIso n).inv.app K)).app (DerivedCategory.Q.obj L) ≫
        (T.comparison (K⟦n⟧) L (CochainComplex.KFlat.kFlat_shift.{u, u} K hK n) hL).hom ≫
        DerivedCategory.Q.map
          ((((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.flip.obj L).commShiftIso
            n).hom.app K) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app (K ⊗ L) =
      ((T.tensor.flip.obj (DerivedCategory.Q.obj L)).commShiftIso n).hom.app
          (DerivedCategory.Q.obj K) ≫
        (T.comparison K L hK hL).hom⟦n⟧'
  /-- The comparison commutes with the shift in the second variable. -/
  right (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : CochainComplex.KFlat.{u, u} K)
      (hL : CochainComplex.KFlat.{u, u} L) (n : ℤ) :
    (T.tensor.obj (DerivedCategory.Q.obj K)).map ((DerivedCategory.Q.commShiftIso n).inv.app L) ≫
        (T.comparison K (L⟦n⟧) hK (CochainComplex.KFlat.kFlat_shift.{u, u} L hL n)).hom ≫
        DerivedCategory.Q.map
          ((((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj K).commShiftIso
            n).hom.app L) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app (K ⊗ L) =
      ((T.tensor.obj (DerivedCategory.Q.obj K)).commShiftIso n).hom.app
          (DerivedCategory.Q.obj L) ≫
        (T.comparison K L hK hL).hom⟦n⟧'

end CochainComplex.DerivedTensor.DerivedTensorProduct
