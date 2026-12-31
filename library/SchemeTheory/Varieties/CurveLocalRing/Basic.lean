/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveLocalRing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The local ring at a closed point of a curve

The local ring of a curve over a field at a closed point is a Noetherian local domain of dimension
one. For such a ring it is the same to be regular, to be normal, and to be a discrete valuation
ring.

## Main results

* `isDiscreteValuationRing_tfae_of_ringKrullDim_eq_one`: the equivalence for a Noetherian local
  domain of dimension one.
* `AlgebraicGeometry.ringKrullDim_stalk_eq_one_of_isCurve`: the local ring of a curve at a closed
  point has dimension one.
* `AlgebraicGeometry.isDiscreteValuationRing_stalk_tfae_of_isCurve`: the equivalence for this local
  ring.

## References

* [Stacks Project, Tag 0B8Y](https://stacks.math.columbia.edu/tag/0B8Y)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
* [Stacks Project, Tag 00PD](https://stacks.math.columbia.edu/tag/00PD)
-/

@[expose] public section

open CategoryTheory Order

universe u

/-- **A Noetherian local domain of Krull dimension one is regular iff normal iff a discrete
valuation ring.** This is the part of [Stacks, Tag 00PD] used by [Stacks, Tag 0B8Y]: items (3),
(5) and (1) of `isDiscreteValuationRing_tfae`, with the dimension hypothesis factored out. -/
@[ega "IV 14.5.7",
  ega "IV 21.9.8",
  ega "IV 6.7.5" "Local step",
  ega "IV 7.9.1" "Dimension-one case",
  sga "3 X 8.9" "partial",
  sga "7 IX 3.2.1" "Commutative-algebra core"]
theorem isDiscreteValuationRing_tfae_of_ringKrullDim_eq_one (A : Type u) [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] [IsDomain A] (hd : ringKrullDim A = 1) :
    List.TFAE [IsRegularLocalRing A, IsNormalRing A, IsDiscreteValuationRing A] := by
  have H := isDiscreteValuationRing_tfae A
  have h31 := H.out 3 1
  have h15 := H.out 1 5
  have h53 := H.out 5 3
  tfae_have 1 → 3 := fun h ↦ (h31.mp ⟨h, hd⟩).2
  tfae_have 3 → 2 := fun h ↦ by
    have : IsIntegrallyClosed A := (h15.mp ⟨‹IsDomain A›, h⟩).2.2.2.1
    exact IsNormalRing.of_isIntegrallyClosed A
  tfae_have 2 → 1 := fun h ↦
    (h53.mp ⟨‹IsNoetherianRing A›, ‹IsLocalRing A›, ‹IsDomain A›, h.of_isLocalRing.2, hd⟩).1
  tfae_finish

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The local ring of a curve at a closed point has dimension one. -/
theorem ringKrullDim_stalk_eq_one_of_isCurve [IsCurve k f] {x : X}
    (hx : IsClosed ({x} : Set X)) : ringKrullDim (X.presheaf.stalk x) = 1 := by
  rw [← topologicalKrullDimAt_eq_krullDimOfRing_stalk k X f x hx,
    ← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f x,
    IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)]

/-- **Items (1), (2) and (3) of [Stacks, Tag 0B8Y].** At a closed point `x` of a curve over a
field the local ring `𝒪_{X,x}` is regular if and only if it is normal if and only if it is a
discrete valuation ring. -/
@[stacks 0B8Y "(1), (2) and (3)",
  ega "II 7.4.5",
  ega "II 7.1.6" "curve stalk case",
  ega "IV 6.7.5" "partial", sga "7 IX 3.2.1" "special case"]
theorem isDiscreteValuationRing_stalk_tfae_of_isCurve [IsCurve k f] {x : X}
    (hx : IsClosed ({x} : Set X)) :
    List.TFAE [IsRegularLocalRing (X.presheaf.stalk x), IsNormalRing (X.presheaf.stalk x),
      IsDiscreteValuationRing (X.presheaf.stalk x)] := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact isDiscreteValuationRing_tfae_of_ringKrullDim_eq_one _
    (ringKrullDim_stalk_eq_one_of_isCurve k f hx)

end AlgebraicGeometry

end
