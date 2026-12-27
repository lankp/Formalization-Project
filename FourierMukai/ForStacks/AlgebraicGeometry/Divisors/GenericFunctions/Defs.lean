/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.GenericPoints
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.MaximallyDominating
import StacksFrontier.AlgebraicGeometry.Properties.Dimension

/-!
# Rational functions on a normal scheme and their orders

A normal scheme `W` is locally integral, but it need not be connected.  A rational function on `W`
is a family of elements of the local rings at the generic points of the irreducible components.
These local rings are the function fields of the components.  At a point `x` of codimension one of a
normal locally Noetherian scheme, the local ring is a discrete valuation ring whose fraction field
is the local ring at the generic point of the component through `x`; its valuation is the order.

## Main definitions

* `AlgebraicGeometry.Scheme.GenericFunctions`: the ring of rational functions.
* `AlgebraicGeometry.Scheme.orderAt`: the order of a rational function at a point of codimension
  one.
* `AlgebraicGeometry.Scheme.Hom.genericPullback`: the pullback of rational functions along a
  morphism which maps generic points to generic points.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 00PD.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}}

namespace Scheme

variable (W) in
/-- A rational function on a normal scheme: an element of the local ring at every generic point. -/
abbrev GenericFunctions : Type u := ∀ η : genericPoints W, W.presheaf.stalk η.1

/-- The valuation of the local ring at a point `x` of codimension one, as a homomorphism from its
fraction field, the local ring at the generic point `η` of the component of `x`. -/
noncomputable def genericOrdHom [IsNormal W] [IsLocallyNoetherian W] {η x : W}
    (hη : η ∈ genericPoints W) (h : η ⤳ x) (hx : coheight x = 1) :
    W.presheaf.stalk η →*₀ WithZero (Multiplicative ℤ) :=
  letI : Algebra (W.presheaf.stalk x) (W.presheaf.stalk η) :=
    (W.presheaf.stalkSpecializes h).hom.toAlgebra
  haveI := isFractionRing_stalk_of_mem_genericPoints hη h
  haveI : Ring.KrullDimLE 1 (W.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  letI : Field (W.presheaf.stalk η) := IsFractionRing.toField (W.presheaf.stalk x)
  Ring.ordFrac (W.presheaf.stalk x)

open scoped Classical in
/-- The order $\operatorname{ord}_P(f)$ of a rational function `f` along the prime divisor `P` with
generic point `x`.  It is zero if `x` does not have codimension one.  On a component on which
`f` is zero the value `0` is a convention, as for Mathlib's `AlgebraicGeometry.Scheme.ord`. -/
noncomputable def orderAt [IsNormal W] [IsLocallyNoetherian W] (f : W.GenericFunctions) (x : W) :
    ℤ :=
  if hx : coheight x = 1 then
    Multiplicative.toAdd ((genericOrdHom (W.componentGenericPoint x).2
      (W.componentGenericPoint_specializes x) hx (f (W.componentGenericPoint x))).unzeroD 1)
  else 0

/-- The pullback of rational functions along a morphism which maps generic points to generic
points: at a generic point $\eta$ of the source it is the map of local rings
$\mathcal{O}_{W, h(\eta)} \to \mathcal{O}_{Y, \eta}$. -/
noncomputable def Hom.genericPullback (h : Y ⟶ W) (hh : IsMaximallyDominating h) :
    W.GenericFunctions →+* Y.GenericFunctions :=
  RingHom.pi fun η ↦ (h.stalkMap η.1).hom.comp
    (Pi.evalRingHom (fun ξ : genericPoints W ↦ W.presheaf.stalk ξ.1) ⟨h η.1, hh.mapsTo η.2⟩)

end Scheme

end AlgebraicGeometry
