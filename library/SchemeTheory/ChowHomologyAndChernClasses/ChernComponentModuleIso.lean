/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ChernComponentModuleIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.Trivialization
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import SchemeTheory.Divisors.Meromorphic.SectionTransport

/-!
# The divisor of a meromorphic section is an isomorphism invariant of the module

Let `X` be an integral scheme and let `f : L ≅ N` be an isomorphism of `𝒪_X`-modules. The stalk
map of `f` at the generic point carries a meromorphic section `s ∈ L_η` to one of `N`, and the
two have the same order of vanishing along every prime divisor: a basis of `L_x` is carried to a
basis of `N_x`, the specialization maps to the generic stalk commute with the stalk maps of `f`,
so a coordinate of `s` at `x` is also a coordinate of its image, and the order of vanishing is
read off any coordinate.

Consequently `div_L(s)` and `div_N(f s)` are the same Weil divisor, and the component cycles of
`StacksFrontier.AlgebraicGeometry.Chow.ChernComponent.ComponentRule` agree.

## Main results

* `DCAG.Divisors.IsStalkBasis.mapStalkLinearMap`,
  `DCAG.Divisors.IsTrivializedNear.mapStalkLinearMap` — bases and trivializations transport.
* `DCAG.Divisors.IsCoordinateAt.mapStalkLinearMap` — coordinates transport unchanged.

## Implementation notes

The transport is along `AlgebraicGeometry.stalkLinearMap`, the stalk map of a morphism of
sheaves of modules read as a linear map over the local ring, and the only two facts used about
it are that it is bijective for an isomorphism
(`AlgebraicGeometry.bijective_stalkLinearMap`) and that it commutes with specialization
(`AlgebraicGeometry.stalkLinearMap_stalkSpecializes`). Both are already available, so nothing
here reopens the construction of the stalk map.

The companion statement for the `AlgebraicGeometry.MeromorphicSection` flavour of the order of
vanishing is `AlgebraicGeometry.orderOfVanishingMeromorphic_mapMeromorphicSection`; this file is
the same transport for the generic-stalk model that chapter 42 uses.

## References

* [Stacks Project, Tag 02SF](https://stacks.math.columbia.edu/tag/02SF)
* [Stacks Project, Tag 02SJ](https://stacks.math.columbia.edu/tag/02SJ)
* [Stacks Project, Tag 02SO](https://stacks.math.columbia.edu/tag/02SO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} (L N : X.Modules) (f : L ⟶ N)

/-- A stalk basis is carried to a stalk basis by the stalk map of an isomorphism: that map is
linear and bijective, so multiplication by the image is multiplication by the basis followed by
it. -/
theorem IsStalkBasis.mapStalkLinearMap [IsIso f] (x : X) {m : L.presheaf.stalk x}
    (hm : IsStalkBasis L x m) : IsStalkBasis N x (stalkLinearMap L N f x m) := by
  change Function.Bijective fun r : X.presheaf.stalk x ↦ r • stalkLinearMap L N f x m
  have hcomp : (fun r : X.presheaf.stalk x ↦ r • stalkLinearMap L N f x m) =
      (stalkLinearMap L N f x) ∘ fun r : X.presheaf.stalk x ↦ r • m :=
    funext fun r ↦ (map_smul (stalkLinearMap L N f x) r m).symm
  rw [hcomp]
  exact (bijective_stalkLinearMap L N f x).comp hm

/-- A module isomorphic to one trivialized near a point is trivialized near that point: the
image of a trivializing section is one, because the stalk map commutes with germs. -/
theorem IsTrivializedNear.mapStalkLinearMap [IsIso f] (x : X) (hL : IsTrivializedNear L x) :
    IsTrivializedNear N x := by
  obtain ⟨W, hxW, t, ht⟩ := hL
  refine ⟨W, hxW, f.val.app (op W) t, fun y hy ↦ ?_⟩
  rw [← stalkLinearMap_germ L N f W y hy t]
  exact (ht y hy).mapStalkLinearMap L N f y

end DCAG.Divisors

end
