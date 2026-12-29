/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/CartierWeilDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.CartierDivisor
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Localization.FractionRing
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Topology.Sheaves.CommRingCat
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import SchemeTheory.Divisors.EffectiveCartierWeilDivisor
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ExtensionByInitial
public import Mathlib.Topology.Sheaves.LocallySurjective
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Weil divisor of a Cartier divisor

Let `X` be a Noetherian integral scheme and let `τ` be a Cartier divisor on `X`, that is a global
section of the quotient sheaf `𝒦_X^* / 𝒪_X^*`.  The *Weil divisor of `τ`* is the formal sum
`Σ v_Z(τ) [Z]` over the prime divisors of `X`, where the coefficient at `Z` with generic point `ξ`
is

* `v_Z(τ) = 0` when the germ of `τ` at `ξ` is zero, and
* `v_Z(τ) = length (𝒪_{X, ξ} / (a)) - length (𝒪_{X, ξ} / (b))` when `τ` is represented near `ξ`
  on an affine open `U` by the fraction `a / b` of two regular functions on `U`.

Both clauses are instances of one formula: the stalk of `𝒦_X^* / 𝒪_X^*` at `ξ` maps to `ℤ` by the
order of vanishing of the function field, and the coefficient is the image of the germ of `τ`
under that map.  The coefficient family is finitely supported, so it is a Weil divisor.

## Main definitions

* `AlgebraicGeometry.cartierMultiplicity` is the order `v_Z(τ)`, as an integer.
* `AlgebraicGeometry.rawUnitGroupQuotientMap` is the projection of the unit-group presheaf of a
  sheaf of commutative rings onto the quotient sheaf, before sheafifying the source.

## Main results

* `AlgebraicGeometry.cartierWeilDivisor_apply`,
  `AlgebraicGeometry.cartierWeilDivisor_apply_of_germ_eq_zero` and
  `AlgebraicGeometry.cartierWeilDivisor_apply_of_local_eq` identify the coefficients of `[τ]`,
  the last two being the two clauses of the definition.

## Implementation notes

The order function `v_Z` of Tag 02AR part (8) is the order of vanishing of an element of the
function field at a codimension-one point, which is Mathlib's `AlgebraicGeometry.Scheme.ord`,
built on `Ring.ordFrac`.  It is *not* the order function of part (5), which is `Ring.ord` of
Tag 02MD applied to a principal stalk ideal, nor
`AlgebraicGeometry.orderOfVanishingAtPrimeDivisor`, which is the order of a section of an
invertible sheaf along a prime divisor.  The bridge between the two descriptions of `v_Z` at a
single point is `AlgebraicGeometry.ord_algebraMap_stalk`, which is Tag 02MD read at a point.

The map from the stalk of `𝒦_X^* / 𝒪_X^*` to `ℤ` is assembled by descent: the stalk functor
preserves cokernels, the unit-group presheaf of the sheaf of total quotient rings maps to the
units of the function field, and the order of a unit of the structure sheaf is zero, so the order
factors through the cokernel.  The comparison between the stalk of a presheaf and the stalk of
its sheafification is the existing `stalkSheafifyIso`, which is reused rather than
re-coined, together with the description of its forward map added beside it; the provider
`TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso` is a theorem rather than an instance, so
`inv` cannot synthesize it and a local instance over a `let`-bound morphism does not match.
Having the isomorphism and its forward map under names is what lets the cancellations in
`AlgebraicGeometry.totalQuotientStalkToFunctionField_comp` and
`AlgebraicGeometry.rawUnitGroupQuotientMap_stalk_order` be supplied as terms.

Finite support needs no hypothesis beyond `X` being Noetherian and integral.  A prime divisor with
a nonzero coefficient has its generic point outside the intersection of the nonvanishing loci of a
local numerator and denominator; that intersection is a nonempty open of an irreducible space, so
its complement is a proper closed subset, and
`AlgebraicGeometry.PrimeDivisor.finite_setOf_genericPoint_mem` bounds the prime divisors whose
generic point lies in such a subset.  That lemma generalises the corresponding step for effective
Cartier divisors in
`AlgebraicGeometry.effectiveCartierMultiplicity_support_finite`, which could be derived from it.

A Weil divisor is the library's `AlgebraicGeometry.WeilDivisor`, a locally finite coefficient
family; `AlgebraicGeometry.weilDivisorEquivFinsupp` identifies it with the finite formal linear
combinations, and `weilDivisorEquivFinsupp_cartierWeilDivisor` reads the construction below in
that form.

## References

* [Stacks Project, Tag 02AR](https://stacks.math.columbia.edu/tag/02AR)
* [Stacks Project, Tag 0BE2](https://stacks.math.columbia.edu/tag/0BE2)
* [Stacks Project, Tag 02MD](https://stacks.math.columbia.edu/tag/02MD)
* [Stacks Project, Tag 02OV](https://stacks.math.columbia.edu/tag/02OV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Cohomology.Generators (unitsAddCommGrpFunctor)
open TopCat.Presheaf.ExtensionByInitial (stalkSheafifyIso)

universe u

namespace AlgebraicGeometry

attribute [local instance] hasSheafifyAddCommGrpCat

section UnitGroupStalk

variable {X : TopCat.{u}}

/-! ### The stalks of the unit-group presheaves -/

/-- The projection of the unit-group *presheaf* of the target onto the quotient *sheaf*: the
sectionwise cokernel projection followed by the sheafification unit. -/
def rawUnitGroupQuotientMap {F G : TopCat.Sheaf CommRingCat.{u} X} (f : F ⟶ G) :
    unitGroupPresheaf G ⟶ (unitGroupQuotientSheaf f).presheaf :=
  cokernel.π (unitGroupMap f) ≫
    toSheafify (Opens.grothendieckTopology X) (cokernel (unitGroupMap f))

/-! ### The local presentation of a Cartier divisor -/

/-- The sheafification unit of a presheaf of abelian groups on a topological space is locally
surjective: it is surjective on stalks. -/
theorem isLocallySurjective_toSheafify_addCommGrpCat (F : TopCat.Presheaf AddCommGrpCat.{u} X) :
    TopCat.Presheaf.IsLocallySurjective (toSheafify (Opens.grothendieckTopology X) F) :=
  (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mpr fun y => by
    have hiso := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{u} F
    have hepi : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
        (toSheafify (Opens.grothendieckTopology X) F)) := by
      have := hiso
      infer_instance
    exact (AddCommGrpCat.epi_iff_surjective _).mp hepi

end UnitGroupStalk

section Order

variable {X : Scheme.{u}}

/-! ### The order of a germ of a regular function -/

/-- Restricting a unit of the sheaf of total quotient rings whose image in the quotient sheaf is
the restriction of a Cartier divisor `τ` gives a unit whose image is again the restriction of
`τ`. -/
theorem rawUnitGroupQuotientMap_app_map_eq {U V : X.Opens} (hUV : U ≤ V) (τ : X.CartierDivisor)
    {v : (unitGroupPresheaf X.totalQuotientSheaf).obj (op V)}
    (hv : (rawUnitGroupQuotientMap X.toTotalQuotientSheaf).app (op V) v =
      (unitGroupQuotientSheaf X.toTotalQuotientSheaf).presheaf.map
        (homOfLE (show V ≤ ⊤ from le_top)).op τ) :
    (rawUnitGroupQuotientMap X.toTotalQuotientSheaf).app (op U)
        ((unitGroupPresheaf X.totalQuotientSheaf).map (homOfLE hUV).op v) =
      (unitGroupQuotientSheaf X.toTotalQuotientSheaf).presheaf.map
        (homOfLE (show U ≤ ⊤ from le_top)).op τ := by
  have hnat : (rawUnitGroupQuotientMap X.toTotalQuotientSheaf).app (op U)
        ((unitGroupPresheaf X.totalQuotientSheaf).map (homOfLE hUV).op v) =
      (unitGroupQuotientSheaf X.toTotalQuotientSheaf).presheaf.map (homOfLE hUV).op
        ((rawUnitGroupQuotientMap X.toTotalQuotientSheaf).app (op V) v) :=
    ConcreteCategory.congr_hom
      ((rawUnitGroupQuotientMap X.toTotalQuotientSheaf).naturality (homOfLE hUV).op) v
  have hcomp : (homOfLE (show V ≤ ⊤ from le_top)).op ≫ (homOfLE hUV).op =
      (homOfLE (show U ≤ ⊤ from le_top)).op := Subsingleton.elim _ _
  have hmc := ConcreteCategory.congr_hom
    ((unitGroupQuotientSheaf X.toTotalQuotientSheaf).presheaf.map_comp
      (homOfLE (show V ≤ ⊤ from le_top)).op (homOfLE hUV).op) τ
  rw [hnat, hv]
  exact (((congrArg (fun m => (unitGroupQuotientSheaf X.toTotalQuotientSheaf).presheaf.map m τ)
    hcomp).symm.trans hmc).trans (CategoryTheory.comp_apply _ _ τ)).symm

end Order

end AlgebraicGeometry

end
