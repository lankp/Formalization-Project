/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/CartierDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Torsors.GeneratorsOfARankOneModule
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient

/-!
# Cartier divisors and the unit-sheaf sequence of the total quotient sheaf

For a sheaf of commutative rings `O` on a topological space, the groups of units of its rings
of sections form a presheaf of abelian groups, written additively.  A morphism of sheaves of
rings induces a morphism of these presheaves, and sheafifying gives the *unit-group sheaf*
`O^*`.  When the morphism is a monomorphism the resulting sequence of unit-group sheaves is
short exact, with the quotient the sheafification of the sectionwise cokernel.

Applied to the canonical morphism `𝒪_X ⟶ 𝒦_X` from the structure sheaf of a scheme to its
sheaf of total quotient rings, this is the short exact sequence

`0 ⟶ 𝒪_X^* ⟶ 𝒦_X^* ⟶ 𝒦_X^*/𝒪_X^* ⟶ 0`

and a *Cartier divisor* on `X` is a global section of the quotient `𝒦_X^*/𝒪_X^*`.

## Main definitions

* `AlgebraicGeometry.unitGroupPresheaf`: the presheaf of unit groups of a sheaf of rings.
* `AlgebraicGeometry.unitGroupMap`, `AlgebraicGeometry.unitGroupSheafMap`: the induced maps.
* `AlgebraicGeometry.unitGroupQuotientSheaf`, `AlgebraicGeometry.unitGroupQuotientMap`: the
  quotient by the image, and the projection onto it.
* `AlgebraicGeometry.Scheme.CartierDivisor`: the Cartier divisors of a scheme.

## Implementation notes

The functor taking a commutative ring to its group of units, written additively, is
`DCAG.Cohomology.Generators.unitsAddCommGrpFunctor`.  The unit-group sheaf of this file is for
an arbitrary sheaf of commutative rings on a topological space, where
`DCAG.Cohomology.Generators.unitsSheaf` is for the structure sheaf of a ringed space and
`AlgebraicGeometry.RingedSite.unitsSheaf` for the structure sheaf of a ringed site; the sequence
is needed at the sheaf of total quotient rings, which is not the structure sheaf of either.

Unit groups are written additively so that the quotient can be formed in an abelian category;
the underlying elements are unchanged.  Monomorphy of the map on unit groups is checked
sectionwise and reduces to injectivity of `Units.map` along an injective ring map, and short
exactness is the image of the presheaf-level cokernel sequence under sheafification, which is
exact because sheafification preserves finite limits and finite colimits.

## References

* [Stacks Project, Tag 02AR](https://stacks.math.columbia.edu/tag/02AR)
* [Stacks Project, Tag 01X4](https://stacks.math.columbia.edu/tag/01X4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

variable {X : TopCat.{u}}

/-- Sheaves of abelian groups on a topological space admit sheafification. -/
local instance hasSheafifyAddCommGrpCat (Y : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite _ _

/-- The presheaf of unit groups of a sheaf of commutative rings, written additively. -/
abbrev unitGroupPresheaf (F : TopCat.Sheaf CommRingCat.{u} X) :
    (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  F.obj ⋙ DCAG.Cohomology.Generators.unitsAddCommGrpFunctor

/-- The map of unit-group presheaves induced by a morphism of sheaves of commutative rings. -/
def unitGroupMap {F G : TopCat.Sheaf CommRingCat.{u} X} (f : F ⟶ G) :
    unitGroupPresheaf F ⟶ unitGroupPresheaf G :=
  Functor.whiskerRight f.hom DCAG.Cohomology.Generators.unitsAddCommGrpFunctor

/-- The quotient of the unit-group sheaf of the target by the image of the unit-group sheaf of
the source: the sheafification of the sectionwise cokernel. -/
def unitGroupQuotientSheaf {F G : TopCat.Sheaf CommRingCat.{u} X} (f : F ⟶ G) :
    TopCat.Sheaf AddCommGrpCat.{u} X :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (cokernel (unitGroupMap f))

/-- **Stacks 02AR part (7).** A Cartier divisor on a scheme is a global section of the quotient
sheaf `𝒦_X^*/𝒪_X^*`. -/
@[stacks 02AR "cartier_divisor"]
abbrev Scheme.CartierDivisor (Y : Scheme.{u}) : Type u :=
  (unitGroupQuotientSheaf Y.toTotalQuotientSheaf).obj.obj (op ⊤)

end AlgebraicGeometry

end
