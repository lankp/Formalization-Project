/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SupportedOnComplement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisPushforward
import Preliminaries.Tags.StacksAttribute

/-!
# Derived objects supported on the complement of the open subspace of an elementary square

Let `(U ⊆ X, j : V ⟶ X)` be an elementary distinguished square of algebraic spaces over a
scheme `S`, let `P = U ×_X V` be its intersection and set `T = |X| \ |U|`.  Stacks 08GG says
that

1. an object `E` of `D(𝒪_X)` supported on `T` satisfies (a) `E ⟶ Rj_*(E|_V)` and (b)
   `j_!(E|_V) ⟶ E` are isomorphisms, and
2. an object `F` of `D(𝒪_V)` supported on `j^{-1}T` satisfies (a) `F ⟶ (j_!F)|_V`, (b)
   `(Rj_*F)|_V ⟶ F` and (c) `j_!F ⟶ Rj_*F` are isomorphisms.

Part (1) is the source's own two-line deduction from the two Mayer–Vietoris statements of the
section: `E` supported on `T` has `E|_U = 0` and `E|_P = 0`, so in the extension-by-zero
triangle of Stacks 08GV part (2) the first term and the `U`-summand of the second vanish, and
in the direct-image triangle of Stacks 08GW part (2) the third term and the `U`-summand of the
second vanish.  Both deductions are carried out below.

For part (2) this file proves the passage from clauses (a) and (b), and from clause (1)(a) at
the two objects `j_!F` and `Rj_*F`, to clause (c).

The deductions here take their inputs (the Mayer–Vietoris statements, the vanishing of the
restrictions of a supported object, the other clauses) as explicit arguments.  All of those
inputs are theorems of the library, and every clause of Stacks 08GG is proved unconditionally,
and registered, in
`AlgebraicSpace/DerivedCategoriesOfSpaces/SupportedOnComplementClauses.lean`
(see `AlgebraicGeometry.Space.isIso_of_cohomologySupportedOn_edsEtale` there for all five
clauses together), in
`StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SupportedExtensionByZero.lean`
and in `StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SupportedPushforwardPerfect.lean`.

## Main definitions

* `AlgebraicGeometry.Space.edsComplementPoints` is the set `T = |X| \ |U|` of points, the
  complement of the range of the map on points of the inclusion of the open subspace.  It is
  the set whose reduced closed subspace the last field of
  `AlgebraicGeometry.Space.IsElementaryDistinguishedSquare` refers to.

## Implementation notes

*The support predicate.*  "Supported on `T`" is
`AlgebraicGeometry.Space.CohomologySupportedOn` of Stacks 08GF, which asks that every
cohomology sheaf `Hⁱ(E)` have `AlgebraicGeometry.Space.supportOfSheaf` contained in `T`.  No
new predicate is introduced.

*The restriction vanishings.*  The source passes from "`E` is supported on `T`" to
"`E|_U = 0`" by `Hⁱ(E|_U) = Hⁱ(E)|_U` and the vanishing of a sheaf with empty support, Stacks
04K5.  The deductions here take that implication as the argument `hvan`, stated for every
étale morphism whose points land in `|U|`; it is a theorem of the library,
`AlgebraicGeometry.Space.isZero_etaleModulePullback_mapDerivedCategory_of_range_subset`.
Applying `hvan` to the open immersion and to the morphism out of the intersection gives exactly
the source's `E|_U = 0` and `E|_P = 0`; the containment of point sets is immediate for the
first and is functoriality of `AlgebraicGeometry.Space.pointsMap` for the second.

*Why clause (1)(a) is existential.*  `AlgebraicGeometry.Space.`
`exists_mem_distTriang_edsDerivedRestrictPushMayerVietoris`, the library's Stacks 08GW
part (2), quantifies the four maps of its triangle existentially, as the source does; the
canonical derived unit `E ⟶ Rj_{V,*}(E|_V)` is the map its proof term constructs but is not
exposed by its statement.  So what is proved here is that *some* map `E ⟶ Rj_{V,*}(E|_V)` is
an isomorphism, that is `E ≅ Rj_{V,*}(E|_V)`.  The statement about the canonical unit is
`AlgebraicGeometry.Space.isIso_derivedUnit_edsDerivedRestrictPushEtale_of_cohomologySupportedOn`
(at the chosen total right derived functors) and
`AlgebraicGeometry.Space.isIso_unit_derivedRestrict_of_cohomologySupportedOn` (at any right
adjoint of derived restriction).

*The derived direct images of a vanishing restriction.*  `R_U` and `R_P` are right derived
functors of the composites `j_{Y,*}((-)|_Y)`, not of `j_{Y,*}` alone, so `R_U E = 0` does not
follow formally from `E|_U = 0`; the source's step uses that restriction needs no derivation,
which is `AlgebraicGeometry.Space.isIso_etaleModulePullback_derivedUnit` together with the
composition of derived functors of Stacks 08GE.  The deduction here takes the two vanishings as
the arguments `hRUzero` and `hRPzero`, stated as implications from the restriction vanishings
that `hvan` produces; at the chosen total right derived functors they are
`AlgebraicGeometry.Space.isZero_totalRightDerived_etaleRestrictPush_of_isZero`.

*Extension by zero and the derived adjunctions enter as data*, exactly as in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/Perfect/MayerVietoris.lean` and in
Stacks 08HA: a
functor together with an adjunction exhibiting it as an adjoint of restriction determines the
functor up to a unique compatible isomorphism, so it pins both `j_!` and `Rj_*` and all four
of the unit and counit maps that the clauses of the source are about.  For clause (2)(c) the
adjunctions are taken on the unbounded derived categories, which is where the source's
comparison `j_!F ⟶ Rj_*F` lives; the source asserts it only for supported `F`, and indeed a
normalized comparison on all of `D(𝒪_V)` need not exist for a nonseparated étale `j`.

*Clauses (2)(a) and (2)(b).*  The source proves them by a base change of the square to `V`,
where `j` acquires a section.  The library proves them without that reduction:
`j_!F` is supported on `T` (Stacks 08HA), so clause (1)(b) at `j_!F`, the triangle identity
and the conservativity of `j_!` give clause (2)(a), and clause (1)(a) at `j_!F` then gives
clause (2)(b); see
`AlgebraicSpace/DerivedCategoriesOfSpaces/SupportedOnComplementClauses.lean`.

## References

* [Stacks Project, Tag 08GG](https://stacks.math.columbia.edu/tag/08GG)
* [Stacks Project, Tag 08GF](https://stacks.math.columbia.edu/tag/08GF)
* [Stacks Project, Tag 08GM](https://stacks.math.columbia.edu/tag/08GM)
* [Stacks Project, Tag 08GV](https://stacks.math.columbia.edu/tag/08GV)
* [Stacks Project, Tag 08GW](https://stacks.math.columbia.edu/tag/08GW)
* [Stacks Project, Tag 08HA](https://stacks.math.columbia.edu/tag/08HA)
* [Stacks Project, Tag 04K5](https://stacks.math.columbia.edu/tag/04K5)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Pretriangulated

universe v₁ v₂ u₁ u₂ u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

/-- The set `T = |X| \ |U|` of points of an algebraic space `X` outside an open subspace `U`:
the complement of the range of the map on points of the inclusion `U.ι`.

This is the set on which the last field of
`AlgebraicGeometry.Space.IsElementaryDistinguishedSquare` asks the étale morphism of the
square to be an isomorphism, and it is the `T` of Stacks 08GG. -/
def edsComplementPoints {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (Uo : Subfunctor X) :
    Set (points B S hS X) :=
  (Set.range (pointsMap B S hS Uo.toFunctor Uo.ι))ᶜ

section Square

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- The points of the open subspace of an elementary distinguished square are exactly the
points of `W` outside `T = |W| \ |U|`: the map on points of `AlgebraicGeometry.Space.edsOpenHom`
is the map on points of the inclusion `U.ι`. -/
theorem range_pointsMap_edsOpenHom :
    Set.range (pointsMap B S hS (edsOpen B S hS hsq).1 (edsOpenHom B S hS hsq).hom) =
      Set.range (pointsMap B S hS Uo.toFunctor Uo.ι) :=
  rfl

/-- The points of the intersection `U ×_W V` of an elementary distinguished square land in the
open subspace: its morphism to `W` factors through the open immersion by definition, and the
map on points of a composite is the composite of the maps on points. -/
theorem range_pointsMap_edsInterHom_subset :
    Set.range (pointsMap B S hS (edsInter B S hS hsq).1 (edsInterHom B S hS hsq).hom) ⊆
      Set.range (pointsMap B S hS Uo.toFunctor Uo.ι) := by
  have h : (edsInterHom B S hS hsq).hom =
      (edsFst B S hS hsq).hom ≫ (edsOpenHom B S hS hsq).hom := rfl
  rw [h, pointsMap_comp]
  exact Set.range_comp_subset_range _ _

end Square

section SupportedComparison

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
  [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (smallEtaleRingedSite B S hS (edsEtale B S hS hsq).1
    (edsEtale B S hS hsq).2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS (edsEtale B S hS hsq).1
    (edsEtale B S hS hsq).2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {shriekD RpushD : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1
      (edsEtale B S hS hsq).2) ⥤ DerivedCategory (Modules.{u, u} B S hS W.1 W.2)}
  (adjShriek : shriekD ⊣ (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory)
  (adjPush : (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory ⊣ RpushD)

/-- The set `j^{-1}T` of points of the étale algebraic space of an elementary distinguished
square lying over `T = |X| \ |U|`. -/
def edsEtalePreimageComplementPoints :
    Set (points B S hS (edsEtale B S hS hsq).1) :=
  pointsMap B S hS (edsEtale B S hS hsq).1 (edsEtaleHom B S hS hsq).hom ⁻¹'
    edsComplementPoints B S hS Uo

end SupportedComparison

end AlgebraicGeometry.Space

end
