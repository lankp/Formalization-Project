/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Topologies/SpacesEtaleStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleLocalization
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.BigEtaleStructureSheaf
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import Preliminaries.ModulesOnSites.RingedToposHom

/-!
# The structure sheaf on the spaces-étale site of an algebraic space

Let `X` be an algebraic space over a scheme `S`. Its *spaces-étale* site of Stacks 03G0 is the
category of algebraic spaces étale over `X`, with the jointly point-surjective families as its
coverings. This file proves that the presheaf assigning to such an object the ring `Γ(U, 𝒪_U)`
of global regular functions on its underlying algebraic space is a sheaf, and packages it as
the structure sheaf of that site.

The argument is the one that works on the big étale site, run on the smaller site. Global
regular functions on an algebraic space are its morphisms to the affine line
(`AlgebraicGeometry.Space.globalFunctionsHomEquiv`), so the structure presheaf is the presheaf
represented by the affine line, and the sheaf condition is subcanonicity. Morphisms into a
*representable* algebraic space descend along an étale covering of algebraic spaces by
`AlgebraicGeometry.Space.existsUnique_desc_of_etaleCovering_representable`, which needs no
input from Stacks 0APL; and a jointly point-surjective family in the spaces-étale site *is* an
étale covering, because a morphism between two algebraic spaces étale over `X` is étale.

Unlike the big étale site of Stacks 0DBX, the spaces-étale site needs no choice of a set-sized
collection of coverings, so nothing here is indexed by an
`AlgebraicGeometry.BigEtaleSpaceSite`: the statements are about `B`, `S`, `hS` and `X` alone.

The structure sheaf is then shown to be compatible with étale localization: for an étale
morphism `f : X ⟶ Y` of algebraic spaces, the equivalence of Stacks 04LY between the
spaces-étale site of `X` and the localization `Y_{spaces,étale}/X` of the spaces-étale site of
`Y` carries the restriction of `𝒪_Y` to `𝒪_X`, so the two ringed sites
`(X_{spaces,étale}, 𝒪_X)` and `(Y_{spaces,étale}/X, 𝒪_Y|_{Y_{spaces,étale}/X})` are identified.

## Main results

* `AlgebraicGeometry.Space.SpacesEtale.isEtale_toSpaces_map`: a morphism of the spaces-étale
  site is étale as a morphism of algebraic spaces.

## Implementation notes

**The structure sheaf itself carries no Stacks attribute, deliberately.** What is proved about
it is content of Stacks 0DF9, a *remark* of Chapter 73 (Topologies on Algebraic Spaces), which is
not registered here. Those declarations are untagged helpers, and a formalization of Stacks 0DF9
should be built from them rather than duplicating them. Stacks 04LZ, by
contrast, is an equation of Chapter 66 and is carried here, since its content beyond the
identification of sites of Stacks 04LY is exactly a statement about the structure sheaf.

An identification of ringed sites cannot be an equality in Lean, because the two underlying
categories `SpacesEtale B S hS X` and `Over (etaleObject B S hS f hf)` are different types; it
is presented, as the source presents a morphism of ringed topoi, by a continuous functor
between the underlying sites together with a map of structure sheaves, i.e. by an
`AlgebraicGeometry.RingedToposSiteHom`. That notion constrains only the universe of the
sections of the two structure sheaves and leaves the object and morphism universes of the two
sites independent, whereas `AlgebraicGeometry.RingedSite.Hom` would in addition force the
objects and the morphisms of both sites into a single universe. The *comparison of structure
sheaves* is nevertheless a genuine equality of sheaves, since the underlying algebraic space of
an object is unchanged by the localization equivalence, on the nose.

The chosen fibre product of two objects of the spaces-étale site is again étale over `X` and
is therefore an object of that site. The private `pbSpace` below packages it with its two
projections, and those projections are *the chosen* pullback projections of
`AlgebraicGeometry.AlgebraicSpaces.fiberProduct` — their images under
`AlgebraicGeometry.Space.SpacesEtale.toSpaces` are `pbP₁` and `pbP₂` by definition. That is
what the descent lemma asks for: the compatibility hypothesis of
`AlgebraicGeometry.Space.existsUnique_desc_of_etaleCovering_representable` is stated at that
particular fibre product, not at an arbitrary cone, so the general compatibility of the
family is applied at `pbSpace` and lands on the nose.

`structureSheaf_obj` and `structureSheaf_map` have no consumer in this file, deliberately:
they are the rewriting interface a ringed-site comparison needs, and they are the two `simp`
lemmas Stacks 0DF9 states alongside the structure sheaf.

## References

* [Stacks Project, Tag 0DF9](https://stacks.math.columbia.edu/tag/0DF9)
* [Stacks Project, Tag 03G0](https://stacks.math.columbia.edu/tag/03G0)
* [Stacks Project, Tag 041E](https://stacks.math.columbia.edu/tag/041E)
* [Stacks Project, Tag 04LY](https://stacks.math.columbia.edu/tag/04LY)
* [Stacks Project, Tag 04LZ](https://stacks.math.columbia.edu/tag/04LZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space.SpacesEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for pullbacks in this presheaf category exceeds the default limit
/-- Presheaves of types on the big fppf site of `S` have pullbacks. Recorded here because
instance search for it times out at the default budget under this file's imports. -/
private instance hasPullbacksPresheaf : HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  inferInstance

/-- Any cospan of presheaves of types on the big fppf site of `S` has a limit, read off
`hasPullbacksPresheaf` so that instance search does not have to find it. -/
private instance (priority := high) hasLimitCospanPresheaf
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ H) (g : G ⟶ H) :
    HasLimit (cospan f g) :=
  (hasPullbacksPresheaf B S hS).has_limit (cospan f g)

/-! ### Morphisms of the spaces-étale site -/

/-- A morphism of the spaces-étale site of `X` is étale as a morphism of algebraic spaces:
both its source and its target are étale over `X`, and étaleness cancels. -/
theorem isEtale_toSpaces_map {A C : SpacesEtale B S hS X} (c : A ⟶ C) :
    IsEtale B S hS ((toSpaces B S hS X).map c).hom := by
  exact isEtale_of_isEtale_over B S hS
    ((toSpaces B S hS X).obj A).property
    ((toSpaces B S hS X).obj C).property X.property
    ((toSpaces B S hS X).map c).hom
    ((inclusion B S hS X).obj A).hom.hom
    ((inclusion B S hS X).obj C).hom.hom
    A.property C.property (congrArg (fun k => k.hom) (Over.w ((inclusion B S hS X).map c)))

/-- The structure morphism over `X` of the source of a morphism of the spaces-étale site
factors through that of its target. -/
theorem toSpaces_map_comp_structure {A C : SpacesEtale B S hS X} (c : A ⟶ C) :
    (toSpaces B S hS X).map c ≫ ((inclusion B S hS X).obj C).hom =
      ((inclusion B S hS X).obj A).hom :=
  Over.w ((inclusion B S hS X).map c)

end AlgebraicGeometry.Space.SpacesEtale

end
