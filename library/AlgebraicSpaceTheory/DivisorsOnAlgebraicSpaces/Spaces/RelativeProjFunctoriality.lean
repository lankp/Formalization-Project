/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjFunctoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductDecomposition
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCover
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProj
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvariantSubspace
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Composition
public import SchemeTheory.ConstructionsOfSchemes.Morphism.TwistAlgebra
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Functoriality of the relative Proj of an algebraic space

Let `S` be a scheme, `X` an algebraic space over `S` and `ψ : 𝒜 ⟶ ℬ` a map of quasi-coherent
graded `𝒪_X`-algebras.  Writing `P = Proj_X(𝒜) ⟶ X` and `Q = Proj_X(ℬ) ⟶ X`, the map `ψ` does
not in general induce a morphism `Q ⟶ P`: it induces one only on an open subspace
`U(ψ) ⊆ Q`, the locus where the induced map of graded section rings is "defined".  This file
constructs that open subspace and the morphism

`r_ψ : U(ψ) ⟶ P`

over `X`, proves the étale-local description that characterizes them — on a scheme `W` étale
over `X` the pair `(U(ψ) ×_X W, r_ψ|)` is the pair the case of schemes attaches to
`ψ|_W : 𝒜|_W ⟶ ℬ|_W` — and proves the composition law: for `φ : 𝒜 ⟶ ℬ` and `ψ : ℬ ⟶ 𝒞`,

`U(ψ ∘ φ) = r_ψ^{-1}(U(φ))` and `r_{ψ ∘ φ} = r_φ ∘ r_ψ|_{U(ψ ∘ φ)}`.

These are Stacks 085F and the first two assertions of Stacks 085G, the étale-local analogues of
the scheme-level Stacks 07ZG and 07ZH.  The third assertion of Stacks 085G,
`θ_ψ ∘ r_ψ^*θ_φ = θ_{ψ ∘ φ}`, is in
`StacksFrontier.AlgebraicGeometry.Spaces.RelativeProjFunctorialityComp`.

## Main definitions

* `AlgebraicGeometry.Space.RelativeProjPoints.sectionOfPoint` is the section of the
  scheme-level relative Proj of the restricted algebra attached to a point of the relative
  Proj of an algebraic space lying over a scheme point of the base.
* `AlgebraicGeometry.Space.IsDefinedOn` and `AlgebraicGeometry.Space.IsDefined` are the
  condition that such a point lies in the domain of definition of `ψ`: its section factors
  through the open `U(ψ|_T)` of Stacks 07ZG.
* `AlgebraicGeometry.Space.pointHomOn` and `AlgebraicGeometry.Space.pointHomAt` are the point
  of `P` induced by a point of `Q` in the domain of definition, obtained by applying the
  scheme-level morphism `r_{ψ|_T}` of Stacks 07ZG to that factorization.
* `AlgebraicGeometry.Space.RelativeProjHomPoints` is a map of quasi-coherent graded
  `𝒪_X`-algebras read over the scheme points of the base: the restriction `ψ|_T` at every
  scheme point `T ⟶ X`, together with the compatibility of the resulting opens and morphisms
  with restriction in the test object.
* `AlgebraicGeometry.Space.RelativeProjHomPoints.definedLocus` is the open subscheme of a
  scheme point of `Q` cut out by `U(ψ)`; it is what exhibits `U(ψ)` as an open subspace.
* `AlgebraicGeometry.Space.relativeMapCompLift` is the restriction of the scheme-level
  morphism `r_ψ` to the open attached to a composite, the morphism `q` of the factorized form
  of Stacks 07ZH.
* `AlgebraicGeometry.Space.RelativeProjPoints.pointTwist` is the twist `𝒪_P(n)` of the relative
  Proj of an algebraic space, over a scheme point of the base, and
  `AlgebraicGeometry.Space.RelativeProjPoints.fibreTwist` is that module read on the étale chart
  `T ×_X P` of `P`.
* `AlgebraicGeometry.Space.RelativeProjHomPoints.relativeTwistSpaceMap` is **Stacks 085F's third
  component**, the map `θ_n : r_ψ^*𝒪_P(n) ⟶ 𝒪_{U(ψ)}(n)`, and
  `AlgebraicGeometry.Space.RelativeProjHomPoints.relativeTwistAlgebraSpaceHom` is the same `θ` as
  a map of `ℤ`-graded algebras, which is the shape the source states.

## Main results

* `AlgebraicGeometry.Space.relativeMapHom_comp_eq` is the scheme-level second assertion of
  Stacks 07ZH with the restriction of `r_ψ` named, and
  `AlgebraicGeometry.Space.preimage_relativeMapDomain_comp` is its first assertion pulled back
  along a morphism landing in `U(ψ)`; these are the two scheme-level inputs to Stacks 085G.
* `AlgebraicGeometry.Space.RelativeProjHomPoints.relativeTwistSpaceMap_chart` and
  `…relativeTwistSpaceMap_unique` are **Stacks 085F's characterization of `θ`**: on the piece of
  `U(ψ|_T)` over an affine open of a scheme point of the base, `θ_n` is Stacks 01MY's comparison
  map there, and that description determines `θ_n`.

## Implementation notes

**How the relative Proj enters.**  The relative Proj of an algebraic space is presented
through its base changes to the scheme points of the base, by
`AlgebraicGeometry.Space.RelativeProjPoints`: for every object `T` of the site and every
`T`-point `f` of `X` that structure supplies a quasi-coherent graded algebra on the scheme of
`T` — the restriction `f^*𝒜` — and a cartesian square identifying `Proj_T(f^*𝒜)` with
`T ×_X P`.  This is the second assertion of Stacks 084B, and it is the presentation used for
Stacks 085D.  Everything below is read off it: the `T'`-points of `P` over `f` are the sections
of the scheme-level relative Proj of `f^*𝒜`, which is
`AlgebraicGeometry.Space.RelativeProjPoints.pointEquivProjOver`, and `U(ψ)` and `r_ψ` are
built from the open `U(ψ|_T)` and the morphism `r_{ψ|_T}` of Stacks 07ZG applied to those
sections.

**The two compatibility clauses.**  A `AlgebraicGeometry.Space.RelativeProjPoints` gives a
graded algebra at each point of the base and no comparison between the algebra at a point and
the algebra at its restriction.  The inverse image of a `SheafGradedAlgebra` along a morphism of
schemes does exist —
`DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.pullback` of
`SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.SituationRestrict`, for an arbitrary
morphism of base schemes — but that is not what is missing here: the algebras of a
`RelativeProjPoints` are a *field* of the structure, supplied independently at every point of the
base, so nothing identifies the algebra at a restricted point with the inverse image of the
algebra at the point it restricts from, and the structure carries no such identification.
Without such a comparison the open `U(ψ|_T)` computed at a
point and the one computed after restriction are opens of two unrelated schemes, so the
condition cutting out `U(ψ)` would not be functorial.  The two remaining fields of
`AlgebraicGeometry.Space.RelativeProjHomPoints` are exactly that compatibility, transported to
the open and to the morphism of Stacks 07ZG: they say the canonical identifications
`Proj_Z(g^*𝒜) = Z ×_X Proj_X(𝒜)` of Stacks 084B are compatible with a composite
`Z' ⟶ Z ⟶ X`.  They are properties of the presentation, never of `U(ψ)` or of `r_ψ`, and they
are closed under composition: `AlgebraicGeometry.Space.RelativeProjHomPoints.comp` proves them
for `ψ ∘ φ` from the two factors, using only the composition law of Stacks 07ZH.

**The subspace is a subfunctor.**  `U(ψ)` is Mathlib's `CategoryTheory.Subfunctor` of `Q`, as
`AlgebraicGeometry.Space.IsOpenSubspace` asks, so its points, its inclusion and its
functoriality come from Mathlib directly.  Openness is proved over each scheme point of `Q`:
the inverse image of `U(ψ)` along a point `q : T ⟶ Q` is the open subscheme of `T` cut out by
`AlgebraicGeometry.Space.RelativeProjHomPoints.definedLocus`, which is again an object of the
site, so the required cartesian square is the canonical one of
`CategoryTheory.Subfunctor.isPullback_fromPreimage`.  Algebraicity is Stacks 02WY for the
resulting representable inclusion.  The sheaf condition is proved separately, in
`AlgebraicGeometry.Space.RelativeProjHomPoints.isSheaf_relativeMapSubfunctor`: the defining
condition is local because a covering sieve of the big fppf site is jointly surjective on
points.

**Statements are pointwise.**  Both assertions of Stacks 085G are stated on points of the
subfunctors rather than as equalities of subobjects and of morphisms out of them.  That avoids
naming a comparison isomorphism between `U(ψ ∘ φ)` and the inverse image of `U(φ)` under `r_ψ`
and is the same content: a subfunctor is determined by its points, and a morphism out of a
subfunctor by its values.

**The source's typographical slip in Stacks 085G.**  The source writes the first assertion as
`U(ψ ∘ φ) = r_φ^{-1}(U(ψ))`, which does not typecheck: `r_φ` is defined on an open of
`Q = Proj_X(ℬ)` and takes values in `P = Proj_X(𝒜)`, while `U(ψ)` is an open of
`R = Proj_X(𝒞)`.  The scheme-level analogue Stacks 07ZH states it as
`U(ψ ∘ φ) = r_ψ^{-1}(U(φ))`, and that is the reading the second assertion — which both tags
state identically — requires.  The formalization below is that reading.

## The twists and `θ`

The third component of Stacks 085F is the map of `ℤ`-graded `𝒪_{U(ψ)}`-algebras

`θ = θ_ψ : r_ψ^*(⨁_d 𝒪_P(d)) ⟶ ⨁_d 𝒪_{U(ψ)}(d)`.

It is here, over the scheme points of the base, exactly as `U(ψ)` and `r_ψ` are:
`AlgebraicGeometry.Space.RelativeProjHomPoints.relativeTwistSpaceMap` in each degree and
`AlgebraicGeometry.Space.RelativeProjHomPoints.relativeTwistAlgebraSpaceHom` as a map of graded
algebras, both read at the point `(T, f)` as the map Stacks 07ZG attaches to `ψ|_{T,f}`.  That
reading is not a weakening: the source *characterizes* the triple `(U(ψ), r_ψ, θ)` by the property
that its restriction to `U(ψ) ×_X W` is the triple of Stacks 07ZG for `ψ|_W`, for every scheme `W`
étale over `X`, and the three declarations above are that restriction, in the same presentation
by the scheme points of the base that the rest of this file uses.

A `DCAG.AlgebraicGeometry.RelativeProjTwists.TwistData` exists for every quasi-coherent
graded algebra, by `DCAG.AlgebraicGeometry.GluedTwistAlgebra.twistDataOfGradedAlgebra`, which
is what makes `DCAG.AlgebraicGeometry.RelativeProjMapTwist.relativeTwist` and
`DCAG.AlgebraicGeometry.RelativeProjMapTwist.relativeTwistMap` — the scheme-level twists and the
scheme-level `θ` — total.

## What is not formalized

**`θ` as a single morphism of sheaves of modules on the algebraic space `U(ψ)`.**  What is here
is the family of its restrictions to the charts of the base, which is what the source's
characterization consists of; assembling that family into one morphism of quasi-coherent modules
on `U(ψ)` needs two things this library does not have.  First, a comparison, under restriction in
the test object, between `𝒪_P(n)` computed at `(T, f)` and at a restricted point: this is the
twist analogue of the two compatibility fields of
`AlgebraicGeometry.Space.RelativeProjHomPoints` and, for the same reason recorded for the open
and the morphism in the implementation notes above, it does not follow from
`AlgebraicGeometry.Space.RelativeProjPoints` and would have to be carried as a further field.
Second, descent of a morphism of quasi-coherent modules along the étale cover of `P` by the
fibres — the module-coefficient half of Stacks 03M3, which is available here only for a scheme
target.

**The third assertion of Stacks 085G**, the compatibility `θ_ψ ∘ r_ψ^*θ_φ = θ_{ψ ∘ φ}`, is
stated and proved in `StacksFrontier.AlgebraicGeometry.Spaces.RelativeProjFunctorialityComp`, as
`AlgebraicGeometry.Space.RelativeProjHomPoints.relativeTwistSpaceMap_comp`, for the `θ` of this
file: over every scheme point `(T, f)` of the base and in every degree, the inverse image of `θ_φ`
along the restriction of `r_ψ` to `U(ψ ∘ φ)`, followed by `θ_ψ` restricted to `U(ψ ∘ φ)`, is
`θ_{ψ ∘ φ}`.  It lives in that module because its scheme-level input,
`DCAG.AlgebraicGeometry.RelativeProjMapTwist.relativeTwistMap_comp` (the third assertion of
Stacks 07ZH), needs an import this file does not have.

## References

* [Stacks Project, Tag 085F](https://stacks.math.columbia.edu/tag/085F)
* [Stacks Project, Tag 085G](https://stacks.math.columbia.edu/tag/085G)
* [Stacks Project, Tag 085D](https://stacks.math.columbia.edu/tag/085D)
* [Stacks Project, Tag 084B](https://stacks.math.columbia.edu/tag/084B)
* [Stacks Project, Tag 084D](https://stacks.math.columbia.edu/tag/084D)
* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 07ZH](https://stacks.math.columbia.edu/tag/07ZH)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 03M3](https://stacks.math.columbia.edu/tag/03M3)
* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 02WY](https://stacks.math.columbia.edu/tag/02WY)
* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj (relativeProj)
open DCAG.AlgebraicGeometry.RelativeProjMapDomain
open DCAG.AlgebraicGeometry.RelativeProjMap

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X P Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {πP : P ⟶ X} {πQ : Q ⟶ X}

/-! ### The section of the scheme-level relative Proj attached to a point -/

namespace RelativeProjPoints

variable (d : RelativeProjPoints B S hS πQ)

/-- The section of the scheme-level relative Proj of the restricted algebra attached to a point
of the relative Proj lying over a point `f` of the base along `r : T' ⟶ T`. -/
def sectionOfPoint (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X) {T' : BigFppfOver B S hS}
    (r : T' ⟶ T) (u : yoneda.obj T' ⟶ Q) (hu : u ≫ πQ = yoneda.map r ≫ f) :
    (BigFppfOver.toScheme B S hS).obj T' ⟶ (relativeProj (d.algebra T f)).scheme :=
  (d.pointEquivProjOver T f r ⟨u, hu⟩).1

/-- Restricting a point along `r' : T'' ⟶ T'` precomposes its section with `r'`. -/
theorem sectionOfPoint_restrict (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X)
    {T' T'' : BigFppfOver B S hS} (r : T' ⟶ T) (r' : T'' ⟶ T') (u : yoneda.obj T' ⟶ Q)
    (hu : u ≫ πQ = yoneda.map r ≫ f)
    (hu' : (yoneda.map r' ≫ u) ≫ πQ = yoneda.map (r' ≫ r) ≫ f) :
    d.sectionOfPoint T f (r' ≫ r) (yoneda.map r' ≫ u) hu' =
      (BigFppfOver.toScheme B S hS).map r' ≫ d.sectionOfPoint T f r u hu :=
  d.pointEquivProjOver_natural T f r r' ⟨u, hu⟩

/-- Restricting a point precomposes its section, stated for a composite given by hypothesis. -/
theorem sectionOfPoint_restrict' (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X)
    {T' T'' : BigFppfOver B S hS} (r : T' ⟶ T) (r' : T'' ⟶ T') (r'' : T'' ⟶ T)
    (hr : r'' = r' ≫ r) (u : yoneda.obj T' ⟶ Q) (hu : u ≫ πQ = yoneda.map r ≫ f)
    (hu' : (yoneda.map r' ≫ u) ≫ πQ = yoneda.map r'' ≫ f) :
    d.sectionOfPoint T f r'' (yoneda.map r' ≫ u) hu' =
      (BigFppfOver.toScheme B S hS).map r' ≫ d.sectionOfPoint T f r u hu := by
  subst hr
  exact d.sectionOfPoint_restrict T f r r' u hu hu'

end RelativeProjPoints

end AlgebraicGeometry.Space

end
