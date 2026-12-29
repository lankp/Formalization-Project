/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationSliceGlueing/SubterminalRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoproductQuasiCompact
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteTypeStackSmall
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeLocalCriteria
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactZariskiLocalTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoproductClopenSubspaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ZariskiCover
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import Mathlib.CategoryTheory.Comma.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableOpenSubspace
public import SchemeTheory.TopologiesOnSchemes.BigFppfOverTypeSheafification

/-!
# Glueing presheaves along a two-element covering of a terminal object

Let `C` be a category with binary products, let `Z` be a terminal object of `C` and let
`jU : U ⟶ Z` and `jW : W ⟶ Z` be monomorphisms whose intersection `V = U ×_Z W` is given by a
cartesian square. Being subobjects of a terminal object, `U`, `W` and `V` are *subterminal*: any
two morphisms into them from a common source agree. Because `Z` is terminal, the fibre product of
`X` and `U` over `Z` is the binary product `U ⨯ X`, so the restriction of a presheaf `F` to `U`
is the presheaf `X ↦ F (U ⨯ X)`.

Two consequences of subterminality organise the glueing of presheaves along `{U, W}`. First, for
a presheaf `A` over the representable presheaf of `U`, the base change of `A` along the Yoneda
image of `f : V ⟶ U` has the same sections as `A` over every object lying over `V`: the
compatibility condition defining the fibre product is automatic and the second coordinate is
forced. Second, the two projections `U ⨯ X ⟶ X` and `W ⨯ X ⟶ X` are monomorphisms and generate a
covering sieve of `X`, so they form a Mayer--Vietoris square with vertices `V ⨯ X`, `U ⨯ X`,
`W ⨯ X` and `X`; evaluating a sheaf on it exhibits its sections over `X` as the fibre product of
its sections over `U ⨯ X` and over `W ⨯ X` above its sections over `V ⨯ X`.

The glueing construction itself takes a presheaf `A` over the representable presheaf of `U`, a
presheaf `B` over that of `W`, and an isomorphism of their base changes to `V`, and produces the
presheaf whose sections over `X` are the pairs of a section of `A` over `U ⨯ X` and a section of
`B` over `W ⨯ X` agreeing over `V ⨯ X`. It is a sheaf whenever `A` and `B` are: the restriction of
a sheaf along `V ⨯ -` is a sheaf, because `V ⨯ -` is the composite of the right adjoint of
`CategoryTheory.Over.forget V` with `CategoryTheory.Over.forget V` and both are continuous for the
localization of the topology at `V`. The construction is functorial in the glueing datum.

Over an object lying over `U` the restriction of the glued presheaf is the first of the two
presheaves glued, since `U ⨯ X ≅ X` and `V ⨯ X ≅ W ⨯ X` there; and symmetrically over `W`.

All of this is applied to the big fppf site of a scheme `S`, whose terminal object is the base
itself, in order to glue algebraic spaces of finite presentation along a covering of the base by
two opens: the glueing functor takes a triple consisting of such a space over `U`, such a space
over `W` and an identification of their base changes to `V` — that is, an object of the
`2`-fibre product `FP_U ×_{FP_V} FP_W` — to the glued space over the base. That the glued space
is an algebraic space over `S` is the criterion of Stacks 0E8Z applied to its two restrictions,
and that its structure morphism is of finite presentation is the Zariski locality of finite
presentation on the target applied to the two-member Zariski covering of the base by `U` and
`W`.

**The comparison functor from the algebraic spaces of finite presentation over the base to the
`2`-fibre product is an equivalence**, which is the content of Stacks 0E8Z. It is faithful and
full because the two projections `U ⨯ T ⟶ T` and `W ⨯ T ⟶ T` form a Mayer--Vietoris square, so a
morphism into an fppf sheaf is determined by, and can be glued from, its restrictions along them;
the two restrictions of a glued pair of morphisms agree over `V ⨯ T` because the given pair of
base-changed morphisms commutes with the comparison isomorphism of the square. It is essentially
surjective because the two restrictions of the glued space are the two spaces glued, compatibly
with the identification over `V`.

## Main definitions

* `CategoryTheory.SubterminalGlueing.gluedPresheaf` and
  `CategoryTheory.SubterminalGlueing.gluedPresheafMap`: the glued presheaf and its functoriality
  in the glueing datum.
* `AlgebraicGeometry.FinitePresentationSpacesOver.mayerVietorisSquare`: the Mayer--Vietoris
  square of an object of the big fppf site of `S` relative to a two-element covering of the base.
* `CategoryTheory.SubterminalGlueing.gluedRestrictLeftIso` and
  `CategoryTheory.SubterminalGlueing.gluedRestrictRightIso`: the identifications of the two
  restrictions of the glued presheaf with the two presheaves glued.
* `AlgebraicGeometry.Space.rangePair`: the two-member family of subfunctors of the base cut out
  by `U` and `W`.
* `AlgebraicGeometry.FinitePresentationSpacesOver.gluedPresheafFunctor` and
  `AlgebraicGeometry.FinitePresentationSpacesOver.glueingQuasiInverse`: the glueing functor out
  of the `2`-fibre product `FP_U ×_{FP_V} FP_W`, as a functor to presheaves and as a functor to
  `FP_Z`.
* `AlgebraicGeometry.FinitePresentationSpacesOver.glueProd`: the section of an fppf sheaf over
  `T` glued from sections over `U ⨯ T` and over `W ⨯ T` agreeing over `V ⨯ T`.
* `AlgebraicGeometry.FinitePresentationSpacesOver.glueingFullHom` and
  `AlgebraicGeometry.FinitePresentationSpacesOver.glueingFullOverHom`: the morphism over the base
  glued from two compatible base-changed morphisms.
* `CategoryTheory.SubterminalGlueing.gluedOverMap`: the morphism of glued presheaves over the
  terminal object induced by a morphism of glueing data.
* `AlgebraicGeometry.FinitePresentationSpacesOver.counitIso` and
  `AlgebraicGeometry.FinitePresentationSpacesOver.unitIso`: the counit and the unit of the
  equivalence of Stacks 0E8Z.

## Main results

* `CategoryTheory.SubterminalGlueing.isSheaf_gluedPresheaf`: the glued presheaf is a sheaf.
* `AlgebraicGeometry.FinitePresentationSpacesOver.ofTwoArrows_mem_topology`: two jointly
  surjective open immersions onto the base generate a covering sieve of the big fppf topology.
* `AlgebraicGeometry.Space.isZariskiCover_rangePair`: and they form a Zariski covering of the
  representable presheaf of the base.
* `AlgebraicGeometry.Space.isFinitePresentation_of_arrowIso`: finite presentation depends only
  on the arrow up to isomorphism.
* `AlgebraicGeometry.FinitePresentationSpacesOver.isAlgebraicSpace_gluedPresheaf` and
  `AlgebraicGeometry.FinitePresentationSpacesOver.isFinitePresentation_gluedOver`: the glued
  presheaf is an algebraic space over `S` and its structure morphism is of finite
  presentation.
* `AlgebraicGeometry.FinitePresentationSpacesOver.natTrans_ext_of_prod_app` and
  `AlgebraicGeometry.FinitePresentationSpacesOver.over_hom_ext_of_pullback_map_eq`: a morphism
  into an fppf sheaf over the base is determined by its base changes to `U` and to `W`.
* `AlgebraicGeometry.FinitePresentationSpacesOver.faithful_glueingFunctor`: the comparison
  functor into the `2`-fibre product is faithful.
* `AlgebraicGeometry.FinitePresentationSpacesOver.baseChangeSquareIso_hom_app_left` and
  `CategoryTheory.Over.pullbackSquare_map_left_fst`: the comparison isomorphism of the square,
  and the compatibility of a pair of base-changed morphisms with it, read through the iterated
  projections.
* `AlgebraicGeometry.FinitePresentationSpacesOver.full_glueingFunctor`: the comparison functor
  into the `2`-fibre product is full.
* `CategoryTheory.SubterminalGlueing.gluedRestrict_comm`: the two comparison isomorphisms of the
  restrictions of the glued presheaf agree over `V`.
* `AlgebraicGeometry.FinitePresentationSpacesOver.essSurj_glueingFunctor` and
  `AlgebraicGeometry.FinitePresentationSpacesOver.isEquivalence_glueingFunctor`: the comparison
  functor is essentially surjective, hence an equivalence.

## Implementation notes

The glued presheaf is defined by the explicit fibre product of types
`CategoryTheory.Limits.Types.PullbackObj` rather than as a fibre product in the presheaf
category, so that its sections are literally compatible pairs. That it is a sheaf is then
obtained by exhibiting it as a limit of sheaves: the explicit cone is shown to be a limit cone,
and sheaves are closed under limits computed in presheaves.

The hypotheses are stated as subterminality of `U`, `W` and `V` in `C` rather than of their
representable presheaves, since that is all the sheaf-theoretic arguments use and it is what the
cartesian square over a terminal object provides. Subterminality is a proposition, so the glued
presheaf does not depend on which proof of it is supplied.

The covering hypotheses of
`AlgebraicGeometry.FinitePresentationSpacesOver.glueingQuasiInverse` are stated twice, once for
the structure morphisms of `U` and `W` to the terminal object of the site — which is what the
covering sieve and the Zariski covering are read from — and once for their structure morphisms
to `S`, which is what the algebraicity criterion consumes. At the canonical terminal object
`Over.mk (𝟙 (B.obj hS))` the two forms are the same statement, by
`AlgebraicGeometry.toScheme_map_mkIdTerminal_from`.

## What is not proved

The equivalence is established in the generalised setting of an arbitrary terminal object `Z` of
the site, which is what applications to further coverings need; the identification of the
`2`-fibre product `FP_U ×_{FP_V} FP_W` with a `2`-fibre product of the categories of all
algebraic spaces over `S`, and the variants of Stacks 0E8Z for coverings by more than two opens,
are not treated.

## References

* [Stacks Project, Tag 0E8Z](https://stacks.math.columbia.edu/tag/0E8Z)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

set_option synthInstance.maxHeartbeats 400000 in
-- synthesizing `HasPullbacks` for the presheaf category exceeds the default instance budget
/-- Pullbacks of presheaves of types on `C` (instance search times out without this
shortcut). -/
instance hasPullbacks_presheaf_subterminalRestriction :
    HasPullbacks (Cᵒᵖ ⥤ Type v) := inferInstance

/-- Pullbacks of presheaves of types on `C`, computed objectwise (instance search times out
without this shortcut). -/
instance (priority := high) hasPullback_presheaf_subterminalRestriction
    {F : WalkingCospan ⥤ Cᵒᵖ ⥤ Type v} : HasLimit F :=
  functorCategoryHasLimit F

end CategoryTheory

end
