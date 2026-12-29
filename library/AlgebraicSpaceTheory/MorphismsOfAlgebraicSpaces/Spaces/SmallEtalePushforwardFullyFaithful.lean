/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtalePushforwardFullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom

/-!
# Full faithfulness of the small étale direct image

Let `f : X ⟶ Y` be a representable morphism of algebraic spaces over a scheme `S`. Its direct
image on small étale sheaves of sets is, by Stacks 03G8
(`AlgebraicGeometry.Space.smallEtaleRingedToposHom_representable`), restriction along the
base-change functor `smallBaseChange f` on étale scheme charts of Stacks 03G2, part (4). So the
direct image is fully faithful as soon as that functor exhibits the small étale site of `X` as a
*dense subsite* of itself through base change: Mathlib's
`CategoryTheory.Functor.IsCoverDense.full_sheafPushforwardContinuous` and
`…faithful_sheafPushforwardContinuous` need nothing beyond cover density and local fullness.

Concretely, cover density of `smallBaseChange f` asks that every étale scheme chart of `X` be
covered, in the small étale topology of `X`, by charts of the form `V ×_Y X` with `V` an étale
scheme chart of `Y`. For a *closed immersion* `f` that is the lifting of étale morphisms across a
closed immersion, Stacks 057R and 04E3, available for schemes as
`DCAG.Etale.exists_etale_openCover_isomorphic_pullback_of_isClosedImmersion` and
`AlgebraicGeometry.exists_etale_zariskiCover_baseChange_of_isClosedImmersion`. Local fullness
asks that every morphism of base-changed charts be, locally on the source, base changed from a
morphism of charts of `Y`; it rests on the same input. Both are proved for a closed immersion in
`MorphismsOfAlgebraicSpaces/Spaces/ClosedImmersionChartBaseChangeDense.lean`, which is where
Stacks 04E5 is tagged and which cannot be imported here because it consumes the statements
below. Nothing in this file carries `@[stacks 04E5]`, each declaration here having the two site
conditions as hypotheses.

## Main results

* `AlgebraicGeometry.Space.fullyFaithfulSmallEtaleRestriction`: restriction along the chart
  base-change functor is fully faithful on sheaves with values in *any* category, as soon as that
  functor is cover dense and locally full.
* `AlgebraicGeometry.Space.fullyFaithfulSmallEtalePushforward`: the direct image on small étale
  sheaves of sets along a representable morphism is fully faithful as soon as the chart
  base-change functor is cover dense and locally full.
* `AlgebraicGeometry.Space.closedImmersionComplementSubfunctor` is the open complement `X \ Z`
  of a closed immersion as a subfunctor of `X`,
  `AlgebraicGeometry.Space.closedImmersionComplement` the same thing as an algebraic space over
  `S`, and `AlgebraicGeometry.Space.closedImmersionComplementHom` its open immersion into `X`,
  whose point set is the complement of the point set of the immersion
  (`AlgebraicGeometry.Space.range_pointsMap_closedImmersionComplementHom`).

## Implementation notes

The direct image in the conclusion is the one of
`AlgebraicGeometry.Space.smallToposMorphismTypeU`, the morphism of small étale topoi of
Stacks 03G2, part (3) at the universe of the structure rings; that is the form the modules
development consumes. Transporting full faithfulness from the restriction functor to it is
`AlgebraicGeometry.Space.smallEtaleRingedToposHom_representable`, which is an identification and
not a choice.

Cover density and local fullness are taken as explicit arguments rather than as instances: at a
concrete site neither is going to be found by instance search, and both are the content of the
statement rather than ambient structure.

Mathlib's `CategoryTheory.Functor.IsCoverDense.full_sheafPushforwardContinuous` and
`…faithful_sheafPushforwardContinuous` are stated for sheaves with values in an arbitrary
category, so the geometry is independent of the coefficients: that is
`AlgebraicGeometry.Space.fullyFaithfulSmallEtaleRestriction`, of which the statement about
sheaves of sets is the instance at the universe of the structure rings. Only the identification
with the direct image of the morphism of topoi is special to sets. Neither statement needs local
*faithfulness* of the chart base change; that is true and provable from the openness of the
equalizer of two morphisms of schemes étale over `X`, but it is not used and so is not assumed.

The remaining clauses of Stacks 04E5 are reduced, in the second half of this file, to the same
two site-theoretic inputs for a closed immersion `i : Z ⟶ X`, carried as the hypotheses `h04FW`
(cover density, Stacks 04FW) and `h04FV` (local fullness, Stacks 04FV), together with two
further hypotheses for the essential images: `h04FX`, the computation of the direct image away
from `Z`, and `h04CA`, the essential-image half of Stacks 04CA. Both site-theoretic inputs are
already available for *schemes* — `AlgebraicGeometry.exists_span_baseChange_iso` is Stacks 04FV
for a closed immersion of schemes and
`AlgebraicGeometry.exists_etale_zariskiCover_baseChange_of_isClosedImmersion` is Stacks 04FW —
so what they still need is the passage to étale charts of an algebraic space, not new geometry.

The complement `X \ Z` is `AlgebraicGeometry.Space.openSubspaceOfPoints` applied to the
complement of the point set of `i`, which is an open subspace by
`AlgebraicGeometry.Space.isOpenSubspace_openSubspaceOfPoints_compl_range_pointsMap`. It is *not*
built as the inverse image of that open set of points under the order isomorphism of Stacks 03BZ,
because that isomorphism is a `Classical.choose` of an `ExistsUnique` and nothing computes with
its inverse. The two agree:
`AlgebraicGeometry.Space.openSubspacesOrderIso_symm_val_eq_openSubspaceOfPoints` proves it, by
uniqueness of the order isomorphism, so the choice-free presentation is a presentation of the
same subspace and not of a different one.

The left-inverse assertions are the counit-iso halves of the equivalences proved for an arbitrary
representable morphism in `StacksFrontier.AlgebraicGeometry.Spaces.OrdinaryDerived`; only the easy
direction of those equivalences is used, since full faithfulness is available directly.

Right-adjointness of the abelian direct image is unconditional at the universe `max (u + 1) v` of
the statement: `AlgebraicGeometry.Space.SmallEtale.instHasSheafify` does not apply, but
`CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat` does, since the small étale site
has its objects in `Type (u + 1)` and its morphisms in `Type u`. It is a theorem rather than an
instance, so it has to be supplied by hand.

The essential-image descriptions are reduced to the unit of the adjunction by
`CategoryTheory.Adjunction.isIso_unit_app_iff_mem_essImage`, which applies exactly because the
direct image has already been shown fully faithful. Nothing below is universe-specialised: the
coefficient universe `v` of the sheaves is free throughout, as in the source.

## References

* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 04CA](https://stacks.math.columbia.edu/tag/04CA)
* [Stacks Project, Tag 04D6](https://stacks.math.columbia.edu/tag/04D6)
* [Stacks Project, Tag 04E3](https://stacks.math.columbia.edu/tag/04E3)
* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
* [Stacks Project, Tag 04FV](https://stacks.math.columbia.edu/tag/04FV)
* [Stacks Project, Tag 04FW](https://stacks.math.columbia.edu/tag/04FW)
* [Stacks Project, Tag 04FX](https://stacks.math.columbia.edu/tag/04FX)
* [Stacks Project, Tag 057R](https://stacks.math.columbia.edu/tag/057R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace AlgebraicGeometry.Space

/-! ### Full faithfulness from cover density of chart base change -/

section Restriction

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- **Full faithfulness of restriction along chart base change**, for sheaves with values in an
arbitrary category. For a representable morphism `f : X ⟶ Y` of algebraic spaces whose chart
base-change functor `AlgebraicGeometry.Space.smallBaseChange` of Stacks 03G2, part (4) is cover
dense and locally full for the small étale topology of `X`, restriction along it is fully
faithful on `A`-valued sheaves.

Restriction along a continuous functor exhibiting a dense subsite is fully faithful whatever the
coefficients are; the two geometric inputs are the same for every `A`. Stacks 04E5 is this
statement for `A` the category of sets, in part (1), and the category of abelian groups, in
part (2), with both inputs discharged for a closed immersion; neither is done in this
development, so no tag is carried. -/
def fullyFaithfulSmallEtaleRestriction (A : Type w) [Category.{v} A] (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom)
    (hcd : (smallBaseChange B S hS f hf).IsCoverDense (SmallEtale.topology B S hS X.1))
    (hlf : (smallBaseChange B S hS f hf).IsLocallyFull (SmallEtale.topology B S hS X.1)) :
    letI := (smallBaseChange_isMorphismOfSites B S hS f hf).toIsContinuous
    ((smallBaseChange B S hS f hf).sheafPushforwardContinuous A
      (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)).FullyFaithful :=
  letI := (smallBaseChange_isMorphismOfSites B S hS f hf).toIsContinuous
  haveI := hcd
  haveI := hlf
  Functor.FullyFaithful.ofFullyFaithful _

/-- **Full faithfulness of the small étale direct image**, from cover density of chart base
change. For a representable morphism `f : X ⟶ Y` of algebraic spaces whose chart base-change
functor `AlgebraicGeometry.Space.smallBaseChange` is cover dense and locally full for the small
étale topology of `X`, the direct image of sheaves of sets along the morphism of small étale
topoi of Stacks 03G2, part (3) is fully faithful.

By Stacks 03G8 the direct image is restriction along chart base change, and restriction along a
cover-dense, locally full, continuous functor is fully faithful. Part (1) of Stacks 04E5 is this
statement with the two hypotheses discharged for a closed immersion; that is done, and tagged, in
`MorphismsOfAlgebraicSpaces/Spaces/ClosedImmersionChartBaseChangeDense.lean`, so no tag is
carried here. -/
def fullyFaithfulSmallEtalePushforward (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    (hcd : (smallBaseChange B S hS f hf).IsCoverDense (SmallEtale.topology B S hS X.1))
    (hlf : (smallBaseChange B S hS f hf).IsLocallyFull (SmallEtale.topology B S hS X.1)) :
    (smallToposMorphismTypeU B S hS f).pushforward.FullyFaithful :=
  Functor.FullyFaithful.ofIso
    (fullyFaithfulSmallEtaleRestriction B S hS (Type u) f hf hcd hlf)
    (smallEtaleRingedToposHom_representable B S hS f hf).symm

end Restriction

end AlgebraicGeometry.Space

end
