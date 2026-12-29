/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/InjectiveQcoh/InjectiveQcohSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Retract
public import Mathlib.RingTheory.Artinian.Defs
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.LocalProperties.Noetherian

/-!
# Injective quasi-coherent modules on a Noetherian algebraic space

Let `X` be a Noetherian algebraic space over a scheme `S`.  This file shows that every injective
object `J` of the category `QCoh(𝒪_X)` of quasi-coherent modules on the small étale site of `X`
is a direct summand of a filtered colimit of quasi-coherent modules of the form
`(Z_i ⟶ X)_* 𝒢_i`, where `Z_i` is the spectrum of an Artinian ring and `𝒢_i` is a coherent
module on `Z_i`.

The route is the one of the source.  A Noetherian algebraic space is quasi-compact, so it has a
surjective étale chart `j : U ⟶ X` whose source is an affine scheme, and `U` is then a
Noetherian affine scheme because local Noetherianity is an étale-local property of schemes.
The inverse image `j^*J` is again quasi-coherent, étale inverse image preserving
quasi-coherence unconditionally; embedding it into an injective object `J'` of `QCoh(𝒪_U)` and
transposing along the adjunction `j^* ⊣ j_*` gives a morphism `J ⟶ j_*J'`.  That morphism is a
monomorphism because `j^*` is faithful, hence reflects monomorphisms — faithfulness of `j^*`
along a surjective étale chart being `AlgebraicGeometry.Space.faithful_modulePullback` — and
since `J` is injective the monomorphism splits: `J` is a *retract* of `j_*J'`.  This retraction
is the only source of "direct summand", and it is what distinguishes the statement here from
its affine counterpart.  Finally `J'` is a filtered colimit of Artinian
direct images over `U`, and `j_*` carries that colimit to a filtered colimit over `X` whose terms
are Artinian direct images along the composites `Z_i ⟶ U ⟶ X`.

## Main definitions

* `AlgebraicGeometry.Space.chartQuasicoherentPushforward`: the direct image along a morphism,
  restricted to the quasi-coherent modules, granted that it preserves quasi-coherence.
* `AlgebraicGeometry.Space.chartQuasicoherentAdjunction`: the adjunction of Stacks 03LU along an
  étale morphism, restricted to the quasi-coherent modules.

## Main results

* `AlgebraicGeometry.Space.faithful_quasicoherentPullbackOfIsEtale`: the inverse image of
  quasi-coherent modules along an étale morphism is faithful as soon as the ambient inverse
  image of modules is.

## Implementation notes

Everything is at module universe equal to the universe `u` of the schemes, which is the universe
at which the direct image `AlgebraicGeometry.Space.modulePushforward` of Stacks 03LU and its
adjunction are available, and also the universe of the affine statement that the chart hypothesis
transports.

A scheme of the site is read as an algebraic space by `AlgebraicGeometry.schemeSpace`, the one
such reading in the library; it is the auxiliary of Stacks 04U8, and it is what the
unconditional faithfulness of the inverse image along a surjective étale chart,
`AlgebraicGeometry.Space.faithful_modulePullback`, is stated with — that result is what proves
the key monomorphy.

The category `QCoh(𝒪_X)` of Stacks 03G9 is not known to be abelian here, and it carries no
colimit instances, so the colimit is not written `colim`: the statement provides a cocone
together with the assertion that it is colimiting, which needs no instance.  "Direct summand" is
`CategoryTheory.Retract`, a morphism into the colimit split by a retraction; in an additive
category this is exactly the splitting off of a direct summand.

`AlgebraicGeometry.Space.ChartArtinianPresentation` bundles the inputs the argument needs at
the chart, which this file takes as a hypothesis so that the reduction is independent of how
they are proved:

* `pushforwardQuasicoherent` is Stacks 03M9 for the chart: the direct image of a quasi-coherent
  module along `j` is quasi-coherent.  Without it there is no functor `QCoh(𝒪_U) ⥤ QCoh(𝒪_X)`
  to transport the colimit along.
* `enoughInjectives` is Stacks 077V for the chart: `QCoh(𝒪_U)` has enough injectives.  This is
  what embeds `j^*J` into an injective object.
* `pushforwardPreservesFilteredColimits` is Stacks 07U6 for the chart, read in `QCoh`: the
  direct image along `j` preserves filtered colimits of quasi-coherent modules.  It is stated for
  the restricted functor, which is what the argument consumes.
* `artinianPresentation` is Stacks 09TI at the chart: every injective object of `QCoh(𝒪_U)` is
  a retract of a filtered colimit of Artinian direct images over `U`.  The field asks only for a
  *retract* of the colimit, which is weaker than the conclusion of Stacks 09TI (there the
  injective object *is* the colimit) and is all the argument consumes.

All four are proved at an affine locally Noetherian chart of a quasi-separated algebraic space by
`AlgebraicGeometry.Space.chartArtinianPresentation_of_isAffine` (in
`StacksFrontier/AlgebraicGeometry/Cohomology/InjectiveQcoh/NoetherianInjectiveEtaleAcyclicity.lean`)
together with
`AlgebraicGeometry.Space.preservesFilteredColimitsOfSize_chartQuasicoherentPushforward_of_isAffine`,
which is how
`AlgebraicGeometry.Space.exists_filtered_colimit_artinian_pushforwards_retract_of_isNoetherian`
obtains Stacks 09TJ from the reduction here.

The hypothesis of the main theorem is quantified over affine surjective étale charts with
locally Noetherian source, so that the chart produced by Stacks 03H6 and the local Noetherianity
of its source are proved here and not assumed; the antecedents are exactly the properties of the
chart that make the four inputs legitimate.

## References

* [Stacks Project, Tag 09TJ](https://stacks.math.columbia.edu/tag/09TJ)
* [Stacks Project, Tag 09TI](https://stacks.math.columbia.edu/tag/09TI)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : AlgebraicSpaces B S hS}

/-- The direct image of Stacks 03LU along a morphism `j : Y ⟶ X` of algebraic spaces, restricted
to the quasi-coherent modules of Stacks 03G9, granted that it preserves quasi-coherence.

The hypothesis is the content of Stacks 03M9 for `j`; for a quasi-compact and quasi-separated
`j` it is `AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePushforward_of_qcqs`. -/
noncomputable def chartQuasicoherentPushforward (j : Y ⟶ X)
    (hqc : ∀ M : QuasicoherentSheaves.{u, u} B S hS Y.1 Y.2,
      ((modulePushforward B S hS j).obj M.obj).IsQuasicoherentOnSite) :
    QuasicoherentSheaves.{u, u} B S hS Y.1 Y.2 ⥤
      QuasicoherentSheaves.{u, u} B S hS X.1 X.2 :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ modulePushforward B S hS j) hqc

/-- The adjunction of Stacks 03LU along an étale morphism `j : Y ⟶ X` of algebraic spaces,
restricted to the quasi-coherent modules of Stacks 03G9.

The left adjoint is `AlgebraicGeometry.Space.quasicoherentPullbackOfIsEtale`, which needs no
hypothesis beyond étaleness of `j`, and the right adjoint is
`AlgebraicGeometry.Space.chartQuasicoherentPushforward`.  Both inclusions of the quasi-coherent
modules are fully faithful and both restrictions commute with them on the nose, so this is
`CategoryTheory.Adjunction.restrictFullyFaithful` at two identity comparisons. -/
noncomputable def chartQuasicoherentAdjunction (j : Y ⟶ X) (hjet : IsEtale B S hS j.hom)
    (hqc : ∀ M : QuasicoherentSheaves.{u, u} B S hS Y.1 Y.2,
      ((modulePushforward B S hS j).obj M.obj).IsQuasicoherentOnSite) :
    quasicoherentPullbackOfIsEtale B S hS j hjet ⊣
      chartQuasicoherentPushforward B S hS j hqc :=
  (modulePullbackAdjunction B S hS j).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
    (Iso.refl _) (Iso.refl _)

/-- The inverse image of quasi-coherent modules along an étale morphism of algebraic spaces is
faithful as soon as the ambient inverse image of modules of Stacks 03LU is.

A morphism of quasi-coherent modules *is* a morphism of modules and the restricted inverse
image is the ambient one, so this is only the passage to the full subcategory. -/
theorem faithful_quasicoherentPullbackOfIsEtale (j : Y ⟶ X) (hjet : IsEtale B S hS j.hom)
    [(modulePullback B S hS j).Faithful] :
    (quasicoherentPullbackOfIsEtale B S hS j hjet).Faithful := by
  constructor
  intro M N g h hgh
  have hgh0 := congrArg CategoryTheory.InducedCategory.Hom.hom hgh
  have hgh' : (modulePullback B S hS j).map g.hom = (modulePullback B S hS j).map h.hom := hgh0
  exact CategoryTheory.InducedCategory.hom_ext ((modulePullback B S hS j).map_injective hgh')

end AlgebraicGeometry.Space

end
