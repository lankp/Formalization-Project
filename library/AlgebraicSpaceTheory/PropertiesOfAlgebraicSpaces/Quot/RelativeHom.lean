/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/RelativeHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import Preliminaries.Categories.Functor.ConjugateHom
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# The relative Hom functor of two quasi-coherent modules, and change of base

Let `f : X ⟶ B` be a morphism of algebraic spaces over a scheme `S` and let `F`, `G` be
quasi-coherent `𝒪_X`-modules.  Every scheme `T` over `B` gives a base change
`X_T = X ×_B T` and pullbacks `F_T`, `G_T` of the two modules along the projection
`X_T ⟶ X`, and Stacks 08JT considers the assignment

`T ↦ Hom_{𝒪_{X_T}}(F_T, G_T)`

as a functor `(Sch/B)ᵒᵖ ⥤ Sets`.  This file supplies the standing data, the Hom set at a test
scheme, the pullback of a homomorphism along a morphism of test schemes, and the functor.

Stacks 08JW then changes the base: a morphism `B' ⟶ B` of algebraic spaces gives the base
change `X' = X ×_B B'` with the two modules pulled back, hence a second relative Hom functor on
`(Sch/B')ᵒᵖ`, and for a scheme `T` over `B'` the two Hom sets agree,
`Hom(F', G')(T) = Hom(F, G)(T)`, naturally in `T`.  That identification is the second half of
this file.

## Main definitions

* `AlgebraicGeometry.Space.SchemesOver`, `AlgebraicGeometry.Space.baseChangeSpace`,
  `AlgebraicGeometry.Space.baseChangeProjection` and
  `AlgebraicGeometry.Space.baseChangeMap`: the base change of a morphism of algebraic spaces
  along the test schemes over its target, for an arbitrary morphism rather than for the
  standing data of one situation.
* `AlgebraicGeometry.Space.overBaseChange`, `AlgebraicGeometry.Space.overProjection`,
  `AlgebraicGeometry.Space.overBaseChangeMap` and
  `AlgebraicGeometry.Space.overBaseChangeFunctor`: the same base change along an arbitrary
  algebraic space over the target, of which the base change along the test schemes is the
  restriction along `AlgebraicGeometry.Space.schemesOverToOver`.
* `AlgebraicGeometry.Space.baseChangeOver`: the base change of a morphism along the test
  schemes, as a functor to the algebraic spaces over its source.

## Implementation notes

**Where the coherence data comes from.**  Pullback of homomorphisms is functorial exactly
because the inverse images of Stacks 03LU are pseudofunctorial, which is
`AlgebraicGeometry.Space.ModulePushforwardCoherence`, the coherence data for the *direct*
images, from which the inverse-image coherences follow (see
`PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleModulePushforwardCoherence.lean`).  That data
is proved with no hypothesis by `AlgebraicGeometry.Space.modulePushforwardCoherence`, and the
identification of the two relative Hom functors under a change of base uses it, so that
identification assumes nothing.  `AlgebraicGeometry.Space.HomSituation.homFunctor` takes the
data as a parameter, which lets a consumer that carries its own copy use that one; the Hom
functor of Stacks 08JT at the inhabitant `AlgebraicGeometry.Space.modulePushforwardCoherence`
is `AlgebraicGeometry.Space.HomSituation.homSchemeFunctor`, in
`StacksFrontier/AlgebraicGeometry/Hom/HomFunctorEtaleDescent.lean`.  Nothing else about the Hom
functor needs the data at all: the standing data, the Hom set at a test scheme and the
pullback of a homomorphism are unconditional.

Test schemes over the target are the costructured arrows from
`AlgebraicGeometry.schemeSpaceFunctor` — a scheme of the big fppf site regarded as an
algebraic space — so that a morphism of test schemes is a morphism of schemes commuting with
the two maps to the target.  The base-change machinery is stated for an arbitrary morphism
`f : X ⟶ Y` of algebraic spaces, which is its natural generality; the identically-named
methods of `AlgebraicGeometry.Space.ModuleMapSituation`, the standing data of Stacks 083F, are
the same constructions bound to that structure, and
`AlgebraicGeometry.Space.ModuleMapSituation.baseChangeSpace_eq` and its two siblings identify
them.

Quasi-coherence of the two modules is standing data, as in the source, and is never used for
the Hom functor itself: the Hom set is taken in all `𝒪_{X_T}`-modules.  Forming the
base-changed situation of Stacks 08JW does need it for the two pullbacks, and the pullback of a
quasi-coherent module along an arbitrary morphism of algebraic spaces is quasi-coherent — that
is Stacks 03GA, proved for an arbitrary morphism by
`AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite` — so
`AlgebraicGeometry.Space.HomSituation.baseChangedSituation` builds those two fields from the
quasi-coherence of `F` and `G` themselves and needs nothing further.

**Stacks 08JW is proved by whiskering, not by a hand-written naturality square.**  Both
relative Hom functors factor through `AlgebraicGeometry.Space.moduleHomOver`, indexed by the
algebraic spaces over `X` rather than by the test schemes, and the identification is the
composite of two whiskerings: `AlgebraicGeometry.Space.moduleHomOverPullback`, which is where
the comparison of Stacks 03LU is used, and the opposite of
`AlgebraicGeometry.Space.HomSituation.baseChangeOverIso`, whose components are the
pasted-pullback identifications and whose naturality is
`AlgebraicGeometry.Space.HomSituation.baseChangeFiberIso_naturality`, a pullback-uniqueness
argument.  Naturality in the test scheme is then automatic.  The single coherence with content
is `AlgebraicGeometry.Space.transportHom_modulePullbackTriangle`, one instance of the
associativity coherence of Stacks 03LU.

`AlgebraicGeometry.Space.HomSituation.homAt` is a `def` and not an `abbrev`, and the two
functoriality laws are deduced from `CategoryTheory.Functor.conjHom_id` and
`CategoryTheory.Functor.conjHom_comp` rather than proved in place.  Both choices are forced by
the cost of comparing the categories of modules involved: with the Hom set reducible, the
unifier unfolds it to the underlying homomorphisms of sheaves of modules and compares those
structurally, which does not terminate within the heartbeat limit, and a functoriality proof
written in place leaves a proof term the kernel does not finish checking.  Factoring the
computation through a general statement about an abstract comparison leaves only a syntactic
match at the point of use.

The module universe is the universe of the structure rings, as it is for
`AlgebraicGeometry.Space.modulePullback`.

## References

* [Stacks Project, Tag 08JT](https://stacks.math.columbia.edu/tag/08JT)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
* [Stacks Project, Tag 02X2](https://stacks.math.columbia.edu/tag/02X2)
* [Stacks Project, Tag 04U8](https://stacks.math.columbia.edu/tag/04U8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u m

section BaseChange

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : AlgebraicSpaces B S hS}

/-- The test schemes over an algebraic space: the schemes of the big fppf site of `S`,
regarded as algebraic spaces, equipped with a morphism to it. -/
abbrev SchemesOver (Y : AlgebraicSpaces B S hS) :=
  CostructuredArrow (schemeSpaceFunctor B S hS) Y

/-- A test scheme over `Z`, read as an algebraic space over `Z`.  Base change along the test
schemes is base change along the algebraic spaces over `Z`, restricted along this. -/
abbrev schemesOverToOver (Z : AlgebraicSpaces B S hS) : SchemesOver Z ⥤ Over Z :=
  CostructuredArrow.toOver (schemeSpaceFunctor B S hS) Z

/-! ### Base change along the algebraic spaces over the target -/

/-- The base change `X_T = X ×_Y T` of `f : X ⟶ Y` along an algebraic space `T` over `Y`. -/
def overBaseChange (f : X ⟶ Y) (T : Over Y) : AlgebraicSpaces B S hS :=
  AlgebraicSpaces.fiberProduct B S hS f T.hom

/-- The projection `X_T ⟶ X`. -/
def overProjection (f : X ⟶ Y) (T : Over Y) : overBaseChange f T ⟶ X :=
  ObjectProperty.homMk (pullback.fst f.hom T.hom.hom)

/-- The projection `X_T ⟶ T`. -/
def overInclusion (f : X ⟶ Y) (T : Over Y) : overBaseChange f T ⟶ T.left :=
  ObjectProperty.homMk (pullback.snd f.hom T.hom.hom)

/-- The morphism `X_U ⟶ X_T` of base changes induced by a morphism `U ⟶ T` of algebraic spaces
over `Y`. -/
def overBaseChangeMap (f : X ⟶ Y) {U T : Over Y} (g : U ⟶ T) :
    overBaseChange f U ⟶ overBaseChange f T :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS f T.hom).lift
    (overProjection f U)
    (overInclusion f U ≫ g.left)
    (by
      rw [Category.assoc, Over.w g]
      exact ObjectProperty.hom_ext _ pullback.condition)

/-- The morphisms of base changes commute with the projections to the source. -/
@[reassoc (attr := simp)]
theorem overBaseChangeMap_comp_projection (f : X ⟶ Y) {U T : Over Y} (g : U ⟶ T) :
    overBaseChangeMap f g ≫ overProjection f T = overProjection f U :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS f T.hom).lift_fst _ _ _

/-- The morphisms of base changes commute with the projections to the algebraic spaces over
`Y`. -/
@[reassoc (attr := simp)]
theorem overBaseChangeMap_comp_inclusion (f : X ⟶ Y) {U T : Over Y} (g : U ⟶ T) :
    overBaseChangeMap f g ≫ overInclusion f T = overInclusion f U ≫ g.left :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS f T.hom).lift_snd _ _ _

/-- A morphism into a base change is determined by its two projections. -/
theorem overBaseChange_hom_ext (f : X ⟶ Y) {T : Over Y} {W : AlgebraicSpaces B S hS}
    {k l : W ⟶ overBaseChange f T}
    (h₁ : k ≫ overProjection f T = l ≫ overProjection f T)
    (h₂ : k ≫ overInclusion f T = l ≫ overInclusion f T) : k = l :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS f T.hom).hom_ext h₁ h₂

/-- Base change along the identity is the identity. -/
@[simp]
theorem overBaseChangeMap_id (f : X ⟶ Y) (T : Over Y) :
    overBaseChangeMap f (𝟙 T) = 𝟙 (overBaseChange f T) := by
  refine overBaseChange_hom_ext f ?_ ?_ <;> simp

/-- Base change along a composite is the composite of the base changes. -/
theorem overBaseChangeMap_comp (f : X ⟶ Y) {V U T : Over Y} (g : V ⟶ U) (h : U ⟶ T) :
    overBaseChangeMap f (g ≫ h) = overBaseChangeMap f g ≫ overBaseChangeMap f h := by
  refine overBaseChange_hom_ext f ?_ ?_ <;> simp

/-- **The square of a morphism of algebraic spaces over the target is cartesian.**  The
morphism `X_U ⟶ X_T` of base changes induced by a morphism `U ⟶ T` of algebraic spaces over
`Y`, together with the two projections to those algebraic spaces, is a cartesian square over
the induced morphism.

Cartesian squares cancel on the right (`IsPullback.of_right`): the outer square, whose
composites are the projection `X_U ⟶ X` and the structure morphism of `U`, is cartesian, as is
the square defining `X_T` on its right, hence so is the square on the left. -/
theorem isPullback_overBaseChangeMap (f : X ⟶ Y) {U T : Over Y} (g : U ⟶ T) :
    IsPullback (overBaseChangeMap f g) (overInclusion f U) (overInclusion f T) g.left := by
  have ht : IsPullback (overProjection f T) (overInclusion f T) f T.hom :=
    AlgebraicSpaces.isPullback_fiberProduct B S hS f T.hom
  have hu : IsPullback (overProjection f U) (overInclusion f U) f U.hom :=
    AlgebraicSpaces.isPullback_fiberProduct B S hS f U.hom
  have hs : IsPullback (overBaseChangeMap f g ≫ overProjection f T) (overInclusion f U) f
      (g.left ≫ T.hom) := by
    rw [overBaseChangeMap_comp_projection, Over.w g]
    exact hu
  exact IsPullback.of_right hs (overBaseChangeMap_comp_inclusion f g) ht

/-- The base change of `f : X ⟶ Y` along the algebraic spaces over `Y`, as a functor to the
algebraic spaces over `X`: the projection `X_T ⟶ X` makes `X_T` an object over `X`, and the
transition maps are morphisms over `X`. -/
def overBaseChangeFunctor (f : X ⟶ Y) : Over Y ⥤ Over X where
  obj T := Over.mk (overProjection f T)
  map g := Over.homMk (overBaseChangeMap f g) (overBaseChangeMap_comp_projection f g)
  map_id T := by
    ext
    simp
  map_comp g h := by
    ext
    simp [overBaseChangeMap_comp]

/-! ### Base change along the test schemes over the target -/

/-- The base change `X_T = X ×_Y T` of `f : X ⟶ Y` along a test scheme `T` over `Y`. -/
def baseChangeSpace (f : X ⟶ Y) (T : SchemesOver Y) : AlgebraicSpaces B S hS :=
  overBaseChange f ((schemesOverToOver Y).obj T)

/-- The projection `X_T ⟶ X`. -/
def baseChangeProjection (f : X ⟶ Y) (T : SchemesOver Y) : baseChangeSpace f T ⟶ X :=
  overProjection f ((schemesOverToOver Y).obj T)

/-- The projection `X_T ⟶ T`. -/
def baseChangeInclusion (f : X ⟶ Y) (T : SchemesOver Y) :
    baseChangeSpace f T ⟶ (schemeSpaceFunctor B S hS).obj T.left :=
  overInclusion f ((schemesOverToOver Y).obj T)

/-- The morphism `X_U ⟶ X_T` of base changes induced by a morphism `U ⟶ T` of test
schemes. -/
def baseChangeMap (f : X ⟶ Y) {U T : SchemesOver Y} (g : U ⟶ T) :
    baseChangeSpace f U ⟶ baseChangeSpace f T :=
  overBaseChangeMap f ((schemesOverToOver Y).map g)

/-- The morphisms of base changes commute with the projections to the source. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_comp_projection (f : X ⟶ Y) {U T : SchemesOver Y} (g : U ⟶ T) :
    baseChangeMap f g ≫ baseChangeProjection f T = baseChangeProjection f U :=
  overBaseChangeMap_comp_projection f _

/-- The morphisms of base changes commute with the projections to the test schemes. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_comp_inclusion (f : X ⟶ Y) {U T : SchemesOver Y} (g : U ⟶ T) :
    baseChangeMap f g ≫ baseChangeInclusion f T =
      baseChangeInclusion f U ≫ (schemeSpaceFunctor B S hS).map g.left :=
  overBaseChangeMap_comp_inclusion f _

/-- Base change along a composite of morphisms of test schemes is the composite of the base
changes. -/
theorem baseChangeMap_comp (f : X ⟶ Y) {V U T : SchemesOver Y} (g : V ⟶ U) (h : U ⟶ T) :
    baseChangeMap f (g ≫ h) = baseChangeMap f g ≫ baseChangeMap f h := by
  rw [baseChangeMap, baseChangeMap, baseChangeMap, Functor.map_comp]
  exact overBaseChangeMap_comp f _ _

/-- **The square of a morphism of test schemes is cartesian.**  The morphism `X_U ⟶ X_T` of base
changes induced by a morphism `U ⟶ T` of test schemes, together with the two projections to the
test schemes, is a cartesian square over the induced morphism of test schemes.

Cartesian squares cancel on the right (`IsPullback.of_right`): the outer square, whose
composites are the projection `X_U ⟶ X` and the structure morphism of `U`, is cartesian, as is
the square defining `X_T` on its right, hence so is the square on the left. -/
theorem isPullback_baseChangeMap (f : X ⟶ Y) {U T : SchemesOver Y} (g : U ⟶ T) :
    IsPullback (baseChangeMap f g) (baseChangeInclusion f U) (baseChangeInclusion f T)
      ((schemeSpaceFunctor B S hS).map g.left) :=
  isPullback_overBaseChangeMap f ((schemesOverToOver Y).map g)

/-- The base change of `f : X ⟶ Y` along the test schemes over `Y`, as a functor to the
algebraic spaces over `X`: the projection `X_T ⟶ X` makes `X_T` an object over `X`, and the
transition maps are morphisms over `X`. -/
def baseChangeOver (f : X ⟶ Y) : SchemesOver Y ⥤ Over X :=
  schemesOverToOver Y ⋙ overBaseChangeFunctor f

end BaseChange

end AlgebraicGeometry.Space

end
