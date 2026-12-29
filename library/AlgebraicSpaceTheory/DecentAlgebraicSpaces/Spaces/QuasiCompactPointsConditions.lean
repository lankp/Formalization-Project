/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactPointsConditions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.QuasiCompactMonomorphicFieldRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopologyUnique
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# The six conditions of Stacks 03JV on a point of an algebraic space

Stacks 03JV lists six conditions on a point `x` of an algebraic space `X` over a scheme `S`
and asserts that they are equivalent. Condition (4), the one which Stacks 03I8 turns into the
definition of a decent algebraic space, is
`AlgebraicGeometry.Space.HasQuasiCompactMonomorphicFieldRepresentative`. This file states the
other five, together with the three implications between them that the source calls immediate or
clear.

## Main definitions

* `AlgebraicGeometry.Space.HasFiniteFibresOnEveryAffineEtaleChart` is condition (1):
  for every affine `U` and every étale `U ⟶ X`, the fibres over `x` of `|U| → |X|` and of
  `|R| → |X|`, where `R = U ×_X U`, are both finite.
* `AlgebraicGeometry.Space.HasQuasiCompactFieldRepresentative` is condition (5) and
  `AlgebraicGeometry.Space.EveryFieldRepresentativeIsQuasiCompact` is condition (6).
* `AlgebraicGeometry.Space.chartFibre` and `AlgebraicGeometry.Space.relationFibre`: the fibres
  of `|U| → |X|` and of `|R| → |X|` above `x`, in terms of which conditions (1) and (2) are
  stated.

## Implementation notes

The six conditions are separate `def`s, as condition (4) already is. The equivalence of the six
conditions, which is what Tag 03JV asserts, is not proved here; the three theorems are exactly the
three implications the source itself calls immediate or clear.

`|R| → |X|` is the composite of either projection of the presheaf pullback `h_U ×_X h_U` with
the chart, the two composites being equal by `CategoryTheory.Limits.pullback.condition`; the
first projection is used. No separate model of the relation is needed, since the points of a
presheaf pullback are already the points of the relation.

Condition (2) renders the source's "`∐ U_i → X` is surjective" as
`AlgebraicGeometry.Space.IsSurjective` — Stacks 03ME, surjectivity on the point sets of
Tag 03BU — applied to the `CategoryTheory.Limits.Sigma.desc` of the family. This departs from
the source in two ways. First, the coproduct is taken
in the presheaf category and not in schemes; the two agree for this purpose, because a
section of a presheaf coproduct over an object of the site lies in exactly one summand, so
the maps `|U_i| → |∐ h_{U_i}|` are jointly surjective and surjectivity of the descended map
is equivalent to joint surjectivity of the family on points, which is in turn what
surjectivity of the scheme-level `∐ U_i → X` says. Second, the index type is required to
live in the working universe, which the presheaf coproduct needs; this makes the existential
of condition (2) formally *stronger* than the source's, and is harmless here only because
the covering families Tag 03FX produces for an algebraic space are indexed by a type of that
universe. The source's `U_i` are schemes and are not required to be affine, so no affineness
hypothesis appears in condition (2).

In condition (3) "the fibre product `Spec(k) ×_X U` is a finite scheme over `k`" is
`AlgebraicGeometry.Space.IsFinite` of Tag 03ZP applied to the first projection of the
presheaf pullback. Both sides of that projection are representable — `U` is a scheme and the
base change of an étale chart along `Spec(k) ⟶ X` is one — so Tag 03ZP's affine-local
condition on it is finiteness of the corresponding morphism of schemes.

## References

* [Stacks Project, Tag 03JV](https://stacks.math.columbia.edu/tag/03JV)
* [Stacks Project, Tag 03JU](https://stacks.math.columbia.edu/tag/03JU)
* [Stacks Project, Tag 03ME](https://stacks.math.columbia.edu/tag/03ME)
* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### The two fibres above a point -/

/-- The fibre of `|U| → |F|` above a point `x` of `|F|`, for a chart `φ : h_U ⟶ F`. -/
abbrev chartFibre {U : BigFppfOver B S hS} (φ : yoneda.obj U ⟶ F) (x : points B S hS F) :
    Set (points B S hS (yoneda.obj U)) :=
  {a | pointsMap B S hS (yoneda.obj U) φ a = x}

/-- The fibre of `|R| → |F|` above a point `x` of `|F|`, where `R = h_U ×_F h_U` is the
relation attached to a chart `φ : h_U ⟶ F` and `|R| → |F|` is the composite of the first
projection with `φ`. -/
abbrev relationFibre {U : BigFppfOver B S hS} (φ : yoneda.obj U ⟶ F) (x : points B S hS F) :
    Set (points B S hS (pullback φ φ)) :=
  {r | pointsMap B S hS (pullback φ φ) (pullback.fst φ φ ≫ φ) r = x}

/-! ### Conditions (1) and (2): finite fibres on charts -/

/-- **Stacks 03JV, condition (1).** For every affine scheme `U` and every étale morphism
`φ : h_U ⟶ F`, setting `R = h_U ×_F h_U`, the fibres of `|U| → |F|` and of `|R| → |F|`
above `x` are both finite. -/
@[stacks 03JV "part (1)"]
def HasFiniteFibresOnEveryAffineEtaleChart (x : points B S hS F) : Prop :=
  ∀ U : BigFppfOver B S hS, IsAffine ((BigFppfOver.toScheme B S hS).obj U) →
    ∀ φ : yoneda.obj U ⟶ F, IsEtale B S hS φ →
      (chartFibre B S hS F φ x).Finite ∧ (relationFibre B S hS F φ x).Finite

/-! ### Conditions (5) and (6): quasi-compact field-valued representatives -/

/-- **Stacks 03JV, condition (5).** Some field-valued point in the class of `x` presents it
by a quasi-compact morphism, the monomorphism condition of condition (4) being dropped. -/
@[stacks 03JV "part (5)"]
def HasQuasiCompactFieldRepresentative (x : points B S hS F) : Prop :=
  ∃ p : FieldValuedPoint B S hS F,
    p.class B S hS F = x ∧ IsQuasiCompact B S hS (fieldMorphism B S hS F p)

end AlgebraicGeometry.Space

end
