/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FreeGroupSchemeQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAffineAvoidance.AmpleFiniteSet
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.ProjImmersion
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.QuasiAffineAndImmersion
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.OverField.ActionGroupoid
public import SchemeTheory.GroupoidSchemes.Pullback
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffine
public import SchemeTheory.MorphismsOfSchemes.Projective.Basic
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientCharts
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The quotient of a scheme by a free action of a finite locally free group scheme

Let `G` be a group scheme over a scheme `S`, finite locally free over `S`, acting freely on a
scheme `X` over `S`. If every finite set of points of `X` lying in a single fibre of `X ⟶ S` is
contained in an affine open of `X` — which holds under each of the seven alternatives of
condition (3) of Stacks 07S7 — then the fppf quotient sheaf `X/G` is a scheme, the quotient
morphism `X ⟶ X/G` is surjective and finite locally free, the shear morphism
`G ×_S X ⟶ X ×_{X/G} X` is an isomorphism, and `X ⟶ X/G` has sections fppf locally.

## Main definitions

* `AlgebraicGeometry.HasAffineFinitePointsInFibres`: every finite set of points contained in a
  single fibre of a morphism lies in an affine open of the source.

## Implementation notes

The action groupoid is `AlgebraicGeometry.groupoidSchemeOfAction` with the base taken to be `S`
itself, so its objects are `X` pushed along the identity of `S`; on underlying schemes and on
underlying morphisms that push is the identity, and the groupoid's structure morphisms are read
as the projection `G ×_S X ⟶ X` and the action.

For any groupoid scheme the identity, the inverse and the composition are the reflexivity,
symmetry and transitivity witnesses of `CategoryTheory.EquivalenceRelation`, and the object of
composable arrows is the pullback that structure asks for, so joint monicity of the target and
the source makes it an equivalence relation (Groupoids, Lemma 39.10.3). For the action groupoid
joint monicity is monicity of `(g, x) ↦ (g · x, x)`, which is Stacks 07S2 in the form
`AlgebraicGeometry.isFreeAction_iff_mono_leftSMul`.

The torsor property is stated as the two conditions of Groupoids, Definition 39.11.3 rather than
with `AlgebraicGeometry.IsFppfTorsor`, which concerns an action of a group scheme over the
quotient.

## References

* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
* [Stacks Project, Tag 049A](https://stacks.math.columbia.edu/tag/049A)
* [Stacks Project, Tag 07S2](https://stacks.math.columbia.edu/tag/07S2)
* [Stacks Project, Tag 07S6](https://stacks.math.columbia.edu/tag/07S6)
* [Stacks Project, Tag 07S7](https://stacks.math.columbia.edu/tag/07S7)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open DCAG.Groupoids DCAG.Morphisms
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry

/-- Every finite set of points contained in a single fibre of `f : X ⟶ S` is contained in an
affine open of `X`. -/
def HasAffineFinitePointsInFibres {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∀ (s : S) (E : Set X), E.Finite → (∀ x ∈ E, f.base x = s) →
    ∃ U : X.Opens, IsAffineOpen U ∧ E ⊆ (U : Set X)

variable {S : Scheme.{u}} (G X : Over S) [GrpObj G] [ModObj G X]

/-- The inverse of the action groupoid is an involution. -/
theorem actionGroupoidInverse_involutive :
    actionInverse (Over.mk (𝟙 S)) G X ≫ actionInverse (Over.mk (𝟙 S)) G X = 𝟙 (G ⊗ X) :=
  DCAG.Groupoids.ActionGroupoid.inverse_comp_inverse G X

/-- The inverse of the action groupoid is an isomorphism. -/
instance isIso_actionGroupoidInverse : IsIso (actionInverse (Over.mk (𝟙 S)) G X) :=
  ⟨actionInverse (Over.mk (𝟙 S)) G X, actionGroupoidInverse_involutive G X,
    actionGroupoidInverse_involutive G X⟩

end AlgebraicGeometry

end
