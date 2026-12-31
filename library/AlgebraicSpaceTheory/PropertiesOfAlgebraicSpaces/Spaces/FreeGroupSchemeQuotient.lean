/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FreeGroupSchemeQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientCharts
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.GroupoidSchemes.OverField.ActionGroupoid
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.MorphismsOfSchemes.Projective.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAffineAvoidance.AmpleFiniteSet
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.ProjImmersion
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite sets of points in fibres, and the inverse of the action groupoid

Let `G` be a group scheme over a scheme `S` which acts on a scheme `X` over `S`. The inverse of the
groupoid of the action is an involution, hence an isomorphism. The condition that finite sets of
points in a fibre lie in affine opens is the one under which quotients of `X` by `G` are formed.

## Main definitions

* `AlgebraicGeometry.HasAffineFinitePointsInFibres`: every finite set of points contained in a
  single fibre of a morphism lies in an affine open of the source.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open DCAG.Groupoids
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry

/-- Every finite set of points contained in a single fibre of `f : X ⟶ S` is contained in an affine
open of `X`. -/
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
