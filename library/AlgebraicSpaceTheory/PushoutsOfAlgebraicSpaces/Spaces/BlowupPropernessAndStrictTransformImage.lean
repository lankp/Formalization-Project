/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupPropernessAndStrictTransformImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Fpqc.UniversallyClosed
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FinitePresentationFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowup
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Closed subspaces of a fibre product and strict transforms

Let `X ⟶ T ⟵ Y` be morphisms of algebraic spaces over `S`, `Z ⊆ X ×_T Y` a closed subspace and `b :
X' ⟶ X` a morphism.

## Main definitions

* `AlgebraicGeometry.Space.fiberProductFirst`: the projection `X ×_T Y ⟶ X`
* `AlgebraicGeometry.Space.closedSubspaceSpace`: a closed subspace as an algebraic space
* `AlgebraicGeometry.Space.closedSubspaceFirst`: the morphism `Z ⟶ X`
* `AlgebraicGeometry.Space.strictTransformToAmbient`: the morphism from the strict transform of `Z`
  to `(X ×_T Y) ×_X X'`

## References

* [Stacks Project, Tag 0F49](https://stacks.math.columbia.edu/tag/0F49)
* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The ambient fibre products of Stacks 0F49 -/

section Ambient

variable {T X Y X' : AlgebraicSpaces B S hS}

/-- The projection `X ×_T Y ⟶ X`.  It abbreviates `pullback.fst`. -/
noncomputable abbrev fiberProductFirst (p : X ⟶ T) (q : Y ⟶ T) :
    AlgebraicSpaces.fiberProduct B S hS p q ⟶ X :=
  ObjectProperty.homMk (pullback.fst p.hom q.hom)

/-- A closed subspace of an algebraic space over `S`, as an algebraic space over `S`.  It
abbreviates a pair. -/
abbrev closedSubspaceSpace (W : AlgebraicSpaces B S hS) (Z : ClosedSubspaces B S hS W.1) :
    AlgebraicSpaces B S hS :=
  ⟨Z.1.toFunctor, Z.2.1⟩

/-- The morphism from a closed subspace `Z ⊆ X ×_T Y` to `X`.  It abbreviates a composite. -/
noncomputable abbrev closedSubspaceFirst (p : X ⟶ T) (q : Y ⟶ T)
    (Z : ClosedSubspaces B S hS (AlgebraicSpaces.fiberProduct B S hS p q).1) :
    closedSubspaceSpace B S hS (AlgebraicSpaces.fiberProduct B S hS p q) Z ⟶ X :=
  ObjectProperty.homMk (Z.1.ι ≫ (fiberProductFirst B S hS p q).hom)

/-- The morphism `Z ×_X X' ⟶ (X ×_T Y) ×_X X'` induced by a closed subspace `Z ⊆ X ×_T Y`. -/
noncomputable def strictTransformToAmbient (p : X ⟶ T) (q : Y ⟶ T) (b : X' ⟶ X)
    (Z : ClosedSubspaces B S hS (AlgebraicSpaces.fiberProduct B S hS p q).1) :
    (strictTransformPullback B S hS (closedSubspaceFirst B S hS p q Z) b).1 ⟶
      (strictTransformPullback B S hS (fiberProductFirst B S hS p q) b).1 :=
  pullback.lift (f := (fiberProductFirst B S hS p q).hom) (g := b.hom)
    (pullback.fst (closedSubspaceFirst B S hS p q Z).hom b.hom ≫ Z.1.ι)
    (pullback.snd (closedSubspaceFirst B S hS p q Z).hom b.hom)
    ((Category.assoc _ _ _).trans pullback.condition)

end Ambient

end AlgebraicGeometry.Space
