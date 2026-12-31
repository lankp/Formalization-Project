/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatteningByBlowup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowup
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule

/-!
# Flattening blowups

Notation of Stacks 087C: a module on a space over `A` becomes flat and of finite presentation after
an admissible blowup of `A`.

## Main definitions

* `AlgebraicGeometry.Space.OpenSubspaces.toSpace`: an open subspace as an algebraic space.
* `AlgebraicGeometry.Space.restrictOver`: the restriction of `f : X ⟶ A` over an open subspace of
  `A`.
* `AlgebraicGeometry.Space.IsFlatteningBlowup`: flattening blowups.

## References

* [Stacks Project, Tag 087C](https://stacks.math.columbia.edu/tag/087C)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {A X : AlgebraicSpaces B S hS}

/-- An open subspace as an algebraic space. -/
abbrev OpenSubspaces.toSpace (U : OpenSubspaces B S hS A.1) : AlgebraicSpaces B S hS :=
  ⟨U.1.toFunctor, U.2.1⟩

/-- The inclusion of an open subspace. -/
abbrev OpenSubspaces.toSpaceι (U : OpenSubspaces B S hS A.1) : U.toSpace ⟶ A :=
  ObjectProperty.homMk U.1.ι

/-- The restriction `X_U = X ×_A U` of `f : X ⟶ A` over an open subspace `U` of `A`. -/
abbrev restrictOver (f : X ⟶ A) (U : OpenSubspaces B S hS A.1) : AlgebraicSpaces B S hS :=
  AlgebraicSpaces.fiberProduct B S hS f U.toSpaceι

/-- The inclusion `X_U ⟶ X`. -/
abbrev restrictOverι (f : X ⟶ A) (U : OpenSubspaces B S hS A.1) : restrictOver f U ⟶ X :=
  ObjectProperty.homMk (pullback.fst f.hom U.toSpaceι.hom)

/-- The restriction `X_U ⟶ U` of `f`. -/
abbrev restrictOverHom (f : X ⟶ A) (U : OpenSubspaces B S hS A.1) :
    restrictOver f U ⟶ U.toSpace :=
  ObjectProperty.homMk (pullback.snd f.hom U.toSpaceι.hom)

/-- The morphism `b : A' ⟶ A` is the blowup of `A` in `Z`, where `Z` is of finite presentation and
disjoint from `U`, and the strict transform of `F` along `b` is of finite presentation and flat over
`A'`. -/
abbrev IsFlatteningBlowup {A' : AlgebraicSpaces B S hS} (f : X ⟶ A)
    (F : Modules.{u, u} B S hS X.1 X.2) (U : OpenSubspaces B S hS A.1)
    (Z : ClosedSubspaces B S hS A.1) (b : A' ⟶ A) : Prop :=
  IsFinitePresentation B S hS Z.1.ι ∧
    Disjoint (subspacePointSet B S hS A.1 U.1) (subspacePointSet B S hS A.1 Z.1) ∧
    IsBlowupAlong B S hS Z b ∧
    (strictTransformSheaf B S hS f b (Z.1.preimage b.hom) F).IsFinitePresentationOnSite ∧
    IsFlatOver B S hS (strictTransformPullback B S hS f b).2
      (strictTransformPullbackToBlowUp B S hS f b).hom
      (strictTransformSheaf B S hS f b (Z.1.preimage b.hom) F)

end AlgebraicGeometry.Space

end
