/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceBaseChange/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace

/-!
# Base change of projective space

A morphism `g : S' ⟶ S` induces a morphism `ℙⁿ_{S'} ⟶ ℙⁿ_S`, and `ℙⁿ_{S'}` is the fibre product of
`S'` and `ℙⁿ_S` over `S`.

## Main definitions

* `AlgebraicGeometry.projectiveSpaceOverMap`: the morphism `ℙⁿ_{S'} ⟶ ℙⁿ_S`.

## Main results

* `AlgebraicGeometry.isPullback_projectiveSpaceOverMap`: the square of `projectiveSpaceOverMap` and
  `g` is cartesian.

## References

* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- The morphism `ℙⁿ_{S'} ⟶ ℙⁿ_S` induced by a morphism `g : S' ⟶ S`. -/
noncomputable def projectiveSpaceOverMap (n : ℕ) {S' S : Scheme.{u}} (g : S' ⟶ S) :
    projectiveSpaceOver n S' ⟶ projectiveSpaceOver n S :=
  pullback.map _ _ _ _ g (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- The morphism `projectiveSpaceOverMap` commutes with the projections to projective space over the
integers. -/
theorem projectiveSpaceOverMap_snd (n : ℕ) {S' S : Scheme.{u}} (g : S' ⟶ S) :
    projectiveSpaceOverMap n g ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      projectiveSpaceOver.toIntegralAtUniverse n S' := by
  rw [projectiveSpaceOverMap, pullback.map]
  exact pullback.lift_snd _ _ _

/-- The morphism `projectiveSpaceOverMap` lies over `g`. -/
theorem projectiveSpaceOverMap_fst (n : ℕ) {S' S : Scheme.{u}} (g : S' ⟶ S) :
    projectiveSpaceOverMap n g ≫ pullback.fst (terminal.from S)
        (terminal.from (projectiveSpaceAtUniverse.{u} n)) =
      pullback.fst (terminal.from S')
        (terminal.from (projectiveSpaceAtUniverse.{u} n)) ≫ g := by
  rw [projectiveSpaceOverMap, pullback.map]
  exact pullback.lift_fst _ _ _

/-- The projective space `ℙⁿ_{S'}` is the fibre product of `S'` and `ℙⁿ_S` over `S`. -/
theorem isPullback_projectiveSpaceOverMap (n : ℕ) {S' S : Scheme.{u}} (g : S' ⟶ S) :
    IsPullback (projectiveSpaceOverMap n g)
      (pullback.fst (terminal.from S') (terminal.from (projectiveSpaceAtUniverse.{u} n)))
      (pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n))) g := by
  refine IsPullback.of_right ?_ (projectiveSpaceOverMap_fst n g)
    (IsPullback.of_hasPullback _ _).flip
  rw [projectiveSpaceOverMap_snd n g,
    show g ≫ terminal.from S = terminal.from S' from terminal.hom_ext _ _]
  exact (IsPullback.of_hasPullback _ _).flip

end AlgebraicGeometry

end
