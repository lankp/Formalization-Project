/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpaceZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjOfPolynomialOneVariable
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace

/-!
# Projective `0`-space over a scheme is that scheme

## Main definitions

* `AlgebraicGeometry.isTerminalProjectiveSpaceAtUniverseZero`: `ℙ⁰_ℤ` is a terminal scheme.
* `AlgebraicGeometry.projectiveSpaceOver.zeroIsoBase`: the isomorphism `ℙ⁰_S ≅ S`.

## Main results

* `AlgebraicGeometry.projectiveSpaceOver.isIso_zero_over`: the structure morphism `ℙ⁰_S ⟶ S` is an
  isomorphism.

## References

* [Stacks Project, Tag 01MI](https://stacks.math.columbia.edu/tag/01MI)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- The integral model `ℙ⁰_ℤ` of projective `0`-space is a terminal scheme. -/
noncomputable def isTerminalProjectiveSpaceAtUniverseZero :
    IsTerminal (projectiveSpaceAtUniverse.{u} 0) :=
  specULiftZIsTerminal.{u}.ofIso
    (ProjectiveSpace.oneVariableProjIsoSpec (ULift.{u} ℤ)).symm

/-- The morphism from `ℙ⁰_ℤ` to the terminal scheme is an isomorphism. -/
instance isIso_terminalFrom_projectiveSpaceAtUniverse_zero :
    IsIso (terminal.from (projectiveSpaceAtUniverse.{u} 0)) :=
  isIso_of_isTerminal isTerminalProjectiveSpaceAtUniverseZero terminalIsTerminal _

namespace projectiveSpaceOver

/-- The structure morphism `ℙ⁰_S ⟶ S` is an isomorphism. -/
instance isIso_zero_over (S : Scheme.{u}) : IsIso (projectiveSpaceOver 0 S ↘ S) :=
  pullback_fst_iso_of_right_iso _ _

/-- The isomorphism `ℙ⁰_S ≅ S` given by the structure morphism. -/
noncomputable def zeroIsoBase (S : Scheme.{u}) : projectiveSpaceOver 0 S ≅ S :=
  asIso (projectiveSpaceOver 0 S ↘ S)

/-- The isomorphism `ℙ⁰_S ≅ S` is the structure morphism. -/
@[simp] theorem zeroIsoBase_hom (S : Scheme.{u}) :
    (zeroIsoBase S).hom = projectiveSpaceOver 0 S ↘ S :=
  rfl

/-- The inverse of `ℙ⁰_S ≅ S` is a section of the structure morphism. -/
@[simp] theorem zeroIsoBase_inv_comp_over (S : Scheme.{u}) :
    (zeroIsoBase S).inv ≫ projectiveSpaceOver 0 S ↘ S = 𝟙 S := by
  rw [← zeroIsoBase_hom S, Iso.inv_hom_id]

end projectiveSpaceOver

end AlgebraicGeometry
