/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/StageSubmodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.StageAnnihilator
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradeBasis

/-!
# Finite variable stages as submodules, and transfer of bases into the ambient algebra

A homogeneous piece of a graded divided-power polynomial algebra is exhausted by its
intersections with the finite variable stages, and a monotone family of bases for those
intersections makes it free. Both halves of that sentence need the stages as `R`-submodules of
the ambient algebra rather than as abstract algebras in their own right: the intersection does
not otherwise typecheck, and the bases of the successive stages have to be compared inside one
module.

This file supplies the submodule picture and the transfer. A stage is a subring containing every
scalar, hence an `R`-submodule; the stages increase with their index set and exhaust the algebra.
A ring homomorphism from a one-variable extension into the ambient algebra which commutes with
the base-ring structure maps is `R`-linear, and if it detects the ambient grading and lands onto
a stage it carries a basis of a homogeneous piece of the extension to a basis of the
corresponding piece of that stage.

Transfer is stated into the *ambient* algebra, not onto the next stage: the next stage carries no
`R`-algebra structure of its own until the successor clause is applied again at a further index,
whereas the composite of a successor equivalence with the inclusion of a stage is `R`-linear as
soon as the current stage's structure is the restriction of the ambient one.

## Main definitions

* `DividedPowers.TateResolution.subringSubmodule` — a subring stable under the scalars, as an
  `R`-submodule.
* `DividedPowers.TateResolution.finiteVariableStageSubmodule` — a finite variable stage as an
  `R`-submodule of the ambient algebra.
* `DividedPowers.TateResolution.stageRingHom` — a successor equivalence read in the ambient
  algebra.

## Main results

* `DividedPowers.TateResolution.iSup_inf_finiteVariableStageSubmodule` — the stages exhaust every
  homogeneous piece.

## References

* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w z

section SubringSubmodule

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- A subring of an `R`-algebra which is stable under the scalars, as an `R`-submodule. -/
public def subringSubmodule (s : Subring A) (hs : ∀ (r : R) (x : A), x ∈ s → r • x ∈ s) :
    Submodule R A where
  carrier := s
  add_mem' := s.add_mem
  zero_mem' := s.zero_mem
  smul_mem' r x hx := hs r x hx

end SubringSubmodule

section Stage

variable {R : Type u} {P : Type v} {A : Type w}
  [CommRing R] [Ring P] [Algebra R P] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]

/-- A finite variable stage, as an `R`-submodule of the ambient algebra. A stage is a subring
containing the image of every scalar, so this is the stage itself with its `R`-module
structure restricted from the ambient algebra. -/
public def finiteVariableStageSubmodule (γ : DividedPowerStructure 𝒜) (ι : P →ₐ[R] A)
    {J : Type z} (T : J → A) (S : Finset J) : Submodule R A :=
  subringSubmodule (finiteVariableStage γ ι T S) (by
    intro r x hx
    exact smul_mem_finiteVariableStage T S r hx)

/-- The finite variable stages exhaust every homogeneous piece of the ambient algebra: a
homogeneous element lies in one of them already, so the intersections of the stages with a
homogeneous piece have that piece as their join. This is the exhaustion hypothesis of
`free_submodule_of_directed_bases`. -/
public theorem iSup_inf_finiteVariableStageSubmodule (γ : DividedPowerStructure 𝒜)
    (ι : P →ₐ[R] A) {J : Type z} (T : J → A)
    (hfinite : ∀ x : A, ∃ S : Finset J, x ∈ finiteVariableStage γ ι T S) (m : ℕ) :
    ⨆ S : Finset J, (𝒜 m ⊓ finiteVariableStageSubmodule γ ι T S) = 𝒜 m := by
  refine le_antisymm (iSup_le fun _ => inf_le_left) fun x hx => ?_
  obtain ⟨S, hS⟩ := hfinite x
  exact Submodule.mem_iSup_of_mem S ⟨hx, hS⟩

end Stage

section StageEmbedding

variable {R : Type u} {P : Type v} {A : Type w} {B : Type w}
  [CommRing R] [Ring P] [Algebra R P] [Ring A] [Algebra R A] [Ring B]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]

/-- The composite of a ring equivalence onto a finite variable stage with the inclusion of that
stage into the ambient algebra. This is the map along which the successor clause of a graded
divided-power polynomial algebra transfers bases. -/
public def stageRingHom (γ : DividedPowerStructure 𝒜) (ι : P →ₐ[R] A) {J : Type z} (T : J → A)
    (U : Finset J) (e : B ≃+* finiteVariableStage γ ι T U) : B →+* A :=
  (finiteVariableStage γ ι T U).subtype.comp (e : B →+* finiteVariableStage γ ι T U)

/-- A successor equivalence read in the ambient algebra is onto the stage. -/
public theorem exists_stageRingHom_eq (γ : DividedPowerStructure 𝒜) (ι : P →ₐ[R] A) {J : Type z}
    (T : J → A) (U : Finset J) (e : B ≃+* finiteVariableStage γ ι T U) (y : A)
    (hy : y ∈ finiteVariableStageSubmodule γ ι T U) :
    ∃ x : B, stageRingHom γ ι T U e x = y :=
  ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩

end StageEmbedding

end DividedPowers.TateResolution

end
