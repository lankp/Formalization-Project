/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpaceProper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace

/-!
# Projective space is proper over its base

## Main results

* `AlgebraicGeometry.projectiveSpaceOver.isProper`: `ℙⁿ_S` is proper over `S`.
* `AlgebraicGeometry.projectiveSpaceOver.isSeparated`: `ℙⁿ_S` is separated if `S` is.

## References

* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
* [Stacks Project, Tag 01NH](https://stacks.math.columbia.edu/tag/01NH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The integral model of projective `n`-space is proper over the terminal scheme. -/
theorem isProper_terminalFrom_projectiveSpaceAtUniverse (n : ℕ) :
    IsProper (terminal.from (projectiveSpaceAtUniverse.{u} n)) := by
  let R := ULift.{u} ℤ
  let A := MvPolynomial (Fin (n + 1)) R
  let 𝒜 : ℕ → Submodule R A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  let : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  let A₀ := 𝒜 0
  let e : R ≃+* A₀ := RingEquiv.ofBijective (algebraMap R A₀)
    ⟨fun r s hrs ↦ MvPolynomial.C_injective (Fin (n + 1)) R (congrArg Subtype.val hrs), by
      intro p
      have hp0 : p.val.totalDegree = 0 :=
        (MvPolynomial.totalDegree_zero_iff_isHomogeneous (σ := Fin (n + 1))).2
          p.property
      exact ⟨p.val.coeff 0,
        Subtype.ext ((MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := p.val)).mp hp0).symm⟩⟩
  let : IsScalarTower R A₀ A := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.FiniteType A₀ A := .of_restrictScalars_finiteType R A₀ A
  let eSpec : Spec (.of A₀) ≅ ⊤_ Scheme :=
    Scheme.Spec.mapIso e.toCommRingCatIso.op ≪≫
      specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal
  rw [show terminal.from (projectiveSpaceAtUniverse.{u} n) =
    AlgebraicGeometry.Proj.toSpecZero 𝒜 ≫ eSpec.hom from terminalIsTerminal.hom_ext _ _]
  exact MorphismProperty.comp_mem @IsProper (AlgebraicGeometry.Proj.toSpecZero 𝒜) eSpec.hom
    inferInstance inferInstance

namespace projectiveSpaceOver

/-- Projective `n`-space over a scheme `S` is proper over `S`.  In particular `ℙⁿ_S ⟶ S` is
universally closed, which is [Stacks, Tag 01NH], assertion (4). -/
@[stacks 01NH "universally closed"]
instance isProper (n : ℕ) (S : Scheme.{u}) : IsProper ((projectiveSpaceOver n S) ↘ S) :=
  IsProper.isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n))).flip
    (isProper_terminalFrom_projectiveSpaceAtUniverse n)

/-- Projective `n`-space over a separated scheme is separated. -/
instance isSeparated (n : ℕ) (S : Scheme.{u}) [Scheme.IsSeparated S] :
    Scheme.IsSeparated (projectiveSpaceOver n S) := by
  refine ⟨?_⟩
  rw [show terminal.from (projectiveSpaceOver n S) =
      (projectiveSpaceOver n S ↘ S) ≫ terminal.from S from terminal.hom_ext _ _]
  infer_instance

end projectiveSpaceOver

end AlgebraicGeometry
