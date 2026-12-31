/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/FlatAndRelativeDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.SymmetricAway.DegreeOneChart
public import SchemeTheory.ChowHomologyAndChernClasses.RelativeProj.Flat
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.ProjectiveSpaceMorphism
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective

/-!
# The projection of projective space and of a projective bundle

The structure morphism of `ℙⁿ_S` and the projection of the projective bundle of a free module are
flat and locally of finite type.

## Main results

* `AlgebraicGeometry.Proj.flat_toSpecZero_mvPolynomial`: `Proj` of a polynomial ring is flat over
  `Spec` of the degree-zero part of its grading by total degree.
* `AlgebraicGeometry.flat_projectiveSpaceOver`: the structure morphism of `ℙⁿ_S` is flat.
* `DCAG.SymGraded.flat_freeProjectiveBundleToBase`: the projection of the projective bundle
  `𝐏(𝒪_X^{n+1})` is flat: the bundle is `ℙⁿ_X` over `X`, by
  `DCAG.SymGraded.projectiveBundleIsoProjectiveSpace`, and `ℙⁿ_X` is flat over `X`.

## References

* [Stacks Project, Tag 02TX](https://stacks.math.columbia.edu/tag/02TX)
* [Stacks Project, Tag 01OE](https://stacks.math.columbia.edu/tag/01OE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TopologicalSpace

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

namespace AlgebraicGeometry

/-- `Proj` of a polynomial ring is flat over `Spec` of the degree-zero part of its grading by total
degree. -/
theorem Proj.flat_toSpecZero_mvPolynomial (R : Type u) [CommRing R] (σ : Type v) :
    Flat (Proj.toSpecZero (homogeneousSubmodule σ R)) :=
  Proj.flat_toSpecZero_of_flat_away (homogeneousSubmodule σ R) (X : σ → MvPolynomial σ R)
    (fun _ ↦ 1) (fun _ ↦ Nat.one_pos)
    (fun i ↦ DCAG.SymmetricAway.X_mem_homogeneousSubmodule_one i)
    (DCAG.SymmetricAway.adjoin_range_X_gradeZero R σ)
    (fun i ↦ DCAG.SymmetricAway.flatChartRing i)

/-- The spectrum of the degree-zero part of `ℤ[T₀, …, Tₙ]` is a terminal scheme. -/
def Proj.isTerminalSpecGradeZero (n : ℕ) :
    IsTerminal (Spec (.of (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ) 0))) :=
  specULiftZIsTerminal.{u}.ofIso
    (asIso (Spec.map
      ((DCAG.SymmetricAway.gradeZeroRingEquiv (ULift.{u} ℤ)
        (Fin (n + 1))).symm.toCommRingCatIso).hom))

/-- The integral model of projective `n`-space is flat over the terminal scheme. -/
theorem flat_terminal_from_projectiveSpaceAtUniverse (n : ℕ) :
    Flat (terminal.from (projectiveSpaceAtUniverse.{u} n)) := by
  have hiso := isIso_of_isTerminal (Proj.isTerminalSpecGradeZero.{u} n)
    terminalIsTerminal
    (terminal.from (Spec (.of (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ) 0))))
  have hsrc : IsZariskiLocalAtSource @Flat :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat)
  have := hsrc.toRespects
  have heq : terminal.from (projectiveSpaceAtUniverse.{u} n) =
      Proj.toSpecZero (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) ≫
        terminal.from (Spec (.of (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ) 0))) :=
    terminal.hom_ext _ _
  rw [heq]
  exact (MorphismProperty.cancel_right_of_respectsIso (P := @Flat)
    (Proj.toSpecZero (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)))
    (terminal.from (Spec (.of (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ) 0))))).mpr
    (Proj.flat_toSpecZero_mvPolynomial (ULift.{u} ℤ) (Fin (n + 1)))

/-- The structure morphism of `ℙⁿ_S` is flat. -/
instance flat_projectiveSpaceOver (n : ℕ) (S : Scheme.{u}) :
    Flat (projectiveSpaceOver n S ↘ S) :=
  have := flat_terminal_from_projectiveSpaceAtUniverse.{u} n
  inferInstanceAs (Flat (pullback.fst (terminal.from S) _))

/-- The structure morphism of `ℙⁿ_S` is locally of finite type, being proper. -/
instance locallyOfFiniteType_projectiveSpaceOver (n : ℕ) (S : Scheme.{u}) :
    LocallyOfFiniteType (projectiveSpaceOver n S ↘ S) :=
  have := isProper_projectiveSpaceOver n S
  inferInstance

end AlgebraicGeometry

namespace DCAG.SymGraded

variable (X : Scheme.{u}) (n : ℕ)

/-- The projection of the projective bundle `𝐏(𝒪_X^{n+1})` is locally of finite type: the bundle is
`ℙⁿ_X` over `X`, by `DCAG.SymGraded.projectiveBundleIsoProjectiveSpace`, and the structure morphism
of `ℙⁿ_X` is proper. -/
instance locallyOfFiniteType_freeProjectiveBundleToBase :
    LocallyOfFiniteType (freeProjectiveBundle (X := X) n).toBase := by
  rw [← projectiveBundleIsoProjectiveSpace_hom_comp_fst (X := X) n]
  exact inferInstanceAs (LocallyOfFiniteType
    ((projectiveBundleIsoProjectiveSpace (X := X) n).hom ≫ (projectiveSpaceOver n X ↘ X)))

/-- The projection of the projective bundle `𝐏(𝒪_X^{n+1})` is flat: the bundle is `ℙⁿ_X` over `X`,
by `DCAG.SymGraded.projectiveBundleIsoProjectiveSpace`, and `ℙⁿ_X` is flat over `X`. -/
instance flat_freeProjectiveBundleToBase :
    Flat (freeProjectiveBundle (X := X) n).toBase := by
  rw [← projectiveBundleIsoProjectiveSpace_hom_comp_fst (X := X) n]
  exact inferInstanceAs (Flat
    ((projectiveBundleIsoProjectiveSpace (X := X) n).hom ≫ (projectiveSpaceOver n X ↘ X)))

end DCAG.SymGraded
