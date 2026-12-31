/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceNoetherian/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceProper
public import SchemeTheory.LimitsOfSchemes.ProjectiveSpace
public import SchemeTheory.Varieties.AmpleCurve.Basic

/-!
# Projective space over a locally Noetherian scheme

Projective `n`-space over a locally Noetherian scheme `S` is locally Noetherian, since `ℙⁿ_ℤ ⟶ Spec
ℤ` is locally of finite type.

## Main results

* `MvPolynomial.algebraMap_homogeneousSubmodule_zero_surjective`: The degree-zero part of the
  total-degree grading of a polynomial ring is the image of the coefficient ring: a polynomial
  homogeneous of degree `0` is a constant.
* `MvPolynomial.finiteType_homogeneousSubmodule_zero`: The degree-zero part of the total-degree
  grading of a polynomial ring is of finite type over the coefficient ring, being a quotient of it.
* `AlgebraicGeometry.locallyOfFiniteType_terminal_from_projectiveSpaceAtUniverse`: The structure
  morphism of the integral model of projective space is locally of finite type.
* `AlgebraicGeometry.projectiveSpaceOver_isLocallyNoetherian`: Projective space over a locally
  Noetherian scheme is locally Noetherian.

## References

* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
* [Stacks Project, Tag 01T6](https://stacks.math.columbia.edu/tag/01T6)
* [Stacks Project, Tag 08A4](https://stacks.math.columbia.edu/tag/08A4)
-/

@[expose] public section

open CategoryTheory Limits MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace SetLike.GradeZero

/-- The tower `R → 𝒜 0 → A` for a grading of an `R`-algebra `A` by `R`-submodules. -/
theorem isScalarTower {ι R A : Type*} [AddMonoid ι] [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ι → Submodule R A) [SetLike.GradedMonoid 𝒜] : IsScalarTower R (𝒜 0) A :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ by simp

end SetLike.GradeZero

namespace MvPolynomial

variable (σ : Type*) (R : Type*) [CommRing R]

/-- The degree-zero part of the total-degree grading of a polynomial ring is the image of the
coefficient ring: a polynomial homogeneous of degree `0` is a constant. -/
theorem algebraMap_homogeneousSubmodule_zero_surjective :
    Function.Surjective (algebraMap R (homogeneousSubmodule σ R 0)) := by
  rintro ⟨p, hp⟩
  rw [homogeneousSubmodule_zero, Submodule.mem_one] at hp
  obtain ⟨r, hr⟩ := hp
  exact ⟨r, Subtype.ext hr⟩

/-- The degree-zero part of the total-degree grading of a polynomial ring is of finite type over
the coefficient ring, being a quotient of it. -/
theorem finiteType_homogeneousSubmodule_zero :
    Algebra.FiniteType R (homogeneousSubmodule σ R 0) :=
  .of_surjective (Algebra.ofId R _) (algebraMap_homogeneousSubmodule_zero_surjective σ R)

/-- A polynomial ring in finitely many variables is of finite type over the degree-zero part of
its total-degree grading: it is already of finite type over the coefficient ring, which maps into
that degree-zero part. -/
instance finiteType_of_homogeneousSubmodule_zero [Finite σ] :
    Algebra.FiniteType (homogeneousSubmodule σ R 0) (MvPolynomial σ R) :=
  have := SetLike.GradeZero.isScalarTower (homogeneousSubmodule σ R)
  .of_restrictScalars_finiteType R _ _

end MvPolynomial

namespace AlgebraicGeometry

universe u

/-- The structure morphism of the integral model of projective space is locally of finite type. -/
@[ega "II 2.7.1" "locally of finite type"]
theorem locallyOfFiniteType_terminal_from_projectiveSpaceAtUniverse (n : ℕ) :
    LocallyOfFiniteType (terminal.from (projectiveSpaceAtUniverse.{u} n)) := by
  set 𝒜 := homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)
  let φ : CommRingCat.of (ULift.{u} ℤ) ⟶ CommRingCat.of (𝒜 0) :=
    CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) (𝒜 0))
  let e : Spec (CommRingCat.of (ULift.{u} ℤ)) ≅ ⊤_ Scheme.{u} :=
    specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal
  have hfactor : terminal.from (projectiveSpaceAtUniverse.{u} n) =
      (Proj.toSpecZero 𝒜 ≫ Spec.map φ) ≫ e.hom := terminal.hom_ext _ _
  rw [hfactor]
  refine MorphismProperty.comp_mem _ _ _
    (MorphismProperty.comp_mem _ _ _ inferInstance ?_) inferInstance
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr (finiteType_homogeneousSubmodule_zero _ _)

/-- Projective space over a locally Noetherian scheme is locally Noetherian. See also
[EGA, I 6.3.8]. -/
theorem projectiveSpaceOver_isLocallyNoetherian (n : ℕ) (S : Scheme.{u})
    [IsLocallyNoetherian S] : IsLocallyNoetherian (projectiveSpaceOver n S) :=
  have := locallyOfFiniteType_terminal_from_projectiveSpaceAtUniverse.{u} n
  inferInstance

end AlgebraicGeometry
