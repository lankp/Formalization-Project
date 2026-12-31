/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/GlobalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyMonomial
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.ZeroTwist

/-!
# The global functions on projective space

For a commutative ring `R` the ring of global functions on `ℙⁿ_R` is `R`.  Serre's computation gives
`H⁰(ℙⁿ_R, 𝒪) ≅ R` as modules, and a ring that is free of rank one as a module over `R` is `R`.

## Main definitions

* `twistCohomologyZeroIsoGlobalSections`: the isomorphism of `H⁰(ℙⁿ_R, 𝒪(0))` with the global
  functions.
* `globalSectionsLinearEquivCoeff`: the isomorphism of modules of the global functions with `R`.

## Main results

* `bijective_coeffToGlobalSections`: the homomorphism `R ⟶ Γ(ℙⁿ_R, 𝒪)` is bijective.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01XT
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.ProjEulerSequence DCAG.ProjectiveCohomology

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.ProjectiveSpace.Cohomology

/-! ### Rings that are free of rank one -/

/-- A homomorphism `φ : R ⟶ S` of commutative rings is bijective if `S` is isomorphic to `R` as an
`R`-module. -/
theorem bijective_of_addEquiv_smul {R : Type u} {S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (e : S ≃+ R) (he : ∀ (r : R) (x : S), e (φ r * x) = r * e x) :
    Function.Bijective φ := by
  obtain ⟨x, hex⟩ : ∃ x : S, e x = 1 := ⟨e.symm 1, e.apply_symm_apply 1⟩
  have hgen : ∀ y : S, y = φ (e y) * x := fun y ↦ e.injective (by rw [he, hex, mul_one])
  obtain ⟨u, hu⟩ : ∃ u : R, (1 : S) = φ u * x := ⟨_, hgen 1⟩
  obtain ⟨c, hc⟩ : ∃ c : R, x * x = φ c * x := ⟨_, hgen _⟩
  have heone : e 1 = u := by rw [hu, he, hex, mul_one]
  have hcomp : ∀ r : R, e (φ r) = r * u := fun r ↦ by
    have h := he r 1
    rwa [mul_one, heone] at h
  have huc : u * c = 1 := by
    have h := congrArg e (show x = φ (u * c) * x by
      rw [map_mul]
      linear_combination x * hu + φ u * hc)
    rw [he, hex, mul_one] at h
    exact h.symm
  refine ⟨fun a b hab ↦ ?_, fun s ↦ ⟨e s * c, e.injective ?_⟩⟩
  · have h : a * u = b * u := by rw [← hcomp, ← hcomp, hab]
    linear_combination c * h - (a - b) * huc
  · rw [hcomp]
    linear_combination e s * huc

/-! ### The global functions as a module -/

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The isomorphism of `H⁰(ℙⁿ_R, 𝒪(0))` with the global functions on `ℙⁿ_R`. -/
def twistCohomologyZeroIsoGlobalSections :
    twistCohomology R n 0 0 ≅
      (ModuleCat.restrictScalars.{u} (coeffScalar R n)).obj
        (ModuleCat.of Γ(AlgebraicGeometry.Proj (polyGrading R n), ⊤)
          Γ(AlgebraicGeometry.Proj (polyGrading R n), ⊤)) :=
  (ModuleCat.restrictScalars.{u} (coeffScalar R n)).mapIso
    ((DCAG.Cohomology.sectionsFunctor (AlgebraicGeometry.Proj (polyGrading R n))
        ⊤).rightDerivedZeroIsoSelf.app _ ≪≫
      (DCAG.Cohomology.sectionsFunctor (AlgebraicGeometry.Proj (polyGrading R n)) ⊤).mapIso
        (twistingSheafZeroIsoUnit (polyGrading R n)))

/-- The isomorphism `H⁰(ℙⁿ_R, 𝒪(0)) ≅ R`. -/
def twistCohomologyZeroIsoCoeff : twistCohomology R n 0 0 ≅ ModuleCat.of R R :=
  twistCohomologyIsoHomogeneous R n 0 le_rfl ≪≫
    LinearEquiv.toModuleIso
      ((LinearEquiv.ofEq _ _ (by
          rw [show ((0 : ℤ)).toNat = 0 from rfl, MvPolynomial.homogeneousSubmodule_zero,
            Submodule.one_eq_range])).trans
        (LinearEquiv.ofInjective (Algebra.linearMap R (MvPolynomial (Fin (n + 1)) R))
          (fun _ _ hxy ↦ MvPolynomial.C_injective _ _ hxy)).symm)

/-- The global functions on `ℙⁿ_R` are isomorphic to `R` as an `R`-module. -/
def globalSectionsLinearEquivCoeff :
    (ModuleCat.restrictScalars.{u} (coeffScalar R n)).obj
        (ModuleCat.of Γ(AlgebraicGeometry.Proj (polyGrading R n), ⊤)
          Γ(AlgebraicGeometry.Proj (polyGrading R n), ⊤)) ≃ₗ[R] R :=
  ((twistCohomologyZeroIsoGlobalSections R n).symm ≪≫
    twistCohomologyZeroIsoCoeff R n).toLinearEquiv

/-! ### The ring of global functions -/

/-- The homomorphism from `R` to the global functions on `ℙⁿ_R` is bijective. -/
theorem bijective_coeffToGlobalSections :
    Function.Bijective (coeffToGlobalSections R n) :=
  bijective_of_addEquiv_smul (coeffToGlobalSections R n)
    (globalSectionsLinearEquivCoeff R n).toAddEquiv
    fun r x ↦ (globalSectionsLinearEquivCoeff R n).map_smul r x

end DCAG.ProjectiveSpace.Cohomology
