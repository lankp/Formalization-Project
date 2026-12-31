/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjIdealSheaf/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistSectionRing
public import SchemeTheory.Divisors.ProjTwistCommonMultiple.Basic
public import SchemeTheory.Divisors.TwistDegreeOne
public import SchemeTheory.Divisors.ZeroSchemeFactorization
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Twisting sheaves and closed subschemes of `Proj`

## Main results

* `MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top`: the linear forms generate a polynomial
  ring over its part of degree zero.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.isInvertible_twistingSheaf`: the
  twisting sheaves of a ring generated in degree one are invertible.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.isInvertible_twistingSheaf_of_cover`:
  `𝒪(n D)` is invertible if the standard opens of elements of degree `D` cover `Proj 𝒮`.
* `pullbackGlobalSections_degreeSection_eq_zero_iff_zeroScheme_le_ker`:
  the section of a homogeneous element vanishes on a closed subscheme if and only if its zero
  scheme contains the subscheme.

## References

* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
* [Stacks Project, Tag 02OR](https://stacks.math.columbia.edu/tag/02OR)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A polynomial ring is generated in degree one over its degree-zero part. -/
theorem adjoin_homogeneousSubmodule_one_eq_top (ι R : Type*) [CommRing R] :
    Algebra.adjoin (homogeneousSubmodule ι R 0)
      ((homogeneousSubmodule ι R 1 : Submodule R (MvPolynomial ι R)) :
        Set (MvPolynomial ι R)) = ⊤ := by
  refine DCAG.Algebra.adjoin_eq_top_of_isScalarTower (R := R) _ (top_unique ?_)
  rw [← adjoin_range_X (R := R) (σ := ι)]
  exact Algebra.adjoin_mono (by rintro _ ⟨i, rfl⟩; exact isHomogeneous_X R i)

end MvPolynomial

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

open AlgebraicGeometry

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- The twisting sheaves of a graded ring generated in degree one are invertible. -/
@[ega "II 8.6.4" "partial"]
theorem isInvertible_twistingSheaf
    (hgen : Algebra.adjoin (𝒮 0) ((𝒮 1 : Set S)) = ⊤) (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible (Proj 𝒮).sheaf.obj
      (Proj 𝒮).ringCatSheaf.property (twistingSheaf 𝒮 n) :=
  DCAG.AlgebraicGeometry.ProjDegreeOne.isInvertible_twistingSheaf 𝒮 hgen n

/-- If the standard opens of homogeneous elements of one degree `D` cover `Proj 𝒮`, then `𝒪(n D)` is
invertible. -/
theorem isInvertible_twistingSheaf_of_cover {ι : Type*} (g : ι → S) (D : ℕ)
    (hg : ∀ k, g k ∈ 𝒮 D) (hcov : ⨆ k, Proj.basicOpen 𝒮 (g k) = ⊤) (n : ℕ) :
    DCAG.SheafOfModules.IsInvertible (Proj 𝒮).sheaf.obj
      (Proj 𝒮).ringCatSheaf.property (twistingSheaf 𝒮 ((n • D : ℕ) : ℤ)) :=
  DCAG.AlgebraicGeometry.ProjTwistCommonMultiple.isInvertible_twistingSheaf_of_cover
      𝒮 g (fun _ ↦ D) hg hcov (fun _ ↦ (n : ℤ)) fun _ ↦ by push_cast [smul_eq_mul]; ring

/-- The canonical twisted section of a homogeneous element pulls back to zero on `Z` exactly when
the zero scheme of that section contains `Z`. -/
theorem pullbackGlobalSections_degreeSection_eq_zero_iff_zeroScheme_le_ker
    {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮) {n : ℕ} (b : 𝒮 n)
    [DCAG.SheafOfModules.IsInvertible (Proj 𝒮).sheaf.obj
      (Proj 𝒮).ringCatSheaf.property (twistingSheaf 𝒮 (n : ℤ))] :
    pullbackGlobalSections i (twistingSheaf 𝒮 (n : ℤ)) (degreeSection 𝒮 n b) = 0 ↔
      zeroScheme (Proj 𝒮) (twistingSheaf 𝒮 (n : ℤ)) (degreeSection 𝒮 n b) ≤ i.ker :=
  (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme (Proj 𝒮)
      (twistingSheaf 𝒮 (n : ℤ)) (degreeSection 𝒮 n b) i).trans
    (factorsThrough_ideal_iff_ideal_le_ker _ i)

section ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (d : ℕ)

/-- Every twisting sheaf on projective space is invertible: a polynomial ring is generated in
degree one. -/
instance projectiveSpace_isInvertible_twistingSheaf (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible
      (Proj (MvPolynomial.homogeneousSubmodule (Fin d) R)).sheaf.obj
      (Proj (MvPolynomial.homogeneousSubmodule (Fin d) R)).ringCatSheaf.property
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin d) R) n) :=
  isInvertible_twistingSheaf _
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin d) R) n

end ProjectiveSpace

end AlgebraicGeometry.ProjectiveSpectrum.Proj

end
