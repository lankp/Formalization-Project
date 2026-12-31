/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjCoherentCohomologyFinite/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; split in two; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessCoproduct.RingBase
public import SchemeTheory.CohomologyOfSchemes.ProjTwistCoherence.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjTwistQuotient.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.RingBase
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyMonomial
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.CohomologyOfSchemes.ProjCoherentCohomologyFinite.ProjToSpec

/-!
# Cohomology of coherent modules on projective space

Let `R` be a Noetherian ring and `n = m + 1`.

## Main results

* `DCAG.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff`: the morphism `Proj R[T₀, …, Tₙ] ⟶
  Spec R` is proper.
* `DCAG.ProjCoherentCohomologyFinite.forall_moduleFinite_cohomology_projectiveSpace`: the cohomology
  of a coherent module on `ℙⁿ_R` is finite over `R`.
* `DCAG.ProjCoherentCohomologyFinite.forall_isCoherent_rightDerived_projectiveSpace`: the higher
  direct images of a coherent module along `ℙⁿ_R ⟶ Spec R` are coherent.

## References

* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
* [Stacks Project, Tag 01YS](https://stacks.math.columbia.edu/tag/01YS)
* [Stacks Project, Tag 0B5Q](https://stacks.math.columbia.edu/tag/0B5Q)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.Cohomology.AffineBase
open DCAG.AlgebraicGeometry.ProperCohomologyFinite

universe u v

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

namespace DCAG.ProjCoherentCohomologyFinite

/-! ### Projective space over a Noetherian ring -/

section ProjectiveSpace

open DCAG.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]

/-- For Noetherian `R` and `n = m + 1`, the cohomology `H^q(ℙⁿ_R, 𝒢)` of a coherent module `𝒢` is a
finite `R`-module. -/
@[ega "III 2.2.2" "clause (i), special case"]
theorem forall_moduleFinite_cohomology_projectiveSpace [IsNoetherianRing R] (m : ℕ) :
    ∀ G : (AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) R)).Modules,
      _root_.SheafOfModules.IsCoherent G → ∀ q : ℕ, Module.Finite R
        ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of R)).inv ≫
            (projToSpecCoeff R (m + 1)).appTop).hom).obj
          (((moduleGlobalSections (AlgebraicGeometry.Proj
              (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) R))).rightDerived q).obj G)) :=
  have := isProper_projToSpecCoeff R (m + 1)
  AlgebraicGeometry.forall_moduleFinite_cohomology_ringBase_of_epi_coproduct
    R (projToSpecCoeff R (m + 1))
    (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) R))
    (isCoherent_twistingSheaf_polyGrading R (m + 1))
    (DCAG.ProjectiveSpace.Cohomology.moduleFinite_twistCohomology R (m + 1)) fun G _ =>
      DCAG.AlgebraicGeometry.ProjTwistQuotient.exists_epi_coproduct_twistingSheaf_of_isCoherent _
        (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (m + 1 + 1)) R)
        (DCAG.ProjectiveSpace.isAmple_twistingSheaf_one R (m + 1)) G

/-- For Noetherian `R` and `n = m + 1`, the higher direct images of a coherent module along `ℙⁿ_R ⟶
Spec R` are coherent. -/
theorem forall_isCoherent_rightDerived_projectiveSpace [IsNoetherianRing R] (m : ℕ) :
    ∀ G : (AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) R)).Modules,
      _root_.SheafOfModules.IsCoherent G → ∀ q : ℕ,
        (((Scheme.Modules.pushforward (projToSpecCoeff R (m + 1))).rightDerived q).obj
          G).IsCoherent := by
  intro G hG q
  have : G.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent G
  exact isCoherent_rightDerived_of_moduleFinite_cohomology_ringBase
    R (projToSpecCoeff R (m + 1)) G q
    (forall_moduleFinite_cohomology_projectiveSpace R m G hG q)

end ProjectiveSpace

end DCAG.ProjCoherentCohomologyFinite

end
