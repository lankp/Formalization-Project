/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Varieties.FreeStalkBasis.BiprodPowStalk
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjCoherentCohomologyFinite.Basic
public import Preliminaries.SheavesOfModules.SectionOfTop
public import Preliminaries.Tags.Attribute
public import SchemeTheory.AlgebraicCurves.Models.SplitConic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.HypersurfaceStructureSheaf
public import SchemeTheory.Divisors.ProjectiveSpace.IdealSheafOfHypersurface

/-!
# The cohomology of the structure sheaf of the conic `T₁T₂ = aT₀²`

Let `Y` be the conic `T₁T₂ = aT₀²` over a Noetherian domain `R`.  The sequence
`0 ⟶ 𝒪(-2) ⟶ 𝒪 ⟶ 𝒪_Y ⟶ 0` on `ℙ²_R` gives `Γ(Y, 𝒪_Y) = R` and `H^q(Y, 𝒪_Y) = 0` for `q > 0`.

## Main results

* `DCAG.Models.GenusZero.exists_shortExact_conic`: the sequence above is exact.
* `DCAG.Models.GenusZero.isZero_rightDerived_sections_conicScheme`: the higher cohomology of
  `𝒪_Y` vanishes.
* `DCAG.Models.GenusZero.isIso_constants_conicToSpec`: `R ⟶ Γ(Y, 𝒪_Y)` is an isomorphism.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Example 8.5.
* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory MvPolynomial Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] DCAG.ProjectiveSpace.Cohomology.hypersurfaceModulesMonoidal

namespace DCAG.Models.GenusZero

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] (a : R)

omit [IsNoetherianRing R] in
/-- The equation of the conic is not zero. -/
theorem conicEquation_ne_zero : conicEquation a ≠ 0 := fun h ↦ by
  simpa [conicEquation] using congrArg (MvPolynomial.eval ![0, 1, 1]) h

omit [IsDomain R] in
/-- The conic is the zero scheme of its equation, as a section of `𝒪(2)` on `ℙ²_R`. -/
theorem ker_embedding_conic_eq_zeroScheme :
    (PlaneCurveModel.embedding (conicEquation a) (isHomogeneous_conicEquation a)).ker =
      zeroScheme (Proj (polyGrading R 2)) (twistingSheafModule (polyGrading R 2) (2 : ℕ))
        (degreeSection (polyGrading R 2) 2
          ⟨conicEquation a, isHomogeneous_conicEquation a⟩) :=
  projectiveSpace_ker_eq_zeroScheme_of_idealOfClosedSubscheme_eq_span R 3
    (PlaneCurveModel.embedding (conicEquation a) (isHomogeneous_conicEquation a)) _
    (PlaneCurveModel.idealOfClosedSubscheme_embedding_of_dvd _ _ 0
      (conicEquation_dvd_of_dvd_X_zero_mul a))

/-- The conic is the zero scheme of a nonzero section of `𝒪(2)` on `ℙ²_R`. -/
theorem exists_section_ker_embedding_eq :
    ∃ s : (twistingSheafModule (polyGrading R 2) 2).sections, s.eval (op ⊤) ≠ 0 ∧
      (PlaneCurveModel.embedding (conicEquation a) (isHomogeneous_conicEquation a)).ker =
        zeroScheme (Proj (polyGrading R 2)) (twistingSheafModule (polyGrading R 2) 2)
          (s.eval (op ⊤)) := by
  have ht := DCAG.PresheafOfModules.sectionOfTop_val_top
    (twistingSheafModule (polyGrading R 2) ((2 : ℕ) : ℤ)).val
    (degreeSection (polyGrading R 2) 2
          ⟨conicEquation a, isHomogeneous_conicEquation a⟩)
  exact ⟨_, ht ▸ DCAG.ProjectiveSpace.Cohomology.degreeSection_ne_zero R 2 2 _
    (conicEquation_ne_zero a), (ker_embedding_conic_eq_zeroScheme a).trans (congrArg _ ht).symm⟩

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the exact sequence of the conic.  On
`ℙ²_R` there is an exact sequence `0 ⟶ 𝒪(-2) ⟶ 𝒪 ⟶ 𝒪_Y ⟶ 0`, where the first morphism is
multiplication by the section `T₁T₂ - aT₀²` of `𝒪(2)` and the second is restriction of functions to
the conic `Y`.

Source statement: "There exists a short exact sequence \begin{displaymath}
0\to\mathcal{O}_{\mathbf{P}^2_S}(-2)\xrightarrow{xy-25z^2}\mathcal{O}_{\mathbf{P}^2_S}\to
\mathcal{O}_Y\to 0. \end{displaymath}"  This is the case `a = 25` over `R = ℤ[√-3]`. -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(exact sequence)"]
theorem exists_shortExact_conic :
    ∃ (s : (twistingSheafModule (polyGrading R 2) (2 : ℕ)).sections)
      (f : twistingSheafModule (polyGrading R 2) (-(2 : ℕ)) ⟶
        SheafOfModules.unit (AlgebraicGeometry.Proj (polyGrading R 2)).ringCatSheaf)
      (g : SheafOfModules.unit (AlgebraicGeometry.Proj (polyGrading R 2)).ringCatSheaf ⟶
        (Scheme.Modules.pushforward
          (PlaneCurveModel.embedding (conicEquation a) (isHomogeneous_conicEquation a))).obj
          (SheafOfModules.unit (conicScheme a).ringCatSheaf))
      (w : f ≫ g = 0),
      s.eval (op ⊤) = degreeSection (polyGrading R 2) 2
          ⟨conicEquation a, isHomogeneous_conicEquation a⟩ ∧
      f = ((ρ_ (twistingSheafModule (polyGrading R 2) (-(2 : ℕ)))).inv ≫
          twistingSheafModule (polyGrading R 2) (-(2 : ℕ)) ◁
            (twistingSheafModule (polyGrading R 2) (2 : ℕ)).unitHomEquiv.symm s) ≫
        (twistNegTensorIsoUnit (polyGrading R 2)
          (adjoin_homogeneousSubmodule_one_eq_top (Fin 3) R) (2 : ℕ)).hom ∧
      g = SheafOfModules.unitToPushforwardObjUnit
        (PlaneCurveModel.embedding (conicEquation a)
          (isHomogeneous_conicEquation a)).toRingCatSheafHom ∧
      (ShortComplex.mk f g w).ShortExact :=
  DCAG.ProjectiveSpace.Cohomology.exists_shortExact_twistingSheaf_neg R 2 _
    (conicEquation_ne_zero a)
    (PlaneCurveModel.embedding (conicEquation a) (isHomogeneous_conicEquation a))
    (ker_embedding_conic_eq_zeroScheme a)

/-- **The higher cohomology of the structure sheaf of the conic vanishes.** -/
theorem isZero_rightDerived_sections_conicScheme {q : ℕ} (hq : 0 < q) :
    IsZero (((DCAG.Cohomology.sectionsFunctor (conicScheme a) ⊤).rightDerived q).obj
      (SheafOfModules.unit (conicScheme a).ringCatSheaf)) := by
  obtain ⟨s, hs, hker⟩ := exists_section_ker_embedding_eq a
  exact DCAG.ProjectiveSpace.Cohomology.isZero_rightDerived_sections_of_ker_eq_zeroScheme R 2
    two_pos le_rfl s hs _ hker hq

/-- **The functions on the conic are the elements of the base ring**: `R ⟶ Γ(Y, 𝒪_Y)` is an
isomorphism. -/
theorem isIso_constants_conicToSpec :
    IsIso ((Scheme.ΓSpecIso (.of R)).inv ≫ (conicToSpec a).appTop) := by
  obtain ⟨s, hs, hker⟩ := exists_section_ker_embedding_eq a
  have h := DCAG.ProjectiveSpace.Cohomology.bijective_appTop_of_ker_eq_zeroScheme R 2
    two_pos le_rfl s hs _ hker
  have hc : (Scheme.ΓSpecIso (.of R)).inv ≫ (conicToSpec a).appTop =
      CommRingCat.ofHom (DCAG.ProjectiveSpace.Cohomology.coeffToGlobalSections R 2) ≫
        (PlaneCurveModel.embedding (conicEquation a) (isHomogeneous_conicEquation a)).appTop := by
    rw [conicToSpec, PlaneCurveModel.toSpec, Scheme.Hom.comp_appTop, ← Category.assoc]
    exact congrArg (· ≫ _) (CommRingCat.ofHom_hom _).symm
  rw [hc, ConcreteCategory.isIso_iff_bijective]
  exact h.comp (DCAG.ProjectiveSpace.Cohomology.bijective_coeffToGlobalSections R 2)

end DCAG.Models.GenusZero
