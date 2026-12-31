/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TwistedInverseImageProjToSpec.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DerivedQCoh.AffineOpensChaoticQuasicoherentEquality
public import SchemeTheory.CohomologyOfSchemes.CanonicalTwistDerived
public import SchemeTheory.CohomologyOfSchemes.ProjCoherentCohomologyFinite.ProjToSpec
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.Locality
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.Varieties.FreeStalkBasis.BiprodPowStalk

/-!
# The twisted inverse image of `ℙⁿ_R ⟶ Spec R`

Let `R` be a commutative ring and `f : ℙⁿ_R ⟶ Spec R` the structure morphism. As `f` is
quasi-compact and quasi-separated, the functor `Rf_* : D_QCoh(𝒪_{ℙⁿ_R}) ⥤ D_QCoh(𝒪_{Spec R})` has a
right adjoint `a = f^×` ([Stacks, Tag 0A9E]).

## Main definitions

* `DCAG.ProjectiveSpace.Cohomology.twistedInverseImageProjToSpec`: `a = f^×`, the right adjoint of
  `Rf_*` on `D_QCoh` for the structure morphism of `ℙⁿ_R`.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.quasiCompact_projToSpecCoeff`,
  `DCAG.ProjectiveSpace.Cohomology.quasiSeparated_projToSpecCoeff`: the structure morphism of
  `ℙⁿ_R` is quasi-compact and quasi-separated, over any commutative ring.
* `DCAG.ProjectiveSpace.Cohomology.isLeftAdjoint_quasiCoherentDerivedPushforward_projToSpecCoeff`:
  [Stacks, Tag 0A9E] for `ℙⁿ_R ⟶ Spec R`: `Rf_*` on `D_QCoh` has a right adjoint.
* `DCAG.ProjectiveSpace.Cohomology.quasiCoherentDerivedPushforwardProjToSpecCoeffAdjunction`: the
  adjunction `Rf_* ⊣ a`.

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0A9W](https://stacks.math.columbia.edu/tag/0A9W)
-/

@[expose] public noncomputable section

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory
open DCAG.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open DCAG.ProjectiveCohomology (polyGrading)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.ProjectiveSpace.Cohomology

variable (R : Type u) [CommRing R] (n : ℕ)

/-! ### The structure morphism is quasi-compact and quasi-separated -/

/-- The structure morphism `ℙⁿ_R ⟶ Spec R` is quasi-compact, over any commutative ring: it is
proper. -/
theorem quasiCompact_projToSpecCoeff : QuasiCompact (projToSpecCoeff R n) :=
  have := DCAG.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff R n
  inferInstance

/-- The structure morphism `ℙⁿ_R ⟶ Spec R` is quasi-separated, over any commutative ring: it is
proper, hence separated. -/
theorem quasiSeparated_projToSpecCoeff : QuasiSeparated (projToSpecCoeff R n) :=
  have := DCAG.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff R n
  inferInstance

/-! ### `Rf_*` on `D_QCoh`, and its right adjoint -/

/-- The functor `Rf_* : D_QCoh(𝒪_{ℙⁿ_R}) ⥤ D_QCoh(𝒪_{Spec R})` for the structure morphism `f`
([Stacks, Tag 08D5] (1)). -/
def quasiCoherentDerivedPushforwardProjToSpec :
    DCAG.Duality.quasiCoherentDerivedCategory (AlgebraicGeometry.Proj (polyGrading R n)) ⥤
      DCAG.Duality.quasiCoherentDerivedCategory (Spec (CommRingCat.of R)) :=
  haveI := quasiCompact_projToSpecCoeff R n
  haveI := quasiSeparated_projToSpecCoeff R n
  DCAG.Duality.quasiCoherentDerivedPushforward (projToSpecCoeff R n)
    (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs (projToSpecCoeff R n))

/-- [Stacks, Tag 0A9E] for the structure morphism of `ℙⁿ_R`. Derived direct image
`Rf_* : D_QCoh(𝒪_{ℙⁿ_R}) ⥤ D_QCoh(𝒪_{Spec R})` has a right adjoint, over any commutative ring:
`Spec R` is quasi-compact and `f` is quasi-compact and quasi-separated, being proper. -/
theorem isLeftAdjoint_quasiCoherentDerivedPushforward_projToSpecCoeff :
    (quasiCoherentDerivedPushforwardProjToSpec R n).IsLeftAdjoint :=
  have := quasiCompact_projToSpecCoeff R n
  have := quasiSeparated_projToSpecCoeff R n
  isLeftAdjoint_qcqsQuasiCoherentDerivedPushforward (projToSpecCoeff R n)

/-- The twisted inverse image `a = f^×` of the structure morphism `f : ℙⁿ_R ⟶ Spec R`: the right
adjoint of `Rf_*` on the quasi-coherent derived categories. -/
def twistedInverseImageProjToSpec :
    DCAG.Duality.quasiCoherentDerivedCategory (Spec (CommRingCat.of R)) ⥤
      DCAG.Duality.quasiCoherentDerivedCategory (AlgebraicGeometry.Proj (polyGrading R n)) :=
  haveI := isLeftAdjoint_quasiCoherentDerivedPushforward_projToSpecCoeff R n
  (quasiCoherentDerivedPushforwardProjToSpec R n).rightAdjoint

/-- The adjunction `Rf_* ⊣ a` for the structure morphism of `ℙⁿ_R`. A map
`𝒪_X(-n-1)[n] ⟶ a(𝒪_{Spec R})` — the comparison map `c` of [Stacks, Tag 0A9W] — is by this
adjunction the same thing as a map `Rf_*(𝒪_X(-n-1)[n]) ⟶ 𝒪_{Spec R}`. -/
def quasiCoherentDerivedPushforwardProjToSpecCoeffAdjunction :
    quasiCoherentDerivedPushforwardProjToSpec R n ⊣ twistedInverseImageProjToSpec R n :=
  haveI := isLeftAdjoint_quasiCoherentDerivedPushforward_projToSpecCoeff R n
  Adjunction.ofIsLeftAdjoint (quasiCoherentDerivedPushforwardProjToSpec R n)

end DCAG.ProjectiveSpace.Cohomology
