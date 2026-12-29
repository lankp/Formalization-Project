/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ProjectivePushforwardTruncation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.OnSpaceMonoidal
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.ResolutionOfSurfaces.Blowup.ProjectiveSpaceEmbedding
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.StructureSheafCoherent
public import Preliminaries.CohomologyOfSheaves.ProjectiveCohomology.CechVanishing
public import SchemeTheory.CohomologyOfSchemes.CoherentSerreVanishing
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceOfModule
public import Preliminaries.CommutativeAlgebra.SymmetricPower.Presentation
public import SchemeTheory.ConstructionsOfSchemes.Limits.ProjGradedSurjection01N0
public import SchemeTheory.ConstructionsOfSchemes.ProjQuotientChartIdeal.Basic
public import SchemeTheory.Divisors.ProjSaturation.IdealOfClosedSubscheme
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Assembly
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistSectionRing
public import SchemeTheory.PropertiesOfSchemes.ProjPolyChart.Cover
public import SchemeTheory.CohomologyOfSchemes.ChartSectionsComparison
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyMonomial
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import SchemeTheory.CohomologyOfSchemes.ProjSaturation.Basic
public import SchemeTheory.DeRhamCohomology.ProjEulerSequence.StructureMorphism
public import Preliminaries.CommutativeAlgebra.SymmetricPower.FreePresentation
public import Preliminaries.DerivedCategories.RightDerivedDelta
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers
public import Mathlib.Algebra.Module.GradedModule
public import Preliminaries.CommutativeAlgebra.DirectSum.RangeGrading
public import Mathlib.Algebra.DirectSum.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TwistSectionRing
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjSheafFunctoriality.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistTheta.DegreeSection
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import SchemeTheory.ConstructionsOfSchemes.TwistMultTransport.Structural
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.Functoriality
public import SchemeTheory.ConstructionsOfSchemes.ProjSheafFunctoriality.Tensor
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.GlobalSections
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.ModelComparison
public import Mathlib.Algebra.DirectSum.Ring
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.TwistTrivialization
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOpen
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjShiftedSectionModule
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenCover
public import SchemeTheory.ConstructionsOfSchemes.ModuleTwistIso.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjNoetherian.Basic
public import SchemeTheory.Divisors.ProjIdealSheaf.Basic
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import SchemeTheory.CohomologyOfSchemes.GlobalFunctions
public import SchemeTheory.ConstructionsOfSchemes.ProjTrivialization.Basic
public import SchemeTheory.CohomologyOfSchemes.ChartSectionsLinear
public import SchemeTheory.CohomologyOfSchemes.SerreComputation
public import SchemeTheory.DeRhamCohomology.RegularSequence.ExtVanishing
public import SchemeTheory.ConstructionsOfSchemes.TwistDataConstruction.Absolute
public import SchemeTheory.CohomologyOfSchemes.AffineBase
public import SchemeTheory.ConstructionsOfSchemes.ProjMapTwistDegreeSection.Basic
public import SchemeTheory.ConstructionsOfSchemes.ThetaMultiplicative.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Pointwise

/-!
# The twisted global sections of the blowup are a finite module over the Rees algebra

Let `A` be a Noetherian ring, `I ⊆ A` an ideal with a chosen finite generating family
`x₀, …, x_m`, and `X = Proj(⨁ₙ Iⁿ)` the blowup of `Spec A` in `I`. This file proves
[Stacks, Tag 01YS] clause (5) for the Rees grading: for every `k ∈ ℤ` the graded `⨁ₙ Iⁿ`-module
`⨁_{d ≥ k} Γ(X, 𝒪_X(d))` is a finite `⨁ₙ Iⁿ`-module.

Both hypotheses of
`DCAG.AlgebraicGeometry.ProjTwistedSections.moduleFinite_twistedGlobalSectionsTruncation` are
now available for `𝒮 = DCAG.Blowup.reesGrading I`. The second, `hstep`, is
`DCAG.Blowup.exists_forall_mem_degreeOneSections_reesGrading`, transported from projective
space in `StacksFrontier/AlgebraicGeometry/Blowup/ProjectivePushforwardStep.lean`. The first,
`hfg` — that each homogeneous piece spans a finitely generated submodule — is what this file
supplies, and it has two halves.

## The coefficients as global functions on the blowup

The structure morphism `DCAG.Blowup.toSpec` of the blowup is, by construction,
`AlgebraicGeometry.Proj.toSpecZero` followed by `Spec` of
`DCAG.Blowup.reesGradingZeroEquiv`, the identification of `A` with the degree-zero part of the
Rees algebra. So `DCAG.AlgebraicGeometry.ProjEulerSequence.toSpecZero_appTop_val`, which
describes the global sections of `Proj 𝒜 ⟶ Spec 𝒜₀` for an arbitrary graded ring, computes the
pullback of a coefficient `a : A` along it: `DCAG.Blowup.blowUpCoeffScalar_val` says the value
of that global function at every point of `X` is the fraction `a / 1`.

That is exactly the hypothesis of
`DCAG.AlgebraicGeometry.ProjTwistedSections.cast_homogeneousScalarTwistedSections_zero`, so
`DCAG.Blowup.reesGradingZeroEquiv_smul_of` identifies the degree-zero graded action of
`reesGrading I 0` on the summand `Γ(X, 𝒪_X(d))` with the action of `A` through
`DCAG.Blowup.blowUpCoeffScalar`. This is the `hι` of
`DCAG.AlgebraicGeometry.ProjTwistedSections.fg_span_twistedGlobalSectionsGrading_of_span_eq_top`.

## Finiteness of one section group over the coefficients

`DCAG.Blowup.twistedSectionsUnitMap` is a bijection `Γ(𝐏, (i_*𝒪_X)(d)) → Γ(X, 𝒪_X(d))` and is
`Γ(𝐏, 𝒪_𝐏)`-linear, being the global sections of a morphism of `𝒪_𝐏`-modules; the sections of a
direct image over the whole target carry the scalars of the target restricted along `i^\#`
(`DCAG.Cohomology.AffineBase.pushforwardSectionsIso`, the identity). That reading of the
linearity is `DCAG.Blowup.twistedSectionsUnitMap_smul`, and
`DCAG.Blowup.moduleFinite_unitSections_of_pushforward` turns it into a transport of finiteness
over any coefficient ring acting through global functions on both sides compatibly with `i^\#`.
The finiteness of the source is
`DCAG.ProjectiveSpace.Cohomology.moduleFinite_twistedSectionsComponent`, with `A` acting
through `DCAG.ProjectiveSpace.Cohomology.coeffScalar`.

The compatibility itself is
`DCAG.Blowup.blowUpSpecToProjSpace_comp_projSpaceToSpec` read on
`AlgebraicGeometry.Scheme.Hom.appTop`: `DCAG.Blowup.projMapGlobalFunctions_coeffScalar`. The two
structure morphisms of projective space in play, `DCAG.Blowup.projSpaceToSpec` and
`DCAG.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff`, identify `A` with the degree-zero part
of the total-degree grading by two different ring homomorphisms, both sending `a` to the constant
`C a`; `DCAG.Blowup.projSpaceToSpec_eq_projToSpecCoeff` reconciles them.

## Where `hfg` is, and why it is not a statement

`hfg` is not stated for the blowup. Writing `Submodule.span (reesAlgebra I) …` into a statement
sends `isDefEq` through the module paths of the `Subalgebra` carrier and exhausts the kernel's
deterministic reduction budget; the span forms are therefore kept as lemmas over an arbitrary
graded ring and instantiated inside the proof of
`DCAG.Blowup.moduleFinite_truncation_reesGrading`. The extraction of a finite generating family
from `Module.Finite`, which is all that stands between
`DCAG.AlgebraicGeometry.ProjTwistedSections.fg_span_twistedGlobalSectionsGrading_of_span_eq_top`
and `hfg`, is done over an arbitrary graded ring for the same reason:
`DCAG.Blowup.fg_span_twistedGlobalSectionsGrading_of_moduleFinite`.

## Main results

The elided prefix is `DCAG.Blowup`.

* `projSpaceToSpec_eq_projToSpecCoeff` and `projMapGlobalFunctions_coeffScalar`: the closed
  immersion carries the coefficients of `𝐏` to the coefficients of `X`.

## References

* [Stacks Project, Tag 01YS](https://stacks.math.columbia.edu/tag/01YS)
* [Stacks Project, Tag 03GK](https://stacks.math.columbia.edu/tag/03GK)
* [Stacks Project, Tag 0AG7](https://stacks.math.columbia.edu/tag/0AG7)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace DirectSum
open AlgebraicGeometry

open DCAG.ProjectiveCohomology (polyGrading)
open DCAG.AlgebraicGeometry.ProjTwistFunctor (projRingSheaf)
open DCAG.Cohomology.CechSheaf (SectionRing)

universe u w

namespace DCAG.Blowup

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

section Blowup

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **The two identifications of the coefficients with the degree-zero forms agree.**
`DCAG.Blowup.projSpaceToSpec` uses `AlgebraicGeometry.ProjectiveSpace.gradeZeroEquiv` and
`DCAG.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff` uses `GradedRing.projZeroRingHom'` after
`algebraMap`; both send `r` to the constant polynomial `C r`, and a degree-zero form is determined
by the polynomial underlying it. -/
theorem gradeZeroEquiv_toRingHom_eq (R : Type u) [CommRing R] (n : ℕ) :
    (AlgebraicGeometry.ProjectiveSpace.gradeZeroEquiv (Fin (n + 1)) R).toRingHom =
      (GradedRing.projZeroRingHom' (polyGrading R n)).comp
        (algebraMap R (MvPolynomial (Fin (n + 1)) R)) := by
  refine RingHom.ext fun r => Subtype.ext ?_
  rw [DCAG.AlgebraicGeometry.ProjEulerSequence.coe_projZeroRingHom'_algebraMap R n r,
    show ((AlgebraicGeometry.ProjectiveSpace.gradeZeroEquiv (Fin (n + 1)) R).toRingHom r :
        polyGrading R n 0) =
      algebraMap R (polyGrading R n 0) r from rfl,
    SetLike.GradeZero.coe_algebraMap]
  simp [MvPolynomial.algebraMap_eq]

/-- **The two structure morphisms of projective space over the coefficients are the same
morphism.** -/
theorem projSpaceToSpec_eq_projToSpecCoeff (R : Type u) [CommRing R] (n : ℕ) :
    projSpaceToSpec R (n + 1) =
      DCAG.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff R n := by
  rw [projSpaceToSpec, DCAG.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff,
    gradeZeroEquiv_toRingHom_eq R n]

end Blowup

end DCAG.Blowup

end
