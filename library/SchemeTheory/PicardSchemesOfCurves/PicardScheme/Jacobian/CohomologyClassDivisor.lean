/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/CohomologyClassDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.PicardScheme.Jacobian.CohomologyClassTwist
public import Preliminaries.CommutativeAlgebra.LinearAlgebra.BasisSumExtend
public import Preliminaries.CommutativeAlgebra.MvPolynomial.HypersurfaceDimension
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.DepthBound
public import Preliminaries.CommutativeAlgebra.SymmetricAlgebra.FinitePresentation
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedRegularModule
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictColimits
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedLocalization
public import Preliminaries.MoreOnAlgebra.ExtendMap
public import Preliminaries.Topology.Dimension.CodimensionOpen
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.Cokernel
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.GradedSplitting
public import SchemeTheory.AlgebraicCurves.GenusCurve.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ClosedSubschemeDimension
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.CartierDivisor
public import SchemeTheory.CohomologyOfSchemes.GlobalSectionScalar
public import SchemeTheory.CohomologyOfSchemes.HypersurfaceCohomology
public import SchemeTheory.CohomologyOfSchemes.StalkFormalFunctionsComparison
public import SchemeTheory.ConstructionsOfSchemes.Constructions.SymmetricAlgebraAffinePieces
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
public import SchemeTheory.ConstructionsOfSchemes.PicardScheme.Jacobian.CurveFibreDegree
public import SchemeTheory.ConstructionsOfSchemes.ProjModelStructureMap.ComparisonNatural
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.FreePresentation
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceChartRatio.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceModuli.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.GradedNaturality
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Bijective
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.ProjectiveSpaceTwist
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.TrivializingAffineCover
public import SchemeTheory.Descent.EtaleLocal.Properties
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.EffectiveCartierStalk.VanishingIdealStalk
public import SchemeTheory.Divisors.InvertibleQuotient.EpiIso
public import SchemeTheory.Divisors.PullbackUnit
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.StrictTransformModule
public import SchemeTheory.Divisors.Transform.GenericPoints
public import SchemeTheory.Divisors.ZeroSchemeIntegral
public import SchemeTheory.Divisors.ZeroSchemeUnits
public import SchemeTheory.LimitsOfSchemes.GenericPoints
public import SchemeTheory.LocalCohomology.LocalCohomology.CoherentPushforwardCriterion
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.NonFlatLocusFibreDimension
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.ClosureRelativeDimension
public import SchemeTheory.MorphismsOfSchemes.SyntomicBaseChange.Basic
public import SchemeTheory.PicardSchemesOfCurves.Curves.PrescribedLowCohomologyFieldExtension
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Representable
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.FibreRank
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.FieldTranslates
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.HilbertChart
public import SchemeTheory.PropertiesOfSchemes.EnriquesSeveriZariski.Multiplication
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.GlobalSections
public import SchemeTheory.RelativeCycles.SmoothSupportSpecialization
public import SchemeTheory.Schemes.IdealSheafComapPullback
public import SchemeTheory.Varieties.ClosedPointFinrank
public import SchemeTheory.Varieties.ClosurePointDimension
public import SchemeTheory.Varieties.Morphisms.Fibres.BertiniFamilyDivisors
public import SchemeTheory.Varieties.NumericalIntersections.AsymptoticRiemannRoch
public import SchemeTheory.Varieties.NumericalIntersections.FiniteDominant
public import SchemeTheory.Varieties.Smooth.RegularStalk
public import SchemeTheory.Varieties.SmoothOverField.DenseSeparableClosedPoints
import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicard.NormalizedFamilies
import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.CurveBridges
import SchemeTheory.Varieties.TwoAffineCech.CurveCover

/-!
# A class with invertible direct image is the class of a unique divisor

Let $X$ be a smooth proper geometrically irreducible curve of genus $g$ over a field $k$, let $T$ be
a scheme over $k$ and $\pi : X_T \to T$ the base change. Let $c$ be a Picard class of $X_T$ whose
direct image is an invertible module $\mathcal{N}$ in degree zero. The twist $\mathcal{L}$ of $c$ by
$-[\mathcal{N}]$ satisfies $\pi_*\mathcal{L} \cong \mathcal{O}_T$, and by cohomology and base change
the section that corresponds to $1$ is nonzero on every fibre. Its zero scheme is a relative
effective divisor of degree $g$, and it is the only one whose class differs from $c$ by a class of
the base.

## Main results

* `DCAG.RigidifiedPicard.exists_hilbertFamily_abelClass_eq`: existence of the divisor.
* `DCAG.RigidifiedPicard.eq_of_abelClass_eq`: uniqueness.

## References

* [Stacks Project, Tag 0B9X](https://stacks.math.columbia.edu/tag/0B9X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic DCAG.PicardCurve

universe u


namespace DCAG.RigidifiedPicard

/-- If the direct image of a class $c$ under a proper flat morphism $\pi : Y \to T$ is invertible in
degree zero, then a twist $\mathcal{L}$ of $c$ by a class of $T$ has a section that is nonzero on
every fibre, and $h^1(\mathcal{L}_t) = 0$ and $h^0(\mathcal{L}_t) = 1$ for all points $t$. -/
private theorem exists_section_ne_zero {Y T : Scheme.{u}} (π : Y ⟶ T) [Flat π] [IsProper π]
    (c : DCAG.Picard.ofScheme Y) (hc : HasDerivedPushforwardRank π (rep c) 0 1) :
    ∃ (n : DCAG.Picard.ofScheme T) (s : Γ(rep (c + DCAG.Picard.schemePullbackClass π n), ⊤)),
      ∀ t : T, pullbackGlobalSections (π.fiberι t) _ s ≠ 0 ∧
        classFibreRank π (c + DCAG.Picard.schemePullbackClass π n) t 1 = 0 ∧
        classFibreRank π (c + DCAG.Picard.schemePullbackClass π n) t 0 = 1 := by
  obtain ⟨n, ⟨e⟩⟩ := exists_iso_unit_pushforward_picardRepresentative π c hc
  have hL := (DCAG.Picard.picardRepresentative Y.toRingedSpace
    (c + DCAG.Picard.schemePullbackClass π n)).property
  have hvan (t : T) := (exists_isAffineOpen_schemePullbackClass_eq_zero n t).imp fun V hV ↦
    And.intro hV.1 (And.intro hV.2.1 (subsingleton_rightDerived_pullback_ι π c hc n hV.1 hV.2.2))
  refine ⟨n, Scheme.Modules.Hom.app e.hom ⊤ (1 : Γ(T, ⊤)), fun t ↦
    ⟨pullbackGlobalSections_fiberι_ne_zero_of_iso π _ hL e hvan t, ?_⟩⟩
  obtain ⟨h1, h0⟩ := cohomologyOverField_fiber_of_iso π _ hL e hvan t
  have := h1 1 one_pos
  have h : Module.finrank (T.residueField t) (cohomologyOverField (T.residueField t)
      (π.fiberToSpecResidueField t) ((Scheme.Modules.pullback (π.fiberι t)).obj
        (rep (c + DCAG.Picard.schemePullbackClass π n))) 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  exact ⟨h, h0⟩

/-- A class with invertible direct image in degree zero has the fibre ranks $h^1 = 0$ and
$h^0 = 1$. -/
theorem classFibreRank_of_hasInvertibleDirectImage {X S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] [IsProper f] (T : Over S) (c : DCAG.Picard.ofScheme (bc f T))
    (hc : HasInvertibleDirectImage f T c) (t : T.left) :
    classFibreRank (bcProj f T) c t 1 = 0 ∧ classFibreRank (bcProj f T) c t 0 = 1 := by
  obtain ⟨n, s, hs⟩ := exists_section_ne_zero (bcProj f T) c hc
  have h := (hs t).2
  rwa [classFibreRank_add_schemePullbackClass, classFibreRank_add_schemePullbackClass] at h

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyIrreducible f]

/-- Let $X$ be a smooth proper geometrically irreducible curve of genus $g$ over a field $k$, let
$T$ be a scheme over $k$, and let $c$ be a Picard class of $X_T$ whose direct image is an invertible
module placed in degree zero. Then there is a relative effective divisor $D$ of degree $g$ on $X_T$
with $[\mathcal{O}(D)] = c + \pi^*n$ for a class $n$ of $T$. This is the existence part of the claim
in the proof of [Stacks, Tag 0B9X]. -/
theorem exists_hilbertFamily_abelClass_eq (T : Over (Spec (.of k)))
    (c : DCAG.Picard.ofScheme (bc f T)) (hc : HasInvertibleDirectImage f T c) :
    ∃ (Z : DCAG.Hilbert.HilbertFamily (Over.mk f) T (genus f)) (n : DCAG.Picard.ofScheme T.left),
      abelClass f Z = c + DCAG.Picard.schemePullbackClass (bcProj f T) n := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := isCurve_of_smoothOfRelativeDimension_one f
  obtain ⟨n, s, hs⟩ := exists_section_ne_zero (bcProj f T) c hc
  obtain ⟨Z, hZ⟩ := exists_hilbertFamily_picardClass_eq_of_section f T (rep _)
    (DCAG.Picard.picardRepresentative _ _).property s (fun t ↦ (hs t).1) (fun t ↦ (hs t).2.1)
    fun t ↦ (hs t).2.2
  exact ⟨Z, n, hZ.trans (DCAG.Picard.classOf_picardRepresentative _ _)⟩

/-- Let $D$ and $D'$ be relative effective divisors of degree $g$ on $X_T$. If the direct image of
$\mathcal{O}(D)$ is an invertible module placed in degree zero and
$[\mathcal{O}(D')] - [\mathcal{O}(D)]$ is a class of $T$, then $D = D'$. This is the uniqueness part
of the claim in the proof of [Stacks, Tag 0B9X]. -/
theorem eq_of_abelClass_eq (T : Over (Spec (.of k)))
    (Z Z' : DCAG.Hilbert.HilbertFamily (Over.mk f) T (genus f))
    (hZ : HasInvertibleDirectImage f T (abelClass f Z))
    (hZZ' : ∃ n : DCAG.Picard.ofScheme T.left,
      abelClass f Z' = abelClass f Z + DCAG.Picard.schemePullbackClass (bcProj f T) n) :
    Z = Z' := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := isCurve_of_smoothOfRelativeDimension_one f
  obtain ⟨n, hn⟩ := hZZ'
  have hrank (t : T.left) (i : ℕ) : Module.finrank (T.left.residueField t)
      (DCAG.FibreCohomology.fibreCohomology (bcProj f T) (DCAG.Divisors.divisorSheaf Z.ideal) t i) =
        classFibreRank (bcProj f T) (abelClass f Z) t i :=
    (classFibreRank_picardClass (bcProj f T) _ _ t i).symm
  have h (t : T.left) := classFibreRank_of_hasInvertibleDirectImage f T _ hZ t
  exact eq_of_picardClass_eq_add f T.hom Z Z' n hn (fun t ↦ (hrank t 1).trans (h t).1)
    fun t ↦ (hrank t 0).trans (h t).2

end DCAG.RigidifiedPicard

end
