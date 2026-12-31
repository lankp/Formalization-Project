/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/JacobianParametrization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Preliminaries.Categories.Abelian.DeltaFunctor.Precomp
public import Preliminaries.CohomologyOfSheaves.PicardScheme.Jacobian.RiemannRochEffective
public import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.SheavesOfModules.PicardGroup.Pullback
public import Preliminaries.SheavesOfModules.SymmetricSituation.DegreeOnePiece
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.GeneratorRatioUnit
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
public import SchemeTheory.ConstructionsOfSchemes.PicardScheme.Jacobian.PicardSpecField
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Locality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.Descent.AffineHomDescentCocycle
public import SchemeTheory.Divisors.ClosedSubschemeProjQuotient.Saturation
public import SchemeTheory.Divisors.EffectiveCartier.SumPullback
public import SchemeTheory.Divisors.InvertibleInternalHom
public import SchemeTheory.Divisors.InvertiblePullbackFlat.FiberChart
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.Divisors.RegularImmersion.FlatCartierFibre
public import SchemeTheory.Divisors.RegularImmersion.RelativeSum
public import SchemeTheory.Divisors.RelativeProjGradedIdeal.ClosedSubscheme
public import SchemeTheory.Divisors.TensorComparison
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.GroupoidSchemes.Differentials
public import SchemeTheory.GroupoidSchemes.OverField.AbelianVarietyEquivalentDefinitions
public import SchemeTheory.GroupoidSchemes.OverField.Separated
public import SchemeTheory.GroupoidSchemes.Subgroups.Separation
public import SchemeTheory.LimitsOfSchemes.CohomologyLinear
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses
public import SchemeTheory.LimitsOfSchemes.InvertibleUnconditional
public import SchemeTheory.LimitsOfSchemes.RestrictPullbackCoherence
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import SchemeTheory.MoreOnMorphisms.Morphisms.Affine.QuasiAffineQuasiFinite
public import SchemeTheory.MoreOnMorphisms.Morphisms.Projective.ProjectiveOverAmpleBase
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageValuativeDiagram
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.FibreDegreeFinrank
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankSections
public import SchemeTheory.MorphismsOfSchemes.HProjective.AmpleBase
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.FiniteOverDenseOpen
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.CanonicalSymSurjective
public import SchemeTheory.MorphismsOfSchemes.Smooth.EtaleAffineSpace
public import SchemeTheory.MorphismsOfSchemes.Unramified.Differentials
public import SchemeTheory.PicardSchemesOfCurves.Degree.Curve
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.FamilyDegree
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.ZariskiSheaf
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.FamilyOfRationalPoints
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.HilbertChart
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.DegreeOverField
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.Affine
public import SchemeTheory.PropertiesOfSchemes.LocallySplitShortExact
public import SchemeTheory.TopologiesOnSchemes.AffineRefinement
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import SchemeTheory.Varieties.ClosedCoverGlue.Basic
public import SchemeTheory.Varieties.LiftInvertible.Surjective
public import SchemeTheory.Varieties.PicardScheme.Jacobian.RepresentedPicardZero

/-!
# The Abel morphism from a power of a curve

Let $f : X \to S$ be a proper smooth relative curve with a section $\sigma$, and let $A$ be a group
scheme that represents the functor $\operatorname{Pic}^0_{X/S,\sigma}$. On $X \times_S X^n$ the
divisor $\Gamma_{\mathrm{pr}_1} + \dots + \Gamma_{\mathrm{pr}_n} - n\sigma$ has degree zero on every
fibre. Its rigidified class is an element of $\operatorname{Pic}^0_{X/S,\sigma}(X^n)$, and so it
defines the Abel morphism $X^n \to A$.

## Main definitions

* `DCAG.RigidifiedPicard.abelPowerClass`: the rigidified class of this divisor.
* `DCAG.RigidifiedPicard.abelPowerHom`: the Abel morphism $X^n \to A$.

## Main results

* `DCAG.RigidifiedPicard.schemePullbackClass_bcMap_abelPowerClass`: the class at a point
  $(x_1, \dots, x_n)$ is $[\mathcal{O}(x_1 + \dots + x_n)] - [\mathcal{O}(n\sigma)]$.
* `DCAG.RigidifiedPicard.isProper_fibrePower_hom`: the powers of a proper scheme are proper.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

universe u

namespace DCAG.RigidifiedPicard

/-- The section $\sigma$ as a morphism $T \to X$ over $S$. It is an abbreviation, so that the
results on `Over.homMk` apply. -/
abbrev sectionPoint {X S : Scheme.{u}} (f : X ⟶ S) (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S) (T : Over S) :
    T ⟶ Over.mk f :=
  Over.homMk (T.hom ≫ σ) (by simp [hσ])

/-! ### The Abel morphism from a power -/

section Abel

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  (hdim : ∀ s : S, topologicalKrullDim ↥(f.fiber s) ≤ 1) (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S)

/-- The structure morphism of `Over.mk f` is separated. -/
instance isSeparated_overMk : IsSeparated (Over.mk f).hom :=
  inferInstanceAs (IsSeparated f)

/-- The power $X^n$ of $X$ over $S$. It is an abbreviation, so that the results on products apply.
-/
abbrev fibrePower (n : ℕ) : Over S := ∏ᶜ fun _ : Fin n ↦ Over.mk f

/-- The rigidified class of the divisor
$\Gamma_{\mathrm{pr}_1} + \dots + \Gamma_{\mathrm{pr}_n} - n\sigma$ on $X \times_S X^n$. -/
def abelPowerClass (n : ℕ) : DCAG.Picard.ofScheme (bc f (fibrePower f n)) :=
  normalize f σ hσ (fibrePower f n)
    (abelClass f (DCAG.Hilbert.familyOfPoints (Over.mk f) (fibrePower f n)
        fun i ↦ Pi.π (fun _ : Fin n ↦ Over.mk f) i) -
      abelClass f (DCAG.Hilbert.familyOfPoints (Over.mk f) (fibrePower f n)
        fun _ : Fin n ↦ sectionPoint f σ hσ (fibrePower f n)))

/-- The class of $\Gamma_{x_1} + \dots + \Gamma_{x_n}$ for morphisms $x_i : T \to X$ has degree $n$
on every fibre. -/
theorem relativeInvertibleDegreeHomAt_abelClass_familyOfPoints (T : Over S) {n : ℕ}
    (x : Fin n → (T ⟶ Over.mk f)) (t : T.left) :
    relativeInvertibleDegreeHomAt (bcProj f T) (topologicalKrullDim_fiber_bcProj_le f hdim T) t
      (DCAG.Hilbert.familyOfPoints (Over.mk f) T x).picardClass = n :=
  relativeInvertibleDegreeHomAt_abelClass f hdim _ t

/-- The class `abelPowerClass` is killed by the pullback along the section. -/
theorem abelPowerClass_mem_group (n : ℕ) :
    (smallEquiv (bc f (fibrePower f n))).symm (abelPowerClass f σ hσ n) ∈
      group f σ hσ (fibrePower f n) := by
  rw [mem_group_iff, AddEquiv.apply_symm_apply, abelPowerClass,
    schemePullbackClass_bcSection_normalize]

/-- The class `abelPowerClass` has degree zero on every fibre. -/
theorem abelPowerClass_mem_groupZero (n : ℕ) :
    (⟨_, abelPowerClass_mem_group f σ hσ n⟩ : group f σ hσ (fibrePower f n)) ∈
      groupZero f hdim σ hσ (fibrePower f n) := by
  refine (mem_groupZero_iff f hdim σ hσ _ _).2 fun t ↦ ?_
  rw [degree_apply, AddEquiv.apply_symm_apply, abelPowerClass,
    relativeInvertibleDegreeHomAt_normalize f σ hσ hdim, map_sub,
    relativeInvertibleDegreeHomAt_abelClass f hdim, relativeInvertibleDegreeHomAt_abelClass f hdim,
    sub_self]

omit [IsProper f] [SmoothOfRelativeDimension 1 f] in
/-- The composite of $y : T' \to T$ with the section $T \to X$ is the section $T' \to X$. -/
theorem comp_sectionPoint {T' T : Over S} (y : T' ⟶ T) :
    y ≫ sectionPoint f σ hσ T = sectionPoint f σ hσ T' := by
  ext
  simp [Over.w_assoc y]

/-- The pullback along $g : T' \to T$ of the class of $\Gamma_{x_1} + \dots + \Gamma_{x_n}$ is the
class of $\Gamma_{x_1 g} + \dots + \Gamma_{x_n g}$. -/
private theorem schemePullbackClass_abelClass_familyOfPoints {T' T : Over S} (g : T' ⟶ T) {n : ℕ}
    (x : Fin n → (T ⟶ Over.mk f)) :
    DCAG.Picard.schemePullbackClass (bcMap f g)
        (abelClass f (DCAG.Hilbert.familyOfPoints (Over.mk f) T x)) =
      abelClass f (DCAG.Hilbert.familyOfPoints (Over.mk f) T' fun i ↦ g ≫ x i) := by
  rw [abelClass_baseChange, DCAG.Hilbert.baseChange_familyOfPoints]

/-- Let $T$ be a scheme over $S$ with exactly one point. The pullback of `abelPowerClass` along
$y = (x_1, \dots, x_n) : T \to X^n$ is
$[\mathcal{O}(\Gamma_{x_1} + \dots + \Gamma_{x_n})] - [\mathcal{O}(n\sigma_T)]$. -/
theorem schemePullbackClass_bcMap_abelPowerClass {T : Over S} [Subsingleton T.left]
    [Nonempty T.left] (n : ℕ) (y : T ⟶ fibrePower f n) :
    DCAG.Picard.schemePullbackClass (bcMap f y) (abelPowerClass f σ hσ n) =
      (DCAG.Hilbert.familyOfPoints (Over.mk f) T
          fun i ↦ y ≫ Pi.π (fun _ : Fin n ↦ Over.mk f) i).picardClass -
        (DCAG.Hilbert.familyOfPoints (Over.mk f) T
          fun _ : Fin n ↦ sectionPoint f σ hσ T).picardClass := by
  have h : normalize f σ hσ T = id :=
    funext fun c ↦ normalize_eq_self f σ hσ T c (DCAG.Picard.eq_zero_of_subsingleton _)
  rw [abelPowerClass, normalize_bcMap, h, id_eq, DCAG.Picard.schemePullbackClass_sub,
    schemePullbackClass_abelClass_familyOfPoints, schemePullbackClass_abelClass_familyOfPoints]
  simp only [comp_sectionPoint]

variable {A : Grp (Over S)} (e : yonedaGrp.obj A ≅ functorZero f hdim σ hσ)

/-- The Abel morphism $X^n \to A$: the morphism of the class `abelPowerClass`. It sends a point
$(x_1, \dots, x_n)$ to the class of $\mathcal{O}(x_1 + \dots + x_n - n\sigma)$. -/
def abelPowerHom (n : ℕ) : fibrePower f n ⟶ A.X :=
  classifyingHom f hdim σ hσ e _ (abelPowerClass_mem_groupZero f hdim σ hσ n)

end Abel

/-! ### The powers of a proper scheme -/

/-- The powers of a proper scheme over $S$ are proper over $S$. -/
theorem isProper_fibrePower_hom {S : Scheme.{u}} (Y : Over S) [IsProper Y.hom] (n : ℕ) :
    IsProper (∏ᶜ fun _ : Fin n ↦ Y).hom := by
  induction n with
  | zero =>
    have := DCAG.Scheme.isIso_fibrePower_zero_hom Y
    infer_instance
  | succ n ih =>
    have h : (∏ᶜ fun _ : Fin (n + 1) ↦ Y).hom = (DCAG.Scheme.fibrePowerSuccIso Y n).hom.left ≫
        ((∏ᶜ fun _ : Fin n ↦ Y) ⨯ Y).hom := (Over.w _).symm
    have : IsIso (DCAG.Scheme.fibrePowerSuccIso Y n).hom.left := (Over.forget S).map_isIso _
    rw [h, DCAG.Scheme.prod_hom_eq]
    infer_instance

end DCAG.RigidifiedPicard

end
