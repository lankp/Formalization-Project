/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveTwistAcyclicity/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.CoherentSerreVanishing
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessCoproduct.RingBase
public import SchemeTheory.CohomologyOfSchemes.DerivedPushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.Cohomology
public import SchemeTheory.CohomologyOfSchemes.LerayAffineBase.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjTwistCoherence.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjTwistQuotient.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Devissage
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.Locality
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.RingBase
public import SchemeTheory.CohomologyOfSchemes.UniformVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.Vanishing
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.HighTwistDevissage.FiniteSum
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.MapBaseChange
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartGamma
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.Varieties.FreeStalkBasis.BiprodPowStalk

/-!
# Cohomology of the nonnegative twists on projective space over an affine scheme

Let `W` be an affine scheme.

## Main results

* `DCAG.AlgebraicGeometry.ProjectiveTwistAcyclicity.isZero_Hgroup_twistOver_of_isAffine`: `Hᵖ(ℙⁿ_W,
  𝒪(d)) = 0` for `d ≥ 0` and `p > 0`.
* `DCAG.AlgebraicGeometry.ProjectiveTwistAcyclicity.isZero_Hgroup_tensorPowModule`: the same for the
  tensor powers of `𝒪(1)`.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.ProjectiveCohomology
open DCAG.AlgebraicGeometry.ProjTwistTensorPow
open DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage
open DCAG.AmpleProjectiveImmersion

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.AlgebraicGeometry.ProjectiveTwistAcyclicity

attribute [local instance] HasDerivedCategory.standard

/-! ### The base-change model over a ring -/

/-- For a commutative ring `R`, `Hᵖ(ℙⁿ_R, 𝒪(d)) = 0` for `d ≥ 0` and `p > 0`. -/
@[sga "6 III 2.2.2" "special case"]
theorem isZero_Hgroup_twistOver_specOf (S : Type u) [CommRing S] (n : ℕ) (d : ℤ) (hd : 0 ≤ d)
    (p : ℕ) (hp : 0 < p) :
    IsZero (Hgroup (projectiveSpaceOverRing n (CommRingCat.of S)).ringCatSheaf ⊤ p
      (twistOver n (Spec (CommRingCat.of S)) d)) := by
  have hz0 :=
    DCAG.ProjectiveSpace.SerreVanishing.isZero_Hgroup_twistingSheaf_of_pos S n d hd p hp
  have hz := (DCAG.Cohomology.SchemeIso.isZero_Hgroup_pullback_iff (projModelIso S n).symm
    (twistingSheaf (polyGrading S n) d) p).2 hz0
  obtain ⟨e⟩ := nonempty_projectiveTwistingSheaf_iso_pullback_projModelIso_inv S n d
    (DCAG.AlgebraicGeometry.TwistChartLocality.hasPolyTwistTransport S n d)
  exact hz.of_iso
    ((Hfunctor (projectiveSpaceOverRing n (CommRingCat.of S)).ringCatSheaf ⊤ p).mapIso e)

/-! ### An arbitrary affine base -/

/-- The morphism of projective spaces of an isomorphism of the bases is an isomorphism. -/
instance isIso_projectiveSpaceOverMap (n : ℕ) {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    IsIso (projectiveSpaceOverMap n g) :=
  (isPullback_projectiveSpaceOverMap n g).isIso_fst_of_isIso

/-- For an affine scheme `W`, `Hᵖ(ℙⁿ_W, 𝒪(d)) = 0` for `d ≥ 0` and `p > 0`. -/
theorem isZero_Hgroup_twistOver_of_isAffine (n : ℕ) (W : Scheme.{u}) [IsAffine W] (d : ℤ)
    (hd : 0 ≤ d) (p : ℕ) (hp : 0 < p) :
    IsZero (Hgroup (projectiveSpaceOver n W).ringCatSheaf ⊤ p (twistOver n W d)) := by
  let eP : projectiveSpaceOver n (Spec (CommRingCat.of ↥(Γ(W, ⊤)))) ≅ projectiveSpaceOver n W :=
    asIso (projectiveSpaceOverMap n W.isoSpec.inv)
  refine (DCAG.Cohomology.SchemeIso.isZero_Hgroup_pullback_iff eP (twistOver n W d) p).1 ?_
  refine (isZero_Hgroup_twistOver_specOf ↥(Γ(W, ⊤)) n d hd p hp).of_iso ?_
  exact (Hfunctor
      (projectiveSpaceOver n (Spec (CommRingCat.of ↥(Γ(W, ⊤))))).ringCatSheaf ⊤ p).mapIso
    (twistOverPullbackIso n W.isoSpec.inv d)

/-! ### The tensor-power spelling -/

/-- For an affine scheme `W`, `Hᵖ(ℙⁿ_W, 𝒪(1)^{⊗ m}) = 0` for `m : ℕ` and `p > 0`. -/
theorem isZero_Hgroup_tensorPowModule (n : ℕ) (W : Scheme.{u}) [IsAffine W] (m : ℕ) (p : ℕ)
    (hp : 0 < p) :
    IsZero (Hgroup (projectiveSpaceOver n W).ringCatSheaf ⊤ p
      (DCAG.Ample.tensorPowModule (projectiveSpaceOver n W)
        (projectiveSpaceTwistingSheaf n W) (m : ℤ))) :=
  (isZero_Hgroup_twistOver_of_isAffine n W (m : ℤ) (Int.natCast_nonneg m) p hp).of_iso
    ((Hfunctor (projectiveSpaceOver n W).ringCatSheaf ⊤ p).mapIso
      (tensorPowModuleProjectiveTwistIso n W (m : ℤ)))

/-- For an affine scheme `W` there is an `m₀` such that `Hᵖ(ℙⁿ_W, 𝒪(1)^{⊗ m}) = 0` for `m ≥ m₀` and
`p > 0`. -/
@[sga "6 III 2.2.2" "special case"]
theorem twistAcyclicity_projectiveSpace (n : ℕ) (W : Scheme.{u}) [IsAffine W] :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ p : ℕ, 0 < p →
      IsZero (Hgroup (projectiveSpaceOver n W).ringCatSheaf ⊤ p
        (DCAG.Ample.tensorPowModule (projectiveSpaceOver n W)
          (projectiveSpaceTwistingSheaf n W) (m : ℤ))) :=
  ⟨0, fun m _ p hp => isZero_Hgroup_tensorPowModule n W m p hp⟩

end DCAG.AlgebraicGeometry.ProjectiveTwistAcyclicity

end
