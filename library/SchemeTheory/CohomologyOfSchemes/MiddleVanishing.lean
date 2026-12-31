/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/MiddleVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessCoproduct.RingBase
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.Cohomology
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.NoetherianInduction
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import SchemeTheory.CohomologyOfSchemes.LerayAffineBase.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjTwistCoherence.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjTwistQuotient.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjectiveTwistAcyclicity.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Devissage
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.Locality
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.RingBase
public import SchemeTheory.CohomologyOfSchemes.UniformVanishing.Basic
public import SchemeTheory.ConstructionsOfSchemes.HighTwistDevissage.FiniteSum
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Varieties.FreeStalkBasis.BiprodPowStalk

/-!
# Vanishing of the higher direct images of twists

For the structure morphism `f : ℙⁿ_S ⟶ S` over a scheme `S` and an integer `d` one has
`R^q f_* 𝒪(d) = 0` for `q ≠ 0, n`, and `f_* 𝒪(d) = 0` for `d < 0` and `n ≥ 1`.

## Main results

* `isZero_rightDerivedPlus_pushforward_twistOver_of_ne`: the first statement.
* `isZero_rightDerivedPlus_pushforward_twistOver_zero_of_neg`: the second statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01XT, 01XW
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.ProjectiveCohomology
open DCAG.AlgebraicGeometry.ProjTwistFunctor
open DCAG.AlgebraicGeometry.ProjTwistTensorPow
open DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage
open DCAG.ProjectiveSpace.Cohomology (twistCohomology isZero_twistCohomology)
open DCAG.AlgebraicGeometry.TopDegreeBaseChange
  (isZero_of_isZero_restrict_cover isZero_rightDerivedPlus_pushforward_of_isZero_cohomology)
open DCAG.Cohomology.AffineBase
  (isZero_rightDerivedPlus_moduleGlobalSections_iff_isZero_Hgroup)
open DCAG.AlgebraicGeometry.SchemeHigherDirectImage (rightDerivedPlusRestrictObjIso)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.MiddleVanishing

attribute [local instance 2000] HasDerivedCategory.standard

/-! ### Affine bases -/

/-- If `H^q(ℙⁿ_R, 𝒪(d))` is zero as a module over `R`, then it is zero as a module over the ring of
the sheaf of rings. -/
theorem isZero_Hgroup_twistingSheaf_of_isZero (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (q : ℕ)
    (h0 : IsZero (twistCohomology R n d q)) :
    IsZero (Hgroup (projRingSheaf (polyGrading R n)) ⊤ q
      (twistingSheaf (polyGrading R n) d)) := by
  have h1 : IsZero (((DCAG.Cohomology.sectionsFunctor
      (AlgebraicGeometry.Proj (polyGrading R n)) ⊤).rightDerived q).obj
      (twistingSheaf (polyGrading R n) d)) := by
    have hs : Subsingleton (twistCohomology R n d q) := ModuleCat.subsingleton_of_isZero h0
    rw [ModuleCat.isZero_iff_subsingleton]
    exact hs
  exact (DCAG.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup
    (projRingSheaf (polyGrading R n)) ⊤ q (twistingSheaf (polyGrading R n) d)).mp h1

/-- An isomorphism of schemes with modules preserves the vanishing of cohomology. -/
private theorem isZero_Hgroup_iff_of_iso_pullback {X Y : Scheme.{u}} (φ : X ≅ Y) (F : Y.Modules)
    (N : X.Modules) (e : N ≅ (Scheme.Modules.pullback φ.hom).obj F) (q : ℕ) :
    IsZero (Hgroup X.ringCatSheaf ⊤ q N) ↔ IsZero (Hgroup Y.ringCatSheaf ⊤ q F) :=
  ⟨fun h ↦ (DCAG.Cohomology.SchemeIso.isZero_Hgroup_pullback_iff φ F q).1
      (h.of_iso ((Hfunctor X.ringCatSheaf ⊤ q).mapIso e).symm),
    fun h ↦ ((DCAG.Cohomology.SchemeIso.isZero_Hgroup_pullback_iff φ F q).2 h).of_iso
      ((Hfunctor X.ringCatSheaf ⊤ q).mapIso e)⟩

/-- If `H^q(Proj R[T₀, …, Tₙ], 𝒪(d))` is zero, then so is the cohomology of `𝒪(d)` on `ℙⁿ_{Spec R}`.
-/
theorem isZero_Hgroup_twistOver_specOf_of_isZero (S : Type u) [CommRing S] (n : ℕ) (d : ℤ)
    (q : ℕ) (h0 : IsZero (twistCohomology S n d q)) :
    IsZero (Hgroup (projectiveSpaceOverRing n (CommRingCat.of S)).ringCatSheaf ⊤ q
      (twistOver n (Spec (CommRingCat.of S)) d)) := by
  obtain ⟨e⟩ := nonempty_projectiveTwistingSheaf_iso_pullback_projModelIso_inv S n d
    (DCAG.AlgebraicGeometry.TwistChartLocality.hasPolyTwistTransport S n d)
  exact (isZero_Hgroup_iff_of_iso_pullback (projModelIso S n).symm _ _ e q).2
    (isZero_Hgroup_twistingSheaf_of_isZero S n d q h0)

/-- If `W` is affine and `H^q(ℙⁿ, 𝒪(d))` is zero over the ring of functions of `W`, then it is zero
over `W`. -/
theorem isZero_Hgroup_twistOver_of_isAffine_of_isZero (n : ℕ) (W : Scheme.{u}) [IsAffine W]
    (d : ℤ) (q : ℕ) (h0 : IsZero (twistCohomology ↥(Γ(W, ⊤)) n d q)) :
    IsZero (Hgroup (projectiveSpaceOver n W).ringCatSheaf ⊤ q (twistOver n W d)) := by
  let eP : projectiveSpaceOver n (Spec (CommRingCat.of ↥(Γ(W, ⊤)))) ≅ projectiveSpaceOver n W :=
    asIso (projectiveSpaceOverMap n W.isoSpec.inv)
  exact (isZero_Hgroup_iff_of_iso_pullback eP _ _ (twistOverPullbackIso n W.isoSpec.inv d).symm
    q).1 (isZero_Hgroup_twistOver_specOf_of_isZero ↥(Γ(W, ⊤)) n d q h0)

/-! ### Higher direct images -/

/-- If `H^q(ℙⁿ_R, 𝒪(d))` is zero for every commutative ring `R`, then `R^q f_* 𝒪(d) = 0` over every
scheme. -/
theorem isZero_rightDerivedPlus_pushforward_twistOver_of_isZero (n : ℕ) (S : Scheme.{u}) (d : ℤ)
    (q : ℕ) (h0 : ∀ (R : Type u) [CommRing R], IsZero (twistCohomology R n d q)) :
    IsZero (((Scheme.Modules.pushforward (projectiveSpaceOver n S ↘ S)).rightDerivedPlus
      (q : ℤ)).obj (twistOver n S d)) := by
  refine isZero_of_isZero_restrict_cover (fun U : S.affineOpens ↦ U.1)
    (iSup_affineOpens_eq_top S) _ fun U ↦ ?_
  let V : S.Opens := U.1
  have : IsAffine V.toScheme := U.2
  have hA := isPullback_morphismRestrict (projectiveSpaceOver n S ↘ S) V
  have hB := (isPullback_projectiveSpaceOverMap n V.ι).flip
  let α := hA.isoIsPullback _ _ hB
  have hfst : α.hom ≫ projectiveSpaceOverMap n V.ι
      = ((projectiveSpaceOver n S ↘ S) ⁻¹ᵁ V).ι :=
    IsPullback.isoIsPullback_hom_snd _ _ hA hB
  let eT : (Scheme.Modules.restrictFunctor
        ((projectiveSpaceOver n S ↘ S) ⁻¹ᵁ V).ι).obj (twistOver n S d) ≅
      (Scheme.Modules.pullback α.hom).obj (twistOver n V.toScheme d) :=
    (Scheme.Modules.restrictFunctorIsoPullback _).app (twistOver n S d) ≪≫
      (Scheme.Modules.pullbackCongr hfst.symm).app (twistOver n S d) ≪≫
      ((Scheme.Modules.pullbackComp α.hom
        (projectiveSpaceOverMap n V.ι)).app (twistOver n S d)).symm ≪≫
      (Scheme.Modules.pullback α.hom).mapIso (twistOverPullbackIso n V.ι d)
  have hcohV := (isZero_rightDerivedPlus_moduleGlobalSections_iff_isZero_Hgroup
    ((projectiveSpaceOver n S ↘ S) ⁻¹ᵁ V).toScheme
    ((Scheme.Modules.restrictFunctor
      ((projectiveSpaceOver n S ↘ S) ⁻¹ᵁ V).ι).obj (twistOver n S d)) q).2
    ((isZero_Hgroup_iff_of_iso_pullback α _ _ eT q).2
      (isZero_Hgroup_twistOver_of_isAffine_of_isZero n V.toScheme d q
        (h0 ↥(Γ(V.toScheme, ⊤)))))
  exact (isZero_rightDerivedPlus_pushforward_of_isZero_cohomology
    ((projectiveSpaceOver n S ↘ S) ∣_ V) (q : ℤ) _ hcohV).of_iso
    (rightDerivedPlusRestrictObjIso (projectiveSpaceOver n S ↘ S) V q
      (twistOver n S d)).symm

/-- One has `R^q f_* 𝒪(d) = 0` except possibly for `q = 0`, `d ≥ 0` and for `q = n`, `d < 0`. -/
theorem isZero_rightDerivedPlus_pushforward_twistOver_vanishing (n : ℕ) (S : Scheme.{u}) (d : ℤ)
    (q : ℕ) (hq : ¬ ((q = 0 ∧ 0 ≤ d) ∨ (q = n ∧ d < 0))) :
    IsZero (((Scheme.Modules.pushforward (projectiveSpaceOver n S ↘ S)).rightDerivedPlus
      (q : ℤ)).obj (twistOver n S d)) :=
  isZero_rightDerivedPlus_pushforward_twistOver_of_isZero n S d q
    fun R _ ↦ isZero_twistCohomology R n d q hq

/-- For `f : ℙⁿ_S ⟶ S` one has `R^q f_* 𝒪(d) = 0` for `q ≠ 0, n`. -/
@[stacks 01XW "the degrees different from 0 and n"]
theorem isZero_rightDerivedPlus_pushforward_twistOver_of_ne (n : ℕ) (S : Scheme.{u}) (d : ℤ)
    (q : ℤ) (hq0 : q ≠ 0) (hqn : q ≠ (n : ℤ)) :
    IsZero (((Scheme.Modules.pushforward (projectiveSpaceOver n S ↘ S)).rightDerivedPlus q).obj
      (twistOver n S d)) := by
  rcases lt_trichotomy q 0 with h | h | h
  · exact isZero_rightDerivedPlus_pushforward_twistOver n S d q (Or.inl h)
  · exact absurd h hq0
  · rcases lt_or_gt_of_ne hqn with h' | h'
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
      exact isZero_rightDerivedPlus_pushforward_twistOver_vanishing n S d k
        (by rintro (⟨h, -⟩ | ⟨h, -⟩) <;> lia)
    · exact isZero_rightDerivedPlus_pushforward_twistOver n S d q (Or.inr h')

/-! ### Direct images of negative twists -/

/-- For `f : ℙⁿ_S ⟶ S` with `n ≥ 1` one has `f_* 𝒪(d) = 0` for `d < 0`. -/
theorem isZero_rightDerivedPlus_pushforward_twistOver_zero_of_neg (n : ℕ) (hn : 0 < n)
    (S : Scheme.{u}) (d : ℤ) (hd : d < 0) :
    IsZero (((Scheme.Modules.pushforward (projectiveSpaceOver n S ↘ S)).rightDerivedPlus 0).obj
      (twistOver n S d)) := by
  have h := isZero_rightDerivedPlus_pushforward_twistOver_vanishing n S d 0
    (by rintro (⟨-, h⟩ | ⟨h, -⟩) <;> lia)
  rwa [Nat.cast_zero] at h

end DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.MiddleVanishing
