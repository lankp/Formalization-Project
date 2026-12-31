/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/FieldFibreCondition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedFibreOverField
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatRankOpenUniversal
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.AlongAnIsomorphism
public import Preliminaries.CohomologyOnSites.DerivedTensor.CanonicalBifunctorComparison

/-!
# Direct images in one degree over a field

Let $Y$ be a proper scheme over a field $K$ and $\mathcal{F}$ a module of finite presentation on
$Y$. If $\dim_K H^i(Y, \mathcal{F}) = r$ and the cohomology in all other degrees is zero, then
$Rg_*\mathcal{F}$ is a finite locally free module of rank $r$ placed in degree $i$, where
$g : Y \to \operatorname{Spec} K$ is the structure morphism.

## Main results

* `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.hasDerivedPushforwardRank_of_finrank`: the
  criterion.

## References

* [Stacks Project, Tag 0B9S](https://stacks.math.columbia.edu/tag/0B9S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

attribute [local instance 10000] HasDerivedCategory.standard

/-- Let $g : Y \to \operatorname{Spec} K$ be proper and of finite presentation, and let
$\mathcal{F}$ be a module of finite presentation on $Y$ that is flat over $K$. If
$\dim_K H^i(Y, \mathcal{F}) = r$ and $\dim_K H^j(Y, \mathcal{F}) = 0$ for all $j \ne i$, then
$Rg_*\mathcal{F}$ is a finite locally free module of rank $r$ placed in degree $i$. -/
theorem hasDerivedPushforwardRank_of_finrank (K : Type u) [Field K] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of K)) (hfp : FinitePresentation g) [IsProper g] (F : Y.Modules)
    (hF : F.IsFinitePresentation) (hflat : IsFlatOver g.toLRSHom.toShHom F) (i : ℕ) (r : ℕ)
    (hi : Module.finrank K (cohomologyOverField K g F i) = r)
    (hj : ∀ j : ℕ, j ≠ i → Module.finrank K (cohomologyOverField K g F j) = 0) :
    HasDerivedPushforwardRank g F i r := by
  have hperf := perfectDerivedPushforward g hfp
    inferInstance F hF hflat
  have hpc := DerivedFibreBetti.isPseudoCoherent_of_isPerfect _ hperf
  set E := derivedPushforwardModule g F
  set U := Scheme.Modules.singleDegreeRankOpen E (i : ℤ) r
  have hU (pt : Spec (.of K)) : pt ∈ U := by
    refine (Scheme.Modules.mem_singleDegreeRankOpen_iff E (i : ℤ) r hperf pt).2 fun j ↦ ?_
    rw [← DerivedFibreBetti.derivedFiberBetti_apply (Spec (.of K)) E hpc j pt]
    rcases lt_or_ge j 0 with hneg | hnn
    · rw [DerivedFibreOverField.derivedFiberBetti_derivedPushforwardModule_of_neg K g F hpc hneg,
        ite_eq_right (by lia)]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hnn
      rw [DerivedFibreOverField.derivedFiberBetti_derivedPushforwardModule K g F hpc n]
      obtain rfl | hn := eq_or_ne n i
      · rw [ite_eq_left rfl, hi]
      · rw [ite_eq_right (by exact_mod_cast hn), hj n hn]
  have hfac : ∃ h : Spec (.of K) ⟶ U.toScheme, h ≫ U.ι = 𝟙 _ :=
    ⟨IsOpenImmersion.lift U.ι (𝟙 _) (by simpa [Set.subset_def] using hU),
      IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨M, hM, ⟨e⟩⟩ :=
    (Scheme.Modules.factorsThrough_singleDegreeRankOpen_iff_derivedPullback E (i : ℤ) r hperf
      (𝟙 _)).1 hfac
  exact ⟨M, hM, ⟨((DCAG.Cohomology.DerivedPushforwardAssociativity.derivedPullbackIdIso _).app
    E).symm ≪≫
    e⟩⟩

end AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

end
