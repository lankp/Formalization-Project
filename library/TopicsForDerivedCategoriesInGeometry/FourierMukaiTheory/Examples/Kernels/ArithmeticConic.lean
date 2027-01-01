/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.QuasiExcellent.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Defs
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.ArithmeticConic.Points
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.OpenSubspace
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Basic
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FibrationBaseChange
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Kernels.ZeroKernel
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Locus.OpenSubspace
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.ArithmeticConic.DiagonalKernel
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.DiagonalIdealSetup
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.EtaleBaseChange

/-!
# The ideal sheaf of the diagonal of an arithmetic conic

Let `R = ℤ[√-3]`, let `f : Y ⟶ Spec R` be the conic `xy = 25z²`, and `𝓘` the ideal sheaf of its
diagonal.  The loci `fm_sg(𝓘)` and `FM_sg(𝓘)` are the complement of the prime `𝔭₂` over `2`.

* After base change to the open subspace `Spec R ∖ {𝔭₂}` the loci are everything.
* Over the local ring `T` of `R` at `(5)`, which is regular, `Φ_𝓘^sg` is an autoequivalence of
  `D_sg(Y ×_R T)`, and this category is not zero.

## Main results

* `DCAG.Examples.ArithmeticConic.equivalenceLocus_baseChange_openPointsSubspace`
* `DCAG.Examples.ArithmeticConic.isRegularSpace_and_exists_not_isZero_dsg`

### Hypotheses shown to hold together

* [Lan26g, Proposition 1.8]: an étale morphism and a kernel whose loci are neither empty nor
  everything.
* [Lan26g, Corollary 1.11]: a regular base and a proper Gorenstein morphism `f` with
  `𝒪 ≅ Rf_*𝒪` for which `Φ_𝓘^sg` is an autoequivalence of a category that is not zero.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.AlgebraicSpace.Elliptic DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic DCAG.SingularityCategory
  DCAG.Examples.Elliptic

universe u

namespace DCAG.Examples.ArithmeticConic

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable (B : BigFppfSite.{u})

/-- `Spec ℤ[√-3]` lies in every big fppf site. -/
local notation "hR" => Space.contains_spec_of_countable B BaseRing

/-- Let `V = Spec R ∖ {𝔭₂}`, an open subspace of `Spec R` with inclusion `t`.  The locus
`FM_sg(𝓘)` is `V`, and after base change along the étale morphism `t` it is all of `V`. -/
theorem equivalenceLocus_baseChange_openPointsSubspace (hqe : IsQuasiExcellentSpace (base hR))
    (hV : IsOpen ({pointTwo B}ᶜ : Set (Pts (base hR)))) :
    let t := openPointsSubspaceHom B _ hR _ _ hV
    equivalenceLocus (conic hR) (conic hR) (idealSheaf (conic hR)) = {pointTwo B}ᶜ ∧
      equivalenceLocus (pullback.snd (conic hR) t) (pullback.snd (conic hR) t)
        (baseChangeKernel (conic hR) (conic hR) t (idealSheaf (conic hR))) = Set.univ := by
  intro t
  have h := (fullyFaithfulLocus_and_equivalenceLocus_conic B).2
  refine ⟨h, ?_⟩
  have hS' := isNoetherianSpace_base B
  have hf := isProperHom_conic B
  have hfl := isFlatHom_conic B
  have hI := isRelPerfOver_idealSheaf_conic B
  have hIb := dbCoh_idealSheaf_conic B
  have hW := BaseChange.isNoetherianSpace_of_isProperHom
    (pullback.snd (conic hR) (conic hR))
    (BaseChange.isNoetherianSpace_of_isProperHom _ hS' hf)
    (BaseChange.isProperHom_snd hf)
  let adjZ := coheratorAdj _ hW.1 hW.2.1
  have hr := isRelPerfOver_properRightAdjointKernel_idealSheaf (conic hR) hS' hf adjZ
    (isGorensteinHom_conic B) hIb.1.2
  have ht : IsEtale B _ hR t.hom :=
    isEtale_of_isOpenImmersion B _ hR (Openness.isOpenImmersion_openPointsSubspaceHom _ hV)
  have hp := preimage_equivalenceLocus_eq (conic hR) (conic hR) t hS'
    (Openness.isNoetherianSpace_openPointsSubspace _ hV hS') hf hfl hf hfl
    ⟨_, hIb.1.2⟩ hIb hI.1 hI.2 adjZ hr.1 hr.2 ht hqe
  refine hp.symm.trans (Set.eq_univ_of_forall fun x ↦ ?_)
  rw [Set.mem_preimage, h]
  exact (Openness.range_ptsMap_openPointsSubspaceHom _ hV).subset ⟨x, rfl⟩

private theorem isEquivalenceOnDsg_transformOver_idealSheaf {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (hfl : IsFlatHom f) (hreg : IsRegularSpace X) :
    IsEquivalenceOnDsg (transformOver f f (idealSheaf f)) :=
  have hI := isRelativelyPerfect_fst_snd_idealSheaf f hf hfl
  (isEquivalenceOnDsg_transformOver_iff _ _ hX hf hf (dbCoh_idealSheaf _ hX hf) hI.1 hI.2).2
    (isEquivalence_transformSg_idealSheaf _ hX hf _ _ _ hfl hreg)

/-- Let `T` be the spectrum of the local ring of an étale germ of `Spec R` at `(5)`, and `g` the
base change of the conic to `T`.  Then `T` is regular, `g` is proper and Gorenstein, and the
category `D_sg` of its source is not zero. -/
theorem isRegularSpace_and_exists_not_isZero_dsg (s : EtaleGerm (base hR) (pointFive B)) :
    IsRegularSpace s.localSpace ∧ IsProperHom (pullback.snd (conic hR) s.localHom) ∧
      IsGorensteinHom (pullback.snd (conic hR) s.localHom) ∧
      IsEquivalenceOnDsg (transformOver (pullback.snd (conic hR) s.localHom)
        (pullback.snd (conic hR) s.localHom) (idealSheaf (pullback.snd (conic hR) s.localHom))) ∧
      ∃ A : Dsg (pullback (conic hR) s.localHom), ¬ IsZero A := by
  have hS' := isNoetherianSpace_base B
  have hf := isProperHom_conic B
  have hT := s.isNoetherianSpace_localSpace hS'
  have hreg : IsRegularSpace s.localSpace := (isRegularSpace_localSpace_iff hS' s).2 (by
    rw [regularLocus_base]
    exact pointFive_ne_pointTwo B)
  have hp := BaseChange.isProperHom_snd (f₂ := s.localHom) hf
  have hg := isGorensteinHom_of_isPullback (IsPullback.of_hasPullback _ s.localHom) hS' hf
    (isGorensteinHom_conic B)
  exact ⟨hreg, hp, hg, isEquivalenceOnDsg_transformOver_idealSheaf B _ hT hp
    (isFlatHom_of_isGorensteinHom _ hg) hreg, exists_not_isZero_dsg_conic B s⟩

end DCAG.Examples.ArithmeticConic
