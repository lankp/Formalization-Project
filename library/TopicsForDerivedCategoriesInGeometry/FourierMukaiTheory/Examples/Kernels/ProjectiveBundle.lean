/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.QuasiExcellent.Defs
public import Preliminaries.ModulesOnSites.Sheaf.ConstantSheafHom
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.DualNumberSpectrum
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.ProjectiveBundle.Defs
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.AdjointPair
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularFibreProduct
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Basic
import Preliminaries.CommutativeAlgebra.TrivSqZeroExt
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.DualNumbers
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Kernels.Equivalence
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.ProjectiveBundleZeroKernel
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Diagonal
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.GermwiseCriterion
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Regular
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Transport

/-!
# The identity functor of a projective bundle over a singular base

Let `f : Y ⟶ S'` be a proper flat morphism to a quasi-excellent Noetherian algebraic space, and `K`
the kernel `RΔ_*𝒪_Y` of the identity functor.  Then `K` and the kernel of the right adjoint are
relatively perfect over both factors, `Φ_K^sg` is the identity functor of `D_sg(Y)`, and
`FM_sg(K) = |S'|`.  If `Y` is a projective bundle over a Noetherian scheme that is not regular, then
`D_sg(Y)` is not zero.  An example is `ℙ^r_{k[ε]} ⟶ Spec k[ε]`, for a field `k`.

## Main definitions

* `DCAG.Examples.projectiveSpaceHom`: the projection `ℙ^r_{k[ε]} ⟶ Spec k[ε]`.

## Main results

* `DCAG.Examples.nonempty_transformSg_diagKernel_iso`: `Φ_K^sg` is the identity functor.
* `DCAG.Examples.equivalenceLocus_diagKernel`: `FM_sg(K) = |S'|`.
* `DCAG.Examples.exists_dsg_projectiveBundle_not_isZero`: `D_sg(P(ℰ)) ≠ 0`.
* `DCAG.Examples.isQuasiExcellentSpace_and_not_isRegular_dualNumberObject` and
  `DCAG.Examples.exists_dsg_projectiveSpace_not_isZero`: the example over `k[ε]`.

### Hypotheses shown to hold together

* [Lan26g, Theorem 1.5, Propositions 1.6 and 1.8, Setup 4.2, Lemmas 4.3, 4.4, 4.10 and 5.6, Theorem
  6.1, Propositions 6.2 and 6.4]: a proper flat morphism to a quasi-excellent space that is not
  regular, a kernel relatively perfect over both factors, and singularity categories that are not
  zero.  The kernel of the right adjoint is treated in
  `DCAG.Examples.isRelPerfOver_diagKernel`.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*.
* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  Lemma 2.25.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry (yonedaSpace)
open DCAG.IntegralTransform DCAG.RelativelyPerfect
open scoped DualNumber

namespace DCAG.Examples

open SingularityCategory AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `f : Y ⟶ S'` be a proper morphism to a Noetherian algebraic space.  The endofunctor of
`D_sg(Y)` defined by the kernel `RΔ_*𝒪_Y` of the identity functor is the identity functor. -/
theorem nonempty_transformSg_diagKernel_iso
    {S' Y : AlgebraicSpaces B S hS} {f : Y ⟶ S'} (hS' : IsNoetherianSpace S')
    (hf : IsProperHom f) (hK : DbCoh _ (IntegralTransform.diagKernel f))
    (h₁ : IsRelPerfOverFst f f (IntegralTransform.diagKernel f))
    (h₂ : IsRelPerfOverSnd f f (IntegralTransform.diagKernel f)) :
    Nonempty (transformSg f f hS' hf hf hK h₁ h₂ ≅ 𝟭 (Dsg Y)) :=
  let F := transformOver f f (IntegralTransform.diagKernel f)
  have h := dbCoh_le_and_perf_le_inverseImage_transformOver f f hS' hf hf hK h₁ h₂
  let e : dbCohMap F h.1 ≅ 𝟭 _ :=
    ((DbCoh Y).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft (ObjectProperty.ιOfLE BaseChange.dbCoh_le_dqc)
        (IntegralTransform.diagKernelTransformIso f hf) ≪≫ (Functor.leftUnitor _).symm)
  ⟨natIsoOfToDsgComp (toDsgCompDsgMapIso F h.1 h.2 ≪≫ Functor.isoWhiskerRight e _ ≪≫
    Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm)⟩

/-- Let `f : Y ⟶ S'` be a proper flat morphism to a quasi-excellent Noetherian algebraic space, and
`K` the kernel of the identity functor of `Y` over `S'`.  Then `FM_sg(K) = |S'|`. -/
theorem equivalenceLocus_diagKernel
    {S' Y : AlgebraicSpaces B S hS} {f : Y ⟶ S'} (hS' : IsNoetherianSpace S')
    (hqe : IsQuasiExcellentSpace S') (hf : IsProperHom f) (hfl : IsFlatHom f)
    (hK : DbCoh _ (IntegralTransform.diagKernel f))
    (h₁ : IsRelPerfOverFst f f (IntegralTransform.diagKernel f))
    (h₂ : IsRelPerfOverSnd f f (IntegralTransform.diagKernel f)) :
    equivalenceLocus f f (IntegralTransform.diagKernel f) = Set.univ := by
  have hP := BaseChange.isNoetherianSpace_of_isProperHom _
    (BaseChange.isNoetherianSpace_of_isProperHom _ hS' hf)
      (BaseChange.isProperHom_fst (f₁ := f) hf)
  let adjZ := coheratorAdj (pullback f f) hP.1 hP.2.1
  obtain ⟨_, -, hR⟩ := isRelPerfOver_diagKernel hS' hf adjZ
  obtain ⟨e⟩ := nonempty_transformSg_diagKernel_iso hS' hf hK h₁ h₂
  exact Set.eq_univ_of_forall (((tfae_isEquivalence_transformSg_of_isQuasiExcellentSpace f f hS' hf
    hfl hf hfl ⟨_, hK.1.2⟩ hK h₁ h₂ adjZ hR.1 hR.2 hqe).out 1 2).1
      (Functor.isEquivalence_of_iso e.symm))

section Bundle

variable (T : BigFppfOver B S hS) (ℰ : ((BigFppfOver.toScheme B S hS).obj T).Modules)
  [SheafOfModules.IsFiniteLocallyFree.{u, u, u} ℰ]
  [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]

/-- Let `T` be a Noetherian scheme which is not regular, and `ℰ` a vector bundle of positive rank on
`T`.  Then `D_sg(P(ℰ))` has a nonzero object. -/
theorem exists_dsg_projectiveBundle_not_isZero (hℰ : ∀ y, ℰ.fiberRank y ≠ 0)
    (hT : ¬ AlgebraicGeometry.IsRegular ((BigFppfOver.toScheme B S hS).obj T)) :
    ∃ A : Dsg (yonedaSpace B S hS (projectiveBundleObject T ℰ)), ¬ IsZero A := by
  have hN := BaseChange.isNoetherianSpace_of_isProperHom _
    (isNoetherian_yoneda_of_isNoetherian T) (isProperHom_projectiveBundleHom T ℰ)
  exact not_forall.1 ((isRegularSpace_iff_forall_isZero_dsg hN).not.1
    (not_isRegularSpace_projectiveBundleObject T ℰ hℰ hT))

end Bundle

section DualNumbers

variable {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)

variable (hS) in
/-- The scheme `Spec k[ε]`, as an object of the site. -/
abbrev dualNumberObject : BigFppfOver B S hS := overFieldObject hS hk σ (dualNumberHom k)

instance : _root_.AlgebraicGeometry.IsNoetherian
    ((BigFppfOver.toScheme B S hS).obj (dualNumberObject hS hk σ)) :=
  inferInstanceAs (_root_.AlgebraicGeometry.IsNoetherian (Spec (.of k[ε])))

variable (hS) in
/-- The free module of rank `r + 1` on `Spec k[ε]`. -/
abbrev freeBundle (r : ℕ) :
    ((BigFppfOver.toScheme B S hS).obj (dualNumberObject hS hk σ)).Modules :=
  SheafOfModules.free (ULift.{u} (Fin (r + 1)))

instance (r : ℕ) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (freeBundle hS hk σ r) (r + 1) :=
  SheafOfModules.isFiniteLocallyFreeOfRank_free (r + 1)

instance (r : ℕ) : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (freeBundle hS hk σ r) :=
  SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ (r + 1)

/-- The fibres of the free module of rank `r + 1` on `Spec k[ε]` are nonzero. -/
theorem fiberRank_freeBundle_ne_zero (r : ℕ)
    (y : (BigFppfOver.toScheme B S hS).obj (dualNumberObject hS hk σ)) :
    (freeBundle hS hk σ r).fiberRank y ≠ 0 := by
  rw [Scheme.Modules.fiberRank_eq_of_isFiniteLocallyFreeOfRank _ (r + 1)]
  exact r.succ_ne_zero

variable (hS) in
/-- The projection `ℙ^r_{k[ε]} ⟶ Spec k[ε]`, as a morphism of algebraic spaces. -/
abbrev projectiveSpaceHom (r : ℕ) :=
  projectiveBundleHom (dualNumberObject hS hk σ) (freeBundle hS hk σ r)

/-- The scheme `Spec k[ε]` is quasi-excellent, and not regular. -/
theorem isQuasiExcellentSpace_and_not_isRegular_dualNumberObject :
    IsQuasiExcellentSpace (yonedaSpace B S hS (dualNumberObject hS hk σ)) ∧
      ¬ IsRegular ((BigFppfOver.toScheme B S hS).obj (dualNumberObject hS hk σ)) :=
  ⟨(isQuasiExcellentSpace_yonedaSpace_iff _).2 fun x ↦
      have ⟨U, hx, hU⟩ := isExcellentScheme_of_locallyOfFiniteType_over_field k (dualNumberHom k) x
      ⟨U, hx, hU.1⟩,
    fun h ↦ not_isRegularSpace_dualNumber (hS := hS) hk σ ((isRegularSpace_yonedaSpace_iff _).2 h)⟩

/-- The singularity category of `ℙ^r_{k[ε]}` has a nonzero object. -/
theorem exists_dsg_projectiveSpace_not_isZero (r : ℕ) :
    ∃ A : Dsg (yonedaSpace B S hS (projectiveBundleObject (dualNumberObject hS hk σ)
      (freeBundle hS hk σ r))), ¬ IsZero A :=
  exists_dsg_projectiveBundle_not_isZero _ (freeBundle hS hk σ r)
    (fiberRank_freeBundle_ne_zero hk σ r)
    (isQuasiExcellentSpace_and_not_isRegular_dualNumberObject hk σ).2

end DualNumbers

end DCAG.Examples
