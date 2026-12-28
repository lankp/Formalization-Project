/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.DerivedCategory.Triangulated.Defs
import FourierMukai.AlgebraicSpace.DqcFunctors.Defs
import FourierMukai.AlgebraicSpace.InternalHom.Defs
import FourierMukai.BaseChange.Adjoints.Defs
import FourierMukai.BaseChange.Cube.Defs
import FourierMukai.BaseChange.Defs
import FourierMukai.CategoricalPreliminaries.Defs
import FourierMukai.Duality.Defs
import FourierMukai.Examples.Defs
import FourierMukai.Examples.EllipticFibration.Defs
import FourierMukai.IntegralTransform.Defs
import FourierMukai.IntegralTransform.Kernels.Defs
import FourierMukai.IntegralTransform.Kernels.Induced.Defs
import FourierMukai.Mates.Defs
import FourierMukai.Mates.Monoidal.Defs
import FourierMukai.Mates.PullPush.Defs
import FourierMukai.Openness.Defs
import FourierMukai.Perfectness.Defs
import FourierMukai.Reflexivity.Defs
import FourierMukai.RelativelyPerfect.Defs
import FourierMukai.WeakApproximability.Defs
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafDuality
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleHigherDirectImageRestriction
import StacksFrontier.AlgebraicGeometry.Duality.GorensteinSchemes.Basic
import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImageFTS.Composition
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Perfect.SupportedClassicalGenerator
import StacksFrontier.AlgebraicGeometry.Properties.Regular
import StacksFrontier.AlgebraicGeometry.Spaces.AffineLineDirectImageFree
import StacksFrontier.AlgebraicGeometry.Spaces.AffineQuasicoherentDerivedEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.DualityBaseChangeMap
import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjoint
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleSubmodulePushforward
import StacksFrontier.AlgebraicGeometry.Spaces.FieldExtensionDescent.AlgebraicClosureSite
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompactImageFlatBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.InverseImageSliceTensor
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectRetract
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.RelativeSubcategory
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedQuasicoherentDerived
import StacksFrontier.AlgebraicGeometry.Spaces.PointsRepresented
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeAmpleOpenLocus
import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpace
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModuleAdjunction
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedProjectionFormula
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTensorCoherence
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRepresentableBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
import StacksFrontier.Homology.DerivedCategory.ZeroDifferentialCoproduct
import FourierMukai.BaseChange.BoundedCoherent.BaseChangeCoherent
import FourierMukai.BaseChange.BoundedCoherent.PreservationCriterion
import FourierMukai.BaseChange.Properness.CoherentTestObjects
import FourierMukai.Equivalence.DescentAscent
import FourierMukai.Examples.EllipticFibration.IdealSheafResults
import FourierMukai.Openness.FourierMukaiLocus

/-!
# The introduction: the solution of the comparator for [GL26]

The statements of `Preprints/Full/GL26.lean` on the introduction, proved from the library's tagged
theorems.  This is a part of the solution module `FourierMukaiTest.Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open FourierMukai FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries
  FourierMukai.Examples.Elliptic FourierMukai.IntegralTransform
  FourierMukai.IntegralTransform.Elliptic FourierMukai.Openness FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Kernels

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Theorem 1.2**, by `FourierMukai.Openness.isOpen_FMLocus_fmLocus_and_preimage_eq`. -/
theorem thm_fm_locus (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : DbCoh _ K) :
    (IsOpen (FMLocus f₁ f₂ K) ∧
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'),
          ptsMap t ⁻¹' FMLocus f₁ f₂ K =
            FMLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
              (FourierMukai.IntegralTransform.baseChangeKernel f₁ f₂ t K)) ∧
      (IsRelPerfOverFst f₁ f₂ K → IsRelPerfOverSnd f₁ f₂ K →
        IsOpen (fmLocus f₁ f₂ K) ∧
          ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'),
            ptsMap t ⁻¹' fmLocus f₁ f₂ K =
              fmLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
                (FourierMukai.IntegralTransform.baseChangeKernel f₁ f₂ t K)) :=
  Openness.isOpen_FMLocus_fmLocus_and_preimage_eq f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hK

end Kernels

/-- **Theorem 1.3**, by `FourierMukai.BaseChange.isRelativelyPerfect_tfae`. -/
theorem thm_stacky_all_coincide {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsProperHom f)
    (E : D B S hS Y) (hE : Dqc Y E) (hE' : FourierMukai.AlgebraicSpace.IsPseudoCoherent Y E) :
    List.TFAE
      [FourierMukai.RelativelyPerfect.IsRelativelyPerfect f E,
        ∀ A : D B S hS X, DbCoh X A → DbCoh Y (tensorObj E ((pull f).obj A)),
        IsQuasiPerfect f E] :=
  BaseChange.isRelativelyPerfect_tfae f hX hY hf E hE hE'

section Transforms

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Corollary 1.4**, by
`FourierMukai.BaseChange.isRelativelyPerfect_iff_transformOver_preserves`. -/
theorem cor_preservation (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (E : D B S hS (Limits.pullback f₁ f₂)) (hE : DminusCoh _ E) :
    (FourierMukai.RelativelyPerfect.IsRelativelyPerfect (pullback.fst f₁ f₂) E ↔
        ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A)) ∧
      (FourierMukai.RelativelyPerfect.IsRelativelyPerfect (pullback.snd f₁ f₂) E ↔
        ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A)) :=
  BaseChange.isRelativelyPerfect_iff_transformOver_preserves f₁ f₂ hS' hf₁ hf₂ E hE

/-- **Theorem 1.5**, by `FourierMukai.BaseChange.isRelPerfOver_baseChangeKernel_tfae`. -/
theorem introthm_base_change (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DbCoh _ K) :
    List.TFAE
      [IsRelPerfOverFst f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
            (FourierMukai.IntegralTransform.baseChangeKernel f₁ f₂ t K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (FourierMukai.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
            (FourierMukai.IntegralTransform.baseChangeKernel f₁ f₂ t K)] ∧
    List.TFAE
      [IsRelPerfOverSnd f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
            (FourierMukai.IntegralTransform.baseChangeKernel f₁ f₂ t K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (FourierMukai.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
            (FourierMukai.IntegralTransform.baseChangeKernel f₁ f₂ t K)] :=
  BaseChange.isRelPerfOver_baseChangeKernel_tfae f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK

/-- **Theorem 1.6**, by `FourierMukai.Equivalence.tfae_descentAscent_closedFibres`. -/
theorem introthm_descent_ascent (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DbCoh _ K) (h₁ : IsRelPerfOverFst f₁ f₂ K)
    (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    List.TFAE
      [FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K),
        ∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
          FullyFaithfulOn (DbCoh _) (DbCoh _) (FourierMukai.IntegralTransform.fibreTransform f₁ f₂
            x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          FullyFaithfulOn (DbCoh _) (DbCoh _) (FourierMukai.IntegralTransform.fibreTransform f₁ f₂
            x.hom K)] ∧
    List.TFAE
      [IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K),
        ∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
          IsEquivalenceOn (DbCoh _) (DbCoh _) (FourierMukai.IntegralTransform.fibreTransform f₁ f₂
            x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsEquivalenceOn (DbCoh _) (DbCoh _) (FourierMukai.IntegralTransform.fibreTransform f₁ f₂
            x.hom K)] :=
  have h := Equivalence.tfae_descentAscent_closedFibres f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hK h₁ h₂
  ⟨h false, h true⟩

end Transforms

/-- **Theorem 1.7**, by `FourierMukai.Examples.Elliptic.isEquivalenceOn_transformOver_idealSheaf`.
-/
theorem thm_elliptic_fibration_autoequivalence {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsEllipticFibration f) :
    IsEquivalenceOn (DbCoh Y) (DbCoh Y) (transformOver f f (idealSheaf f)) :=
  isEquivalenceOn_transformOver_idealSheaf f hf

end GL26
