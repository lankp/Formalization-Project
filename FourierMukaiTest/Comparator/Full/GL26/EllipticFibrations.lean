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
import FourierMukai.Examples.EllipticFibration.IdealSheafResults
import FourierMukai.Examples.EllipticFibration.TrivialDualizingSheaf
import FourierMukai.Examples.NonSmoothCubic

/-!
# Elliptic fibrations: the solution of the comparator for [GL26]

The statements of `Preprints/Full/GL26.lean` on elliptic fibrations (Section 11), proved from the
library's tagged theorems.  This is a part of the solution module
`FourierMukaiTest.Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open FourierMukai FourierMukai.AlgebraicSpace FourierMukai.Examples.Elliptic
  FourierMukai.IntegralTransform FourierMukai.IntegralTransform.Elliptic
  FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The isomorphism between two cones of a morphism of a pretriangulated category. -/
private noncomputable def coneIso {C : Type*} [Category* C] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {X Y Z Z' : C} {f : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧} {v' : Y ⟶ Z'}
    {w' : Z' ⟶ X⟦(1 : ℤ)⟧} (h : Triangle.mk f v w ∈ distTriang C)
    (h' : Triangle.mk f v' w' ∈ distTriang C) : Z ≅ Z' :=
  Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ h h' (Iso.refl _) (Iso.refl _) (by simp))

/-- **Lemma 11.1**, by `FourierMukai.Examples.Elliptic.isRelativelyPerfect_fst_snd_diagCone`. -/
theorem lem_ideal_sheaf_relatively_perfect {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsProperHom f) (hfl : IsFlatHom f) (C : D B S hS (Limits.pullback f f))
    (v : (push (pullback.diagonal f)).obj (IntegralTransform.structureObj Y) ⟶ C)
    (w : C ⟶ (IntegralTransform.structureObj (Limits.pullback f f))⟦(1 : ℤ)⟧)
    (hC : Triangle.mk (structureUnit (pullback.diagonal f)) v w ∈
      distTriang (D B S hS (Limits.pullback f f))) :
    FourierMukai.RelativelyPerfect.IsRelativelyPerfect (pullback.fst f f) C ∧
      FourierMukai.RelativelyPerfect.IsRelativelyPerfect (pullback.snd f f) C := by
  let e := coneIso (structureConeTriangle_distinguished (pullback.diagonal f)) hC
  have h := isRelativelyPerfect_fst_snd_diagCone f hf hfl
  exact ⟨RelativelyPerfect.isRelativelyPerfect_of_iso e h.1,
    RelativelyPerfect.isRelativelyPerfect_of_iso e h.2⟩

/-- **Example 11.3** over a field, by
`FourierMukai.Examples.Elliptic.isEllipticFibration_pullback_snd_schemeSpaceMap`. -/
theorem ex_elliptic_fibrations {k : Type u} [Field k] (hk : B.Contains (Spec (.of k)))
    (σ : Spec (.of k) ⟶ S) {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [IsProper f]
    (hf : IsGenusOneCurve f)
    (hω : SheafOfModules.IsTrivial Y.presheaf Y.ringCatSheaf.2
      (Stacks.Duality.dualizingSheafOverField f)) :
    IsEllipticFibration (pullback.snd (Examples.overFieldHom hS hk σ f)
      (Examples.overFieldHom hS hk σ f)) :=
  have : IsProper (Y := Spec (.of k))
      ((BigFppfOver.toScheme B S hS).map (Examples.overFieldSiteHom hS hk σ f)) := ‹IsProper f›
  isEllipticFibration_pullback_snd_schemeSpaceMap (Examples.overFieldSiteHom hS hk σ f) hf hω

/-- **Example 11.3**, the fibres over a field, by
`FourierMukai.Examples.Elliptic.IsGenusOneCurve.fibre_pullback_snd`. -/
theorem ex_elliptic_fibrations_fibres {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] (hf : IsGenusOneCurve f)
    (hω : SheafOfModules.IsTrivial Y.presheaf Y.ringCatSheaf.2
      (Stacks.Duality.dualizingSheafOverField f)) {L : Type u} [Field L] {y : Spec (.of L) ⟶ Y}
    {W : Scheme.{u}} {q : W ⟶ Limits.pullback f f} {ρ : W ⟶ Spec (.of L)}
    (sq : IsPullback q ρ (pullback.snd f f) y) :
    ∃ _ : IsProper ρ, IsIso ((Scheme.ΓSpecIso (.of L)).inv ≫ ρ.appTop) ∧
      AlgebraicGeometry.IsGorenstein W ∧ IsProjectiveMorphism ρ ∧ IsGenusOneCurve ρ ∧
        SheafOfModules.IsTrivial W.presheaf W.ringCatSheaf.2
          (Stacks.Duality.dualizingSheafOverField ρ) :=
  hf.fibre_pullback_snd hω sq

/-- **Example 11.3** for self-products, by
`FourierMukai.Examples.Elliptic.IsEllipticFibration.pullback_snd_self`. -/
theorem ex_elliptic_fibrations_self_product {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hf : IsEllipticFibration f) : IsEllipticFibration (pullback.snd f f) :=
  hf.pullback_snd_self

/-- **Example 11.3** for products, by `FourierMukai.Examples.Elliptic.isEllipticFibration_pullback`.
-/
theorem ex_elliptic_fibrations_product {S' X Y : AlgebraicSpaces B S hS} {g : X ⟶ S'} {f : Y ⟶ S'}
    (hg : IsEllipticFibration g) (hf : IsEllipticFibration f) :
    IsEllipticFibration (pullback.fst g f) ∧ IsEllipticFibration (pullback.snd g f) :=
  isEllipticFibration_pullback hg hf

/-- **Proposition 11.4**, by
`FourierMukai.Examples.Elliptic.nonempty_baseChangeKernel_idealSheaf_iso`. -/
theorem prop_derived_pullback_ideal_sheaf {X Y T : AlgebraicSpaces B S hS} (f : Y ⟶ X) (t : T ⟶ X)
    (hf : IsProperHom f) (hfl : IsFlatHom f) :
    Nonempty (FourierMukai.IntegralTransform.baseChangeKernel f f t (idealSheaf f) ≅ idealSheaf
      (pullback.snd f t)) :=
  nonempty_baseChangeKernel_idealSheaf_iso f t hf hfl

end GL26
