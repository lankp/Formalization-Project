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
import FourierMukai.AlgebraicSpace.Supported.DerivedQuasiCoherentCompactGeneration
import FourierMukai.AlgebraicSpace.Supported.SchemeCompactGeneration
import StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.QcqsCoherator

/-!
# Compact generation: the solution of the comparator for [GL26]

The statements of `Preprints/Full/GL26.lean` on compact and classical generators for a scheme
(Example 2.2), proved from the library's theorems.  This is a part of the solution module
`FourierMukaiTest.Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

section Schemes

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FourierMukai.WeakApproximability
open Stacks.Duality Stacks.Duality.SupportedClassicalGenerator

universe w u

variable (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]

section LocallySmall

attribute [local instance] SheafOfModules.hasDerivedCategory
  AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

attribute [local instance 10000] Stacks.Duality.Coherator.isTriangulated_quasiCoherentProp in
/-- **Example 2.2**, by `FourierMukai.AlgebraicSpace.derivedQuasiCoherent_compactlyGenerated`. -/
theorem example_2_2 :
    HasCoproducts.{u} (quasiCoherentDerivedCategory X) ∧
      (∃ P : quasiCoherentDerivedCategory X,
        RingedSpace.IsPerfect (X := X.toRingedSpace) P.obj ∧
          IsCompactObject.{u} P ∧ IsZeroDetecting P ∧
          (ObjectProperty.singleton P).triangEnvelope =
            IsCompactObject.{u} (C := quasiCoherentDerivedCategory X)) ∧
      ∀ E : quasiCoherentDerivedCategory X, IsCompactObject.{u} E ↔
        RingedSpace.IsPerfect (X := X.toRingedSpace) E.obj :=
  FourierMukai.AlgebraicSpace.derivedQuasiCoherent_compactlyGenerated X

end LocallySmall

/-- **Example 2.2**, with supports, by
`FourierMukai.AlgebraicSpace.quasiCoherentSupported_compactlyGenerated`. -/
theorem example_2_2_supported [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
    (Z : Set X) (hZ : IsClosed Z) (hZc : _root_.IsCompact Zᶜ) :
    HasCoproducts.{u} (QuasiCoherentSupportedDerivedCategory X Z) ∧
      (∃ P : QuasiCoherentSupportedDerivedCategory X Z,
        perfectSupported X Z P ∧ IsCompactObject.{u} P ∧ IsZeroDetecting P ∧
          (ObjectProperty.singleton P).triangEnvelope =
            IsCompactObject.{u} (C := QuasiCoherentSupportedDerivedCategory X Z)) ∧
      ∀ E : QuasiCoherentSupportedDerivedCategory X Z,
        IsCompactObject.{u} E ↔ perfectSupported X Z E :=
  FourierMukai.AlgebraicSpace.quasiCoherentSupported_compactlyGenerated X Z hZ hZc

end Schemes

end GL26
