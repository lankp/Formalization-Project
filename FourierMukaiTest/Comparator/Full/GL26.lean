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
import
    StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleHigherDirectImageRestriction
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
import FourierMukaiTest.Comparator.Full.GL26.AdjointKernels
import FourierMukaiTest.Comparator.Full.GL26.BaseChange
import FourierMukaiTest.Comparator.Full.GL26.BaseChangeMorphisms
import FourierMukaiTest.Comparator.Full.GL26.CompactGeneration
import FourierMukaiTest.Comparator.Full.GL26.DerivedReflexivity
import FourierMukaiTest.Comparator.Full.GL26.Duality
import FourierMukaiTest.Comparator.Full.GL26.EllipticFibrations
import FourierMukaiTest.Comparator.Full.GL26.EnhancedKernels
import FourierMukaiTest.Comparator.Full.GL26.Equivalences
import FourierMukaiTest.Comparator.Full.GL26.GenericFibre
import FourierMukaiTest.Comparator.Full.GL26.Introduction
import FourierMukaiTest.Comparator.Full.GL26.MorphismsOfAdjoints
import FourierMukaiTest.Comparator.Full.GL26.Openness
import FourierMukaiTest.Comparator.Full.GL26.Perfectness
import FourierMukaiTest.Comparator.Full.GL26.PreferredEquivalence
import FourierMukaiTest.Comparator.Full.GL26.Preliminaries
import FourierMukaiTest.Comparator.Full.GL26.PullbackPushforward
import FourierMukaiTest.Comparator.Full.GL26.RelativelyPerfect
import FourierMukaiTest.Comparator.Full.GL26.RelativelyQuasiPerfect

/-!
# The solution of the third-tier comparator for [GL26]

Each statement of `Preprints/Full/GL26.lean`, proved from the library's tagged theorem: the
solution module of `comparator/Full/GL26.json`.  The theorems are in the modules of the folder
`FourierMukaiTest/Comparator/Full/GL26/`, one per subject, which this module imports.
-/
