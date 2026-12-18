/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/

import FourierMukai
import FourierMukai.AlgebraicSpace.Affine.Basic
import FourierMukai.AlgebraicSpace.Basic
import FourierMukai.AlgebraicSpace.Categories
import FourierMukai.AlgebraicSpace.Defs
import FourierMukai.AlgebraicSpace.Functors
import FourierMukai.AlgebraicSpace.NonVacuity
import FourierMukai.AlgebraicSpace.Points.ClosedPoints
import FourierMukai.AlgebraicSpace.Points.DerivedFibreTensor
import FourierMukai.AlgebraicSpace.Points.DerivedNakayama
import FourierMukai.AlgebraicSpace.Points.Residual
import FourierMukai.AlgebraicSpace.Smooth
import FourierMukai.AlgebraicSpace.Supported.NeemanAbstract
import FourierMukai.BaseChange.Adjoints.BetaCube
import FourierMukai.BaseChange.Adjoints.BetaIso
import FourierMukai.BaseChange.Adjoints.InternalHomBaseChange
import FourierMukai.BaseChange.Adjoints.MonoidalMate
import FourierMukai.BaseChange.Inputs
import FourierMukai.BaseChange.PullPush
import FourierMukai.BaseChange.TorIndependence
import FourierMukai.CategoricalPreliminaries.CellApproximationDischarge
import FourierMukai.CategoricalPreliminaries.Discharge
import FourierMukai.CategoricalPreliminaries.StacksBridges
import FourierMukai.Equivalence.Ascent
import FourierMukai.Equivalence.Generation
import FourierMukai.Examples.EllipticFibration.ConeKernel
import FourierMukai.Examples.EllipticFibration.CounitComparison
import FourierMukai.Examples.EllipticFibration.DerivedSplitting
import FourierMukai.Examples.EllipticFibration.EvaluationOfAdjunction
import FourierMukai.Examples.EllipticFibration.Fibration
import FourierMukai.Examples.EllipticFibration.FibreField
import FourierMukai.Examples.EllipticFibration.FibreGorenstein
import FourierMukai.Examples.EllipticFibration.FibreScheme
import FourierMukai.Examples.EllipticFibration.Inputs
import FourierMukai.Examples.EllipticFibration.RepresentativeExtension
import FourierMukai.Examples.EllipticFibration.TwistRestriction
import FourierMukai.ForStacks.Algebra.Module.IPowerTorsion
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.DerivedPushforward.QuasicoherentWeakSerre
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.Smooth
import FourierMukai.ForStacks.RingTheory.Dualizing.DerivedLocalization
import FourierMukai.ForStacks.RingTheory.Dualizing.DerivedTorsion
import FourierMukai.IntegralTransform.Basic
import FourierMukai.IntegralTransform.Transport
import FourierMukai.Invariance.Intrinsic
import FourierMukai.Mates.CommShiftTwoRestriction
import FourierMukai.Mates.MateRestrict
import FourierMukai.Mates.MonoidalRestrict
import FourierMukai.Mates.ShiftLemmas
import FourierMukai.Mates.ShiftRestrict
import FourierMukai.Mates.SplitUnit
import FourierMukai.Openness.Restriction
import FourierMukai.PreferredEquivalence.CompactTStructure
import FourierMukai.PreferredEquivalence.Gluing
import FourierMukai.PreferredEquivalence.GluingStandard
import FourierMukai.RelativelyPerfect.Basic
import FourierMukai.RelativelyQuasiPerfect.BidualityPush
import FourierMukai.RelativelyQuasiPerfect.TensorComparison
import FourierMukai.Scheme.AffineKoszulGenerator
import FourierMukai.Scheme.AffineSupportedAisle
import FourierMukai.Scheme.AffineSupportedBaseM1
import FourierMukai.Scheme.AffineSupportedTStructure
import FourierMukai.Scheme.ClosedSupportNeeman
import FourierMukai.Scheme.FiniteKoszulM1
import FourierMukai.Scheme.IdealNeemanM1
import FourierMukai.Scheme.KoszulFiniteInputs
import FourierMukai.Scheme.NeemanAffineSupport
import FourierMukai.Scheme.NeemanFiniteSupportM4
import FourierMukai.Scheme.OpenClosedCompletion
import FourierMukai.Scheme.PerfectPowerTorsionM1
import FourierMukai.Scheme.PrincipalH0CoverM1
import FourierMukai.Scheme.PrincipalKoszulM4
import FourierMukai.Scheme.PrincipalNeemanM1
import FourierMukai.Scheme.RegularCompact
import FourierMukai.Scheme.SupportedCoproductM1
import FourierMukai.Statements
import FourierMukai.Statements.Inputs
import FourierMukai.Statements.Main
import FourierMukai.Statements.NonVacuity
import FourierMukai.Statements.Notions
import FourierMukai.WeakApproximability.Affine.ModuleDerivedCategory
import FourierMukai.WeakApproximability.Affine.ModuleWeakApproximability
import FourierMukai.WeakApproximability.Affine.StandardAisleGeneration
import FourierMukai.WeakApproximability.Affine.StandardApproximation

/-!
# FourierMukaiSpaces

The modules of `FourierMukai/` on AxiomMath's algebraic spaces and their derived categories.
They import about 6 700 AxiomMath modules; an AxiomMath theorem outside those modules is a
hypothesis of the module that uses it (a `…Input`), proved by the corresponding `…Discharge`
module of `FourierMukaiFull`.
-/
