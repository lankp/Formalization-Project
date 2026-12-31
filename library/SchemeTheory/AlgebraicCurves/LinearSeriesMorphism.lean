/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/LinearSeriesMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.AlgebraicCurves.LinearSeries
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.NoetherianCoherent
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.PinnedTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Ratio
public import SchemeTheory.Divisors.AssociatedPointPrime.Basic
public import SchemeTheory.Divisors.InvertibleSheafGeneral
public import SchemeTheory.Divisors.Meromorphic.TorsionFree
public import SchemeTheory.Divisors.Reflexive.DoubleDual
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import SchemeTheory.Divisors.Reflexive.HullExtension
public import SchemeTheory.Divisors.Reflexive.HullExtensionUniqueness
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.RegularSectionAssociatedPoints
public import SchemeTheory.Divisors.TorsionFree.Submodule
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.AffineSubsheaf.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Affine
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.PropertiesOfSchemes.FiberRank.LocallyFree
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.Varieties.CurveEulerBridge.Basic
public import SchemeTheory.Varieties.EulerCharAdditivity.Basic
public import SchemeTheory.Varieties.FiberRank.GenericPoint

/-!
# Degree-zero cohomology and global sections

For a module `ℱ` on a scheme `X` over a field `k`, the bijection between `H⁰(X, ℱ)` and the global
sections of `ℱ` maps zero to zero.

## Main results

* `AlgebraicGeometry.cohomologyOverFieldZeroEquivSections_zero`: the statement above.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The bijection between `H⁰(X, ℱ)` and the global sections of `ℱ` maps `0` to `0`. -/
theorem cohomologyOverFieldZeroEquivSections_zero (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (F : X.Modules) :
    cohomologyOverFieldZeroEquivSections k f F 0 = 0 := by
  have h := cohomologyOverFieldZeroEquivSections_cohomologyOverFieldMap k f (0 : F ⟶ F)
    (0 : cohomologyOverField k f F 0)
  rw [map_zero, Scheme.Modules.Hom.zero_app] at h
  exact h

end AlgebraicGeometry

end
