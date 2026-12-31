/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/F6Rank136/SmoothIsNodal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.RegularLocalRing
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import Preliminaries.MoreOnAlgebra.Fitting.Rank
public import Preliminaries.MoreOnAlgebra.Grothendieck.Determinant
public import Preliminaries.MoreOnAlgebra.Grothendieck.PerfectComplex
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import Preliminaries.SheavesOfModules.Differentials.Functoriality
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Surjective
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import SchemeTheory.MorphismsOfSchemes.FiberRank.ConstantStalkRank
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Smooth
public import SchemeTheory.MorphismsOfSchemes.Smooth.DifferentialsLocallyFree
public import SchemeTheory.MorphismsOfSchemes.Smooth.DifferentialsRank
public import SchemeTheory.MorphismsOfSchemes.SmoothMorphisms.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.FiberDimension
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleSectionsBaseChange
public import SchemeTheory.PropertiesOfSchemes.FiberRank.LocallyFree
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeTFAE
public import SchemeTheory.PropertiesOfSchemes.RegularStalk

/-!
# Relative differentials of a smooth family of curves

The sheaf of relative differentials of a morphism smooth of relative dimension one is finite
locally free of rank one.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isFiniteLocallyFreeOfRank_one_relativeDifferentials`: the statement
  above.

## References

* [Stacks Project, Tag 02G1](https://stacks.math.columbia.edu/tag/02G1)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The sheaf of relative differentials of a morphism smooth of relative dimension one is finite
locally free of rank one ([Stacks, Tag 02G1]): its rank at a point is the dimension of the fibre
there. -/
public theorem Scheme.Hom.isFiniteLocallyFreeOfRank_one_relativeDifferentials
    {X S : Scheme.{u}} (f : X ⟶ S) [SmoothOfRelativeDimension 1 f] :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (Scheme.Hom.relativeDifferentials f) 1 := by
  have _ : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hflf : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf)
      (Scheme.Hom.relativeDifferentials f) :=
    Scheme.Hom.isFiniteLocallyFree_relativeDifferentials f
  obtain ⟨hft, hfree, -⟩ :=
    ((Scheme.Modules.flat_finitePresentation_locallyFree_fiberRank_tfae
      (Scheme.Hom.relativeDifferentials f)).out 4 5 rfl rfl).mp hflf
  have _ := hft
  refine Scheme.Modules.isFiniteLocallyFreeOfRank_of_forall_fiberRank_eq _ 1 fun x ↦ ?_
  rw [Scheme.Modules.fiberRank_eq_finrank_stalk (Scheme.Hom.relativeDifferentials f) x (hfree x)]
  have hdim := finrank_stalk_relativeDifferentials_eq_fiberDimensionAt f x
  rw [fiberDimensionAt_eq_of_smoothOfRelativeDimension f 1 x] at hdim
  exact_mod_cast hdim

end AlgebraicGeometry

end
