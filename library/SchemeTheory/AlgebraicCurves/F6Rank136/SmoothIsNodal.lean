/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/F6Rank136/SmoothIsNodal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import Preliminaries.SheavesOfModules.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.Syntomic.FiberDimension
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import SchemeTheory.MorphismsOfSchemes.FiberRank.ConstantStalkRank
public import SchemeTheory.PropertiesOfSchemes.FiberRank.LocallyFree
public import Mathlib.Data.List.TFAE
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeTFAE
public import Preliminaries.MoreOnAlgebra.Fitting.Rank
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import Preliminaries.SheavesOfModules.LocallyFree
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Surjective
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import SchemeTheory.MorphismsOfSchemes.Smooth.DifferentialsLocallyFree
public import SchemeTheory.MorphismsOfSchemes.Smooth.DifferentialsRank
public import SchemeTheory.MorphismsOfSchemes.SmoothMorphisms.Basic
public import SchemeTheory.PicardSchemesOfCurves.SmoothCurveLocalDimension

/-!
# Smooth families of curves are at-worst-nodal

A morphism of schemes smooth of relative dimension one is at-worst-nodal of relative
dimension one: its relative singular subscheme is empty, so the nodal condition holds
vacuously.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isFiniteLocallyFreeOfRank_one_relativeDifferentials`: the sheaf
  of relative differentials of a morphism smooth of relative dimension one is finite locally
  free of rank one.

## Implementation notes

Being at-worst-nodal of relative dimension one is being syntomic of relative dimension one
together with unramifiedness over the base of the relative singular subscheme, the closed
subscheme cut out by the first Fitting ideal of the sheaf of relative differentials. Smoothness
gives syntomicity directly, and the fibre dimension of a morphism smooth of relative dimension
`n` is `n` at every point, which settles the first half.

For the second half the singular subscheme is in fact empty. The relative differentials of a
smooth morphism are finite locally free, hence of finite type with free stalks, so their fibre
rank at a point is the rank of the stalk there; that rank is the local dimension of the fibre,
namely one. A finite locally free sheaf of constant fibre rank one is finite locally free of
rank one, and the Fitting-ideal characterization of constant rank then makes the first Fitting
ideal the unit ideal, whose closed subscheme has no points. Unramifiedness over the base is
vacuous on an empty source.

## References

* [Stacks Project, Tag 0CD7](https://stacks.math.columbia.edu/tag/0CD7)
* [Stacks Project, Tag 0C5A](https://stacks.math.columbia.edu/tag/0C5A)
* [Stacks Project, Tag 02G1](https://stacks.math.columbia.edu/tag/02G1)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 02G1.** The sheaf of relative differentials of a morphism smooth of
relative dimension one is finite locally free of rank one: it is finite locally free, and the
rank of its stalk at any point is the local dimension of the fibre there, namely one. -/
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
  refine Scheme.Modules.isFiniteLocallyFreeOfRank_of_forall_fiberRank_eq _ 1 fun x => ?_
  rw [Scheme.Modules.fiberRank_eq_finrank_stalk (Scheme.Hom.relativeDifferentials f) x (hfree x)]
  have hdim := finrank_stalk_relativeDifferentials_eq_fiberDimensionAt f x
  rw [fiberDimensionAt_eq_of_smoothOfRelativeDimension f 1 x] at hdim
  exact_mod_cast hdim

end AlgebraicGeometry

end
