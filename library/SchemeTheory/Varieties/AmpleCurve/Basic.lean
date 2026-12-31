/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleCurve/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.Topology.Separation.IsolatedPoint
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.Categories.Pullback
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Curve.Degree
public import SchemeTheory.Varieties.EulerCharIso.Basic

/-!
# Ampleness and degree on a proper curve

A proper curve over a field is not affine, and its structure sheaf has degree zero.

## Main results

* `AlgebraicGeometry.isAffine_of_isAffineOpen_top`: a scheme whose top open is affine is affine.
* `AlgebraicGeometry.topologicalKrullDim_eq_zero_of_isAffine`: an affine variety that is proper over
  a field has dimension zero.
* `AlgebraicGeometry.not_isAffine_of_isCurve`: a proper curve over a field is not affine.
* `AlgebraicGeometry.IsAffineOpen.ne_top_of_isCurve`: an affine open of a proper curve is a proper
  subset.
* `AlgebraicGeometry.invertibleCurveDegree_unit_eq_zero`: the structure sheaf has degree zero.

## References

* [Stacks Project, Tag 0B5X](https://stacks.math.columbia.edu/tag/0B5X)
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A scheme whose top open is affine is affine. -/
theorem isAffine_of_isAffineOpen_top (X : Scheme.{u})
    (h : IsAffineOpen (⊤ : X.Opens)) : IsAffine X :=
  have : IsAffine ↑(⊤ : X.Opens) := h
  IsAffine.of_isIso X.topIso.inv

/-- An affine open of a scheme that is not affine is a proper subset. -/
theorem IsAffineOpen.ne_top_of_not_isAffine {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (hX : ¬ IsAffine X) : U ≠ ⊤ :=
  fun h ↦ hX (isAffine_of_isAffineOpen_top X (h ▸ hU))

/-- An affine variety that is proper over a field has dimension zero. -/
theorem topologicalKrullDim_eq_zero_of_isAffine (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] [IsVariety k f] [IsAffine X] :
    topologicalKrullDim X = 0 := by
  rw [IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso X.isoSpec).isHomeomorph]
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, ⊤)).trans
    (ringKrullDim_eq_zero_of_isField (isField_of_universallyClosed k f))

/-- A proper curve over a field is not affine. -/
theorem not_isAffine_of_isCurve (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] [IsCurve k f] : ¬ IsAffine X := by
  intro hX
  simpa [IsCurve.topologicalKrullDim_eq_one f] using topologicalKrullDim_eq_zero_of_isAffine k f

/-- An affine open of a proper curve over a field is a proper subset. -/
theorem IsAffineOpen.ne_top_of_isCurve (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] [IsCurve k f] {U : X.Opens}
    (hU : IsAffineOpen U) : U ≠ ⊤ :=
  hU.ne_top_of_not_isAffine (not_isAffine_of_isCurve k f)

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

/-- The structure sheaf is an invertible module. -/
local instance : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
    (SheafOfModules.unit X.ringCatSheaf) :=
  Scheme.Modules.isInvertible_unit X

/-- The structure sheaf of a proper scheme of dimension at most one over a field has degree
zero. -/
theorem invertibleCurveDegree_unit_eq_zero (hdim : topologicalKrullDim X ≤ 1) :
    invertibleCurveDegree k f hdim (SheafOfModules.unit X.ringCatSheaf) = 0 :=
  sub_self _

end AlgebraicGeometry

end
