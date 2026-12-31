/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/PicardSpecField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Topology.Specialization.Lifting
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.RingTheory.Regular.Flat
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.LinearEquiv
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleBraidingSelf
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Depth
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import Preliminaries.SheavesOfModules.PicardScheme.PicardLocallyTrivial

/-!
# The Picard group of a one-point scheme is trivial

The Picard group of a scheme with exactly one point, in particular of the spectrum of a field, is
zero.

## Main results

* `DCAG.Picard.eq_zero_of_subsingleton`: the Picard group of a scheme with exactly one point is
  trivial.
* `DCAG.Picard.eq_zero_of_isField`: the Picard group of `Spec K` for a field `K` is trivial.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.Picard

/-- The Picard group of a scheme with exactly one point is trivial. -/
theorem eq_zero_of_subsingleton {Y : Scheme.{u}} [Subsingleton Y] [Nonempty Y] (N : ofScheme Y) :
    N = 0 := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨U, hyU, hU⟩ := exists_mem_schemePullbackClass_eq_zero N y
  have hUtop : U = ⊤ := by
    ext z
    simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    exact Subsingleton.elim y z ▸ hyU
  subst hUtop
  have h := congrArg (schemePullbackClass Y.topIso.inv) hU
  rwa [schemePullbackClass_comp, Scheme.toIso_inv_ι, schemePullbackClass_id,
    show schemePullbackClass Y.topIso.inv 0 = 0 from
      map_zero (schemePullbackClassHom _)] at h

/-- The Picard group of the spectrum of a field is trivial. -/
theorem eq_zero_of_isField (K : Type u) [Field K] (N : ofScheme (Spec (.of K))) : N = 0 := by
  have : Subsingleton (Spec (CommRingCat.of K)) := by
    change Subsingleton (PrimeSpectrum K); infer_instance
  have : Nonempty (Spec (CommRingCat.of K)) := by
    change Nonempty (PrimeSpectrum K); infer_instance
  exact eq_zero_of_subsingleton N

end DCAG.Picard
