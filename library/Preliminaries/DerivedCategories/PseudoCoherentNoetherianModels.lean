/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/PseudoCoherentNoetherianModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Perfect.CompactObjectAnyModel
public import Preliminaries.MoreOnAlgebra.Perfect.Regular
public import Preliminaries.DerivedCategories.PseudoCoherentNakayamaModels
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonHomology
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pseudo-coherent complexes over a Noetherian ring

Let `R` be a Noetherian ring. The derived category `D(R)` is an arbitrary localization of the
category of complexes.

## Main results

* `DCAG.PseudoCoherence.isPseudoCoherentIn_iff_boundedAbove_finite_homology`: an object of `D(R)` is
  pseudo-coherent if and only if it is bounded above with finite cohomology modules.

## References

* [Stacks Project, Tag 066E](https://stacks.math.columbia.edu/tag/066E)
* [Stacks Project, Tag 064T](https://stacks.math.columbia.edu/tag/064T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w'

namespace DCAG.PseudoCoherence

open DCAG.DerivedModel

/-- Over a Noetherian ring `R`, an object of `D(R)` is pseudo-coherent if and only if it is bounded
above and its cohomology modules are finite. -/
@[sga "6 I 5.0" "more general"]
theorem isPseudoCoherentIn_iff_boundedAbove_finite_homology {R : Type u} [Ring R]
    [IsNoetherianRing R] [Small.{v} R] [h : HasDerivedCategory.{w'} (ModuleCat.{v} R)]
    (K : DerivedCategory (ModuleCat.{v} R)) :
    IsPseudoCoherentIn K ↔
      (∃ b : ℤ, ∀ i : ℤ, b < i →
        IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K)) ∧
      ∀ i : ℤ, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K) := by
  let e := fun i : ℤ ↦ (modelEquivCompHomologyFunctorIso h
    (HasDerivedCategory.standard (ModuleCat.{v} R)) i).app K
  refine (isPseudoCoherentIn_iff_isPseudoCoherent K (HasDerivedCategory.standard _)).trans
    ((pseudoCoherent_iff_boundedAbove_finite_homology
      ((Perfect.derivedEquivalence h (HasDerivedCategory.standard (ModuleCat.{v} R))).functor.obj K)
          0
      PUnit.{v + 1}).2.1.trans ?_)
  exact and_congr (exists_congr fun b ↦ forall₂_congr fun i _ ↦ (e i).isZero_iff)
    (forall_congr' fun i ↦ Module.Finite.equiv_iff (e i).toLinearEquiv)

/-- Over a Noetherian ring `R`, an object of `D(R)` that is bounded above and has finite cohomology
modules is pseudo-coherent. -/
@[sga "6 I 5.0" "more general"]
theorem isPseudoCoherentIn_of_boundedAbove_finite_homology {R : Type u} [Ring R]
    [IsNoetherianRing R] [Small.{v} R] [HasDerivedCategory.{w'} (ModuleCat.{v} R)]
    (K : DerivedCategory (ModuleCat.{v} R))
    (hb : ∃ b : ℤ, ∀ i : ℤ, b < i →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K))
    (hf : ∀ i : ℤ, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K)) :
    IsPseudoCoherentIn K :=
  (isPseudoCoherentIn_iff_boundedAbove_finite_homology K).2 ⟨hb, hf⟩

end DCAG.PseudoCoherence
