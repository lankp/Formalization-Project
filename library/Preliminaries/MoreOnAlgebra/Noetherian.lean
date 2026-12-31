/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/PseudoCoherentMap/Noetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Noetherian
public import Preliminaries.MoreOnAlgebra.RingTheory.PseudoCoherentMap.Defs

/-!
# Algebras of finite type over a Noetherian ring

An algebra of finite type over a Noetherian ring is pseudo-coherent.

## Main results

* `Algebra.PseudoCoherent.of_finiteType`: the statement above.

## References

* [Stacks Project, Tag 067I](https://stacks.math.columbia.edu/tag/067I)
-/

@[expose] public section

open CategoryTheory

namespace Algebra.PseudoCoherent

universe u

/-- An algebra of finite type over a Noetherian ring is pseudo-coherent. -/
@[stacks 067I, sga "6 III 1.3" "third example, affine"]
theorem of_finiteType
    (A : Type u) (B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [Algebra.FiniteType A B] :
    Algebra.PseudoCoherent A B := by
  let : HasDerivedCategory (ModuleCat.{u} B) := HasDerivedCategory.standard _
  exact Algebra.pseudoCoherent_iff_isModuleRelativelyPseudoCoherent.mpr
    ((PseudoCoherence.relativePseudoCoherent_iff_boundedAbove_finite_homology (R := A) (A := B)
      ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B)) 0 B).2.2.2
      inferInstance)

end Algebra.PseudoCoherent
