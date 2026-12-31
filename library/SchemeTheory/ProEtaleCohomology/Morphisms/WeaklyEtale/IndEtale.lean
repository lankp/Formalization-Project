/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/WeaklyEtale/IndEtale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Preliminaries.CommutativeAlgebra.Etale.IndEtaleUniverse
public import Preliminaries.CommutativeAlgebra.Flat.TowerLTensor
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat

/-!
# Ind-étale algebras are weakly étale

## Main results

* `Algebra.weaklyEtale_of_ind_etale`: a filtered colimit of étale algebras is weakly étale.

## References

* [Stacks Project, Tag 097N](https://stacks.math.columbia.edu/tag/097N)
-/

@[expose] public section

universe u v

namespace Algebra

/-- An algebra that is a filtered colimit of étale algebras is weakly étale.  The rings may lie in
different universes. -/
@[stacks 097N]
theorem weaklyEtale_of_ind_etale {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] (h : DCAG.IndEtale A B) : Algebra.WeaklyEtale A B := by
  let : Algebra (ULift.{v} A) (ULift.{u} B) := ULift.algebra' A (ULift.{u} B)
  obtain ⟨J, _, _, pres, hp⟩ := DCAG.indEtale_iff.mp
    (DCAG.indEtale_of_equiv ULift.ringEquiv.symm ULift.ringEquiv.symm (fun _ ↦ rfl) h)
  refine Algebra.WeaklyEtale.ulift_iff.mp
    ((Algebra.weaklyEtale_of_isLocalization_etale_filteredColimit.{max u v, max u v, max u v}
      (ULift.{v} A)).2.2 J pres.diag pres.cocone pres.isColimit fun j ↦ ?_)
  have : Algebra.Etale (ULift.{v} A) (pres.diag.obj j) := hp j
  infer_instance

end Algebra
