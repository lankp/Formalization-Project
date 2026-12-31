/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/IntervalDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; docstrings.
-/
module

public import Preliminaries.ModulesOnSites.QcohRestrictEquiv.IsoLocality

/-!
# A module that is locally zero is zero

## Main results

* `DCAG.SheafOfModules.isZero_of_coversTop`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe t u v w

/-- Let the objects `V i` cover the final object. A module `M` with `M|_{V i} = 0` for all `i` is
zero. -/
theorem DCAG.SheafOfModules.isZero_of_coversTop {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}} {ι : Type t} {V : ι → C}
    (hV : J.CoversTop V) (M : _root_.SheafOfModules.{w} R) (h : ∀ i, IsZero (M.over (V i))) :
    IsZero M := by
  have : IsIso (0 : M ⟶ M) :=
    DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_of_isIso_over hV _ fun i ↦ by
      rw [show (0 : M ⟶ M).over (V i) = 𝟙 _ from (h i).eq_of_src _ _]
      infer_instance
  rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : M ⟶ M), zero_comp]

end
