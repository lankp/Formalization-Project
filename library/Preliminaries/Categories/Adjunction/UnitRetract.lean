/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedAssociated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Retract

/-!
# The unit of an adjunction at a retract

## Main results

* `CategoryTheory.Adjunction.isIso_unit_app_of_retract`: if the unit is an isomorphism at $B$,
  then it is one at every retract of $B$.
-/

public section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {Lf : C ⥤ D} {Gf : D ⥤ C}

/-- If the unit of an adjunction is an isomorphism at $B$, then it is one at every retract
of $B$. -/
theorem isIso_unit_app_of_retract (adj : Lf ⊣ Gf) {A B : C} (ρ : Retract A B)
    [IsIso (adj.unit.app B)] : IsIso (adj.unit.app A) := by
  have h1 : adj.unit.app A ≫ (Lf ⋙ Gf).map ρ.i = ρ.i ≫ adj.unit.app B :=
    (adj.unit.naturality ρ.i).symm
  have h2 : ρ.r ≫ adj.unit.app A = adj.unit.app B ≫ (Lf ⋙ Gf).map ρ.r :=
    adj.unit.naturality ρ.r
  refine ⟨(Lf ⋙ Gf).map ρ.i ≫ inv (adj.unit.app B) ≫ ρ.r, ?_, ?_⟩
  · rw [← Category.assoc, h1, Category.assoc, IsIso.hom_inv_id_assoc]
    exact ρ.retract
  · rw [Category.assoc, Category.assoc, h2, IsIso.inv_hom_id_assoc, ← Functor.map_comp, ρ.retract,
      CategoryTheory.Functor.map_id]

end CategoryTheory.Adjunction

end
