/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/IsIsoOfEqIsoHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Iso

/-!
# A morphism equal to the forward map of an isomorphism
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory

/-- A morphism equal to the forward map of an isomorphism is an isomorphism. -/
public theorem isIso_of_eq_iso_hom {C : Type*} [Category C] {X Y : C} {f : X ⟶ Y} (e : X ≅ Y)
    (h : f = e.hom) : IsIso f :=
  h ▸ e.isIso_hom

end CategoryTheory

end
