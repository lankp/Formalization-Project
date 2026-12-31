/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/FibreResidueField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Residue fields and surjections on stalks

## Main results

* `AlgebraicGeometry.surjective_residueFieldMap_of_surjectiveOnStalks`: a morphism that is
  surjective on stalks, such as the inclusion of a fibre, is surjective on residue fields.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A morphism of schemes which is surjective on stalks induces a surjective map of residue
fields. -/
theorem surjective_residueFieldMap_of_surjectiveOnStalks {X Z : Scheme.{u}} (i : Z ⟶ X)
    [SurjectiveOnStalks i] (z : Z) : Function.Surjective (i.residueFieldMap z).hom := by
  have h := (Z.residue_surjective z).comp (i.stalkMap_surjective z)
  change Function.Surjective (i.stalkMap z ≫ Z.residue z).hom at h
  rw [← Scheme.residue_residueFieldMap i z] at h
  intro a
  obtain ⟨b, hb⟩ := h a
  exact ⟨(X.residue (i z)).hom b, hb⟩

end AlgebraicGeometry
