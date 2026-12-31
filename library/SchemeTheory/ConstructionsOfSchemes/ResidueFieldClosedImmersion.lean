/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResidueFieldClosedImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# A closed immersion is an isomorphism on residue fields

## Main results

* `AlgebraicGeometry.residueFieldMap_isIso_of_isClosedImmersion`: the map of residue fields of a
  closed immersion is an isomorphism.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The map of residue fields of a closed immersion at a point is an isomorphism. -/
public theorem residueFieldMap_isIso_of_isClosedImmersion {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsClosedImmersion f] (x : X) : IsIso (f.residueFieldMap x) :=
  (ConcreteCategory.isIso_iff_bijective (f.residueFieldMap x)).2 ⟨RingHom.injective _, by
    intro z
    obtain ⟨b, hb⟩ := IsLocalRing.residue_surjective z
    obtain ⟨a, ha⟩ := f.stalkMap_surjective x b
    refine ⟨IsLocalRing.residue _ a, ?_⟩
    change IsLocalRing.ResidueField.map (f.stalkMap x).hom
      (IsLocalRing.residue _ a) = _
    rw [IsLocalRing.ResidueField.map_residue, ha, hb]⟩

end AlgebraicGeometry

end
