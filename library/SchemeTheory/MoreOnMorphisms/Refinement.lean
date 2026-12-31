/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/Refinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood

/-!
# Morphisms of étale neighbourhoods and residue fields

## Main results

* `AlgebraicGeometry.fromSpecResidueField_comp_eq`: two morphisms of étale neighbourhoods with the
  same map of residue fields agree on the spectrum of the residue field.

## References

* [Stacks Project, Tag 057A](057A)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

section Equalizer

variable {S : Scheme.{u}} {s : S} {U V : EtaleNeighborhood S s}

/-- For `f : X ⟶ Y` with `f x = y`, the map `κ(y) ⟶ κ(x)` is compatible with the morphisms from the
spectra of the residue fields. -/
lemma specMap_residueFieldCongr_inv_residueFieldMap {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X} {y : Y}
    (h : f x = y) :
    Spec.map ((Y.residueFieldCongr h).inv ≫ f.residueFieldMap x) ≫ Y.fromSpecResidueField y =
      X.fromSpecResidueField x ≫ f := by
  rw [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_inv,
    Scheme.residueFieldCongr_fromSpecResidueField,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]

/-- Two morphisms `U ⟶ V` of étale neighbourhoods with the same map of residue fields agree on the
spectrum of the residue field at the distinguished point. -/
theorem fromSpecResidueField_comp_eq (f g : U ⟶ V)
    (hκ : (V.scheme.residueFieldCongr f.map_point).inv ≫
        f.hom.residueFieldMap U.point =
      (V.scheme.residueFieldCongr g.map_point).inv ≫
        g.hom.residueFieldMap U.point) :
    U.scheme.fromSpecResidueField U.point ≫ f.hom =
      U.scheme.fromSpecResidueField U.point ≫ g.hom := by
  rw [← specMap_residueFieldCongr_inv_residueFieldMap f.hom f.map_point, hκ,
    specMap_residueFieldCongr_inv_residueFieldMap]

end Equalizer

end AlgebraicGeometry
