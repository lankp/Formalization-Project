/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/UniversalHomeomorphism/Affine/ResidueField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Residue fields of affine schemes and of prime ideals

The residue field of `Spec R` at a point is the residue field of the prime ideal, and the map of
residue fields of `Spec.map f` is `Ideal.ResidueField.map` of the ring map.

## Main results

* `AlgebraicGeometry.specResidueFieldMap_bridge`: the two maps of residue fields agree.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The ideal of a point of `Spec R` is prime. -/
instance specPoint_asIdeal_isPrime (R : CommRingCat.{u}) (y : Spec R) :
    y.asIdeal.IsPrime :=
  y.isPrime

/-- Under the isomorphisms between the residue fields of a point and of its prime ideal, the map of
residue fields of `Spec.map f` is `Ideal.ResidueField.map`. -/
lemma specResidueFieldMap_bridge {R T : CommRingCat.{u}} (f : R ⟶ T) (z : Spec T) :
    ((Scheme.Spec.residueFieldIso R (Spec.map f z)).inv ≫
      (Spec.map f).residueFieldMap z ≫ (Scheme.Spec.residueFieldIso T z).hom).hom =
      Ideal.ResidueField.map (Spec.map f z).asIdeal z.asIdeal f.hom
        (by simpa only [Spec.map_apply] using PrimeSpectrum.comap_asIdeal f.hom z) := by
  apply Ideal.ResidueField.ringHom_ext
  ext r
  simp only [RingHom.comp_apply, Ideal.ResidueField.map_algebraMap]
  have H := (Spec.map f).SpecMap_residueFieldMap_fromSpecResidueField z
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField R (Spec.map f z),
    ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField T z] at H
  simp only [← Spec.map_comp, Category.assoc] at H
  have H' := Spec.map_injective H
  have H'' := congrArg
    (fun h : R ⟶ (Spec T).residueField z => h ≫ (Scheme.Spec.residueFieldIso T z).hom) H'
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at H''
  simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] using
    congrArg (fun h : R ⟶ CommRingCat.of z.asIdeal.ResidueField => h.hom r) H''

end AlgebraicGeometry

end
