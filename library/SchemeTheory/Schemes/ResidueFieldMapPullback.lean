/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/ResidueFieldMapPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.Schemes.BaseChange.Points
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec

/-!
# Base change of a morphism that is an isomorphism on a residue field

## Main results

* `AlgebraicGeometry.pullback_snd_residueFieldMap_isIso`: let `z` be a point of `X ×[Y] Y'`. If `X ⟶
  Y` induces an isomorphism of residue fields at the image of `z` in `X`, then `X ×[Y] Y' ⟶ Y'`
  induces an isomorphism of residue fields at `z`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- If `f : X ⟶ Y` induces an isomorphism of residue fields at the image of `z : X ×[Y] Y'` in `X`,
then the projection to `Y'` induces an isomorphism of residue fields at `z`. -/
lemma pullback_snd_residueFieldMap_isIso
    {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (z : (pullback f g : Scheme).carrier)
    (hfx : IsIso (f.residueFieldMap (pullback.fst f g z))) :
    IsIso ((pullback.snd f g).residueFieldMap z) := by
  let T : Scheme.Pullback.Triplet f g := .ofPoint z
  let p := Scheme.Pullback.SpecOfPoint z
  let q := T.SpecTensorTo
  have : IsIso (f.residueFieldMap T.x) := hfx
  have : IsIso T.tensorInr := pushout_inr_iso_of_left_iso
    ((Y.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x)
    ((Y.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y)
  let _ : Field T.tensor :=
    (MulEquiv.isField (Field.toIsField (Y'.residueField T.y))
      (asIso T.tensorInr).symm.commRingCatIsoToRingEquiv.toMulEquiv).toField
  have := Scheme.Pullback.isIso_residueFieldMap_specTensorTo_comp_residueFieldIso T p
  have : IsIso (q.residueFieldMap p) :=
    IsIso.of_isIso_comp_right _ (Scheme.Spec.residueFieldIso T.tensor p).hom
  have h₁ := isIso_residueFieldMap_fromSpecResidueField Y' T.y (Spec.map T.tensorInr p)
  have h : IsIso ((pullback.snd f g).residueFieldMap (q p) ≫ q.residueFieldMap p) := by
    rw [← Scheme.residueFieldMap_comp, Scheme.Hom.residueFieldMap_congr T.specTensorTo_snd p,
      Scheme.residueFieldMap_comp]
    have h₂ : IsIso ((Spec.map T.tensorInr).residueFieldMap p) := inferInstance
    exact IsIso.comp_isIso' (Y'.residueFieldCongr _).isIso_hom (IsIso.comp_isIso' h₁ h₂)
  rw [← Scheme.Pullback.SpecTensorTo_SpecOfPoint z]
  exact IsIso.of_isIso_comp_right _ (q.residueFieldMap p)

end AlgebraicGeometry
