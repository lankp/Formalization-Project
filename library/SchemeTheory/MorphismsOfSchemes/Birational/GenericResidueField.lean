/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Birational/GenericResidueField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The residue field at the generic point of an integral scheme

## Main definitions

* `AlgebraicGeometry.genericStalkResidueFieldIso`: the local ring of an integral scheme at the
  generic point is the residue field.

## Main results

* `AlgebraicGeometry.genericStalkMap_commutes_of_residueFieldIso`: an isomorphism over `S` of the
  residue fields at the generic points gives one of the local rings.

## References

* [Stacks Project, Tag 0552](https://stacks.math.columbia.edu/tag/0552)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The isomorphism of the local ring of an integral scheme at the generic point with the residue
field. -/
noncomputable def genericStalkResidueFieldIso (Z : Scheme.{u}) [IsIntegral Z] :
    Z.presheaf.stalk (genericPoint Z) ≅ Z.residueField (genericPoint Z) := by
  refine (RingEquiv.ofBijective (Z.residue (genericPoint Z)).hom ?_).toCommRingCatIso
  constructor
  · change Function.Injective (IsLocalRing.residue (Z.presheaf.stalk _))
    rw [RingHom.injective_iff_ker_eq_bot, IsLocalRing.ker_residue,
      IsLocalRing.maximalIdeal_eq_bot]
  · exact Z.residue_surjective _

/-- The isomorphism `genericStalkResidueFieldIso Z` is the residue map. -/
theorem genericStalkResidueFieldIso_hom (Z : Scheme.{u}) [IsIntegral Z] :
    (genericStalkResidueFieldIso Z).hom = Z.residue (genericPoint Z) := rfl

/-- The transport of a morphism `f` out of a residue field along `a = b` is the composite of `f`
with the isomorphism of the residue fields. -/
theorem cast_residueField_hom {S : Scheme.{u}} {a b : S} (h : a = b)
    {T : CommRingCat} (f : S.residueField a ⟶ T) :
    h ▸ f = eqToHom (congrArg (fun z ↦ S.residueField z) h.symm) ≫ f := by
  cases h
  simp

/-- For `b = a`, the residue maps at `a` and `b` agree up to the isomorphisms of the stalks and the
residue fields. -/
private theorem residue_comp_eqToHom {S : Scheme.{u}} {a b : S} (h : b = a) {T : CommRingCat}
    (f : S.residueField a ⟶ T) :
    S.residue b ≫ eqToHom (congrArg (fun z ↦ S.residueField z) h) ≫ f =
      eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) h) ≫ S.residue a ≫ f := by
  cases h
  simp

/-- Let `X` and `Y` be integral schemes over `S` whose generic points have the same image `s`, and
`e` an isomorphism over `κ(s)` of the residue fields at the generic points. The isomorphism of local
rings given by `e` is compatible with the maps from `𝒪_{S,s}`. -/
theorem genericStalkMap_commutes_of_residueFieldIso
    {S X Y : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsIntegral X] [IsIntegral Y]
    (h : sX (genericPoint X) = sY (genericPoint Y))
    (e : X.residueField (genericPoint X) ≅ Y.residueField (genericPoint Y))
    (he : h ▸ (sX.residueFieldMap (genericPoint X) ≫ e.hom) =
      sY.residueFieldMap (genericPoint Y)) :
    sY.stalkMap (genericPoint Y) ≫
        (genericStalkResidueFieldIso X ≪≫ e ≪≫ (genericStalkResidueFieldIso Y).symm).inv =
      eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) h.symm) ≫
        sX.stalkMap (genericPoint X) := by
  apply (cancel_mono (genericStalkResidueFieldIso X).hom).1
  simp only [Iso.trans_inv, Category.assoc]
  simp only [Iso.symm_inv, Iso.inv_hom_id]
  simp only [Category.comp_id, genericStalkResidueFieldIso_hom]
  rw [← Scheme.residue_residueFieldMap_assoc sY (genericPoint Y) e.inv,
    ← Scheme.residue_residueFieldMap sX (genericPoint X)]
  have he' : eqToHom (congrArg (fun z ↦ S.residueField z) h.symm) ≫
      (sX.residueFieldMap (genericPoint X) ≫ e.hom) =
      sY.residueFieldMap (genericPoint Y) := by
    simpa [cast_residueField_hom] using he
  calc
    _ = S.residue (sY (genericPoint Y)) ≫
          (eqToHom (congrArg (fun z ↦ S.residueField z) h.symm) ≫
            (sX.residueFieldMap (genericPoint X) ≫ e.hom)) ≫ e.inv := by rw [← he']
    _ = eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) h.symm) ≫
          S.residue (sX (genericPoint X)) ≫ sX.residueFieldMap (genericPoint X) := by
      simp only [Category.assoc]
      rw [residue_comp_eqToHom h.symm]
      simp

end AlgebraicGeometry
