/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Birational/GenericResidueField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.ResidueField
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericPointMap
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericStalkCriterion

/-!
# Birational schemes over a base and their generic residue fields

Let `X` and `Y` be integral schemes over a base `S`. If `X` and `Y` are birational over `S`,
then their generic points have the same image in `S` and their residue fields at the generic
points are isomorphic over the residue field of that common image. This is the implication
(1) ⇒ (3) of Stacks Tag 0552.

## Main results

* `AlgebraicGeometry.exists_genericStalkIso_of_residueFieldIso`: such an isomorphism of generic
  residue fields comes from an isomorphism of the local rings at the generic points over `S`.

## References

* [Stacks Project, Tag 0552](https://stacks.math.columbia.edu/tag/0552)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The residue map of an integral scheme at its generic point, as an isomorphism from the local
ring there to the residue field. -/
public noncomputable def genericStalkResidueFieldIso (Z : Scheme.{u}) [IsIntegral Z] :
    Z.presheaf.stalk (genericPoint Z) ≅ Z.residueField (genericPoint Z) := by
  refine (RingEquiv.ofBijective (Z.residue (genericPoint Z)).hom ?_).toCommRingCatIso
  constructor
  · change Function.Injective (IsLocalRing.residue (Z.presheaf.stalk _))
    rw [RingHom.injective_iff_ker_eq_bot, IsLocalRing.ker_residue,
      IsLocalRing.maximalIdeal_eq_bot]
  · exact Z.residue_surjective _

/-- The isomorphism `genericStalkResidueFieldIso Z` is the residue map at the generic point. -/
public theorem genericStalkResidueFieldIso_hom (Z : Scheme.{u}) [IsIntegral Z] :
    (genericStalkResidueFieldIso Z).hom = Z.residue (genericPoint Z) := rfl

/-- Transporting a morphism out of the residue field at `a` along `h : a = b` is precomposition
with the identification of the residue fields at `b` and at `a` induced by `h`. -/
public theorem cast_residueField_hom {S : Scheme.{u}} {a b : S} (h : a = b)
    {T : CommRingCat} (f : S.residueField a ⟶ T) :
    h ▸ f = eqToHom (congrArg (fun z => S.residueField z) h.symm) ≫ f := by
  cases h
  simp

/-- Along `h : b = a`, the residue map at `b` followed by the identification of residue fields
is the identification of stalks followed by the residue map at `a`. -/
private theorem residue_comp_eqToHom {S : Scheme.{u}} {a b : S} (h : b = a) {T : CommRingCat}
    (f : S.residueField a ⟶ T) :
    S.residue b ≫ eqToHom (congrArg (fun z => S.residueField z) h) ≫ f =
      eqToHom (congrArg (fun z => S.presheaf.stalk z) h) ≫ S.residue a ≫ f := by
  cases h
  simp

/-- Let `e` be an isomorphism of the residue fields at the generic points of integral schemes over
`S`, compatible with the maps from the residue field of `S` at the common image. Then the inverse
of the induced isomorphism of the local rings at the generic points is compatible with the stalk
maps from `S`. -/
public theorem genericStalkMap_commutes_of_residueFieldIso
    {S X Y : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsIntegral X] [IsIntegral Y]
    (h : sX (genericPoint X) = sY (genericPoint Y))
    (e : X.residueField (genericPoint X) ≅ Y.residueField (genericPoint Y))
    (he : h ▸ (sX.residueFieldMap (genericPoint X) ≫ e.hom) =
      sY.residueFieldMap (genericPoint Y)) :
    sY.stalkMap (genericPoint Y) ≫
        (genericStalkResidueFieldIso X ≪≫ e ≪≫ (genericStalkResidueFieldIso Y).symm).inv =
      eqToHom (congrArg (fun z => S.presheaf.stalk z) h.symm) ≫
        sX.stalkMap (genericPoint X) := by
  apply (cancel_mono (genericStalkResidueFieldIso X).hom).1
  simp only [Iso.trans_inv, Category.assoc]
  simp only [Iso.symm_inv, Iso.inv_hom_id]
  simp only [Category.comp_id, genericStalkResidueFieldIso_hom]
  rw [← Scheme.residue_residueFieldMap_assoc sY (genericPoint Y) e.inv,
    ← Scheme.residue_residueFieldMap sX (genericPoint X)]
  have he' : eqToHom (congrArg (fun z => S.residueField z) h.symm) ≫
      (sX.residueFieldMap (genericPoint X) ≫ e.hom) =
      sY.residueFieldMap (genericPoint Y) := by
    simpa [cast_residueField_hom] using he
  calc
    _ = S.residue (sY (genericPoint Y)) ≫
          (eqToHom (congrArg (fun z => S.residueField z) h.symm) ≫
            (sX.residueFieldMap (genericPoint X) ≫ e.hom)) ≫ e.inv := by rw [← he']
    _ = eqToHom (congrArg (fun z => S.presheaf.stalk z) h.symm) ≫
          S.residue (sX (genericPoint X)) ≫ sX.residueFieldMap (genericPoint X) := by
      simp only [Category.assoc]
      rw [residue_comp_eqToHom h.symm]
      simp

private alias transport_comp_hom_of_comp_inv := transport_comp_of_inv

/-- For integral schemes over a base, an isomorphism of the residue fields at the generic points
over the base is induced by an isomorphism of the local rings there over the base. -/
public theorem exists_genericStalkIso_of_residueFieldIso
    {S X Y : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsIntegral X] [IsIntegral Y]
    (h : sX (genericPoint X) = sY (genericPoint Y))
    (e : X.residueField (genericPoint X) ≅ Y.residueField (genericPoint Y))
    (he : h ▸ (sX.residueFieldMap (genericPoint X) ≫ e.hom) =
      sY.residueFieldMap (genericPoint Y)) :
    ∃ e' : X.presheaf.stalk (genericPoint X) ≅ Y.presheaf.stalk (genericPoint Y),
      h ▸ (sX.stalkMap (genericPoint X) ≫ e'.hom) = sY.stalkMap (genericPoint Y) :=
  ⟨genericStalkResidueFieldIso X ≪≫ e ≪≫ (genericStalkResidueFieldIso Y).symm,
    transport_comp_hom_of_comp_inv (fun z ↦ S.presheaf.stalk z) h
      (sX.stalkMap (genericPoint X)) _ (sY.stalkMap (genericPoint Y))
      (genericStalkMap_commutes_of_residueFieldIso sX sY h e he)⟩

end AlgebraicGeometry

end
