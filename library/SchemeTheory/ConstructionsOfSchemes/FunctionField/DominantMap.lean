/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FunctionField/DominantMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Composition
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.ResidueField
public import SchemeTheory.Varieties.Varieties.FunctionFieldEquivalence.Basic

/-!
# The extension of function fields of a dominant morphism

A dominant morphism `f : X ⟶ Y` of integral schemes sends the generic point to the generic point.
Its stalk map there is a homomorphism from the function field of `Y` to the function field of `X`.
It agrees with the map of residue fields at the generic point.

## Main definitions

* `AlgebraicGeometry.genericResidueEquiv`: the function field of an integral scheme is the residue
  field at its generic point.
* `AlgebraicGeometry.genericResidueEquivOfDominant`: the function field of `Y` is the residue field
  at the image of the generic point of `X`.
* `AlgebraicGeometry.functionFieldMap`: the homomorphism of function fields of a dominant morphism.

## Main results

* `AlgebraicGeometry.residueFieldMap_comp_genericResidueEquivOfDominant`: it agrees with the map of
  residue fields.
* `AlgebraicGeometry.functionFieldMap_fromSpecStalk`: it is compatible with the morphisms from the
  spectra of the generic stalks.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- If the stalk at `x` is a field, the residue map is an isomorphism onto the residue field. -/
def stalkResidueEquiv (X : Scheme.{u}) (x : X) (hfield : IsField (X.presheaf.stalk x)) :
    X.presheaf.stalk x ≃+* X.residueField x :=
  let _ : Field (X.presheaf.stalk x) := hfield.toField
  .ofBijective (X.residue x).hom ⟨(X.residue x).hom.injective, X.residue_surjective x⟩

/-- The ring homomorphism of `stalkResidueEquiv` is the residue map. -/
theorem stalkResidueEquiv_toRingHom (X : Scheme.{u}) (x : X)
    (hfield : IsField (X.presheaf.stalk x)) :
    (stalkResidueEquiv X x hfield).toRingHom = (X.residue x).hom := rfl

/-- The ring homomorphism of the ring equivalence of an isomorphism `e` in `CommRingCat` is
`e.hom`. -/
theorem commRingCatIsoToRingEquiv_toRingHom {R S : CommRingCat.{u}} (e : R ≅ S) :
    e.commRingCatIsoToRingEquiv.toRingHom = e.hom.hom := rfl

/-- The isomorphism from the function field of an integral scheme to the residue field at its
generic point. -/
def genericResidueEquiv (X : Scheme.{u}) [IsIntegral X] :
    X.functionField ≃+* X.residueField (genericPoint X) :=
  stalkResidueEquiv X (genericPoint X) (Field.toIsField _)

/-- For a dominant morphism `f : X ⟶ Y` of integral schemes, the stalk of `Y` at the image of the
generic point of `X` is a field. -/
theorem isField_stalk_map_genericPoint {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsDominant f] :
    IsField (Y.presheaf.stalk (f (genericPoint X))) := by
  rw [map_genericPoint_of_isDominant f]
  exact Field.toIsField _

/-- For a dominant morphism `f : X ⟶ Y` of integral schemes, the isomorphism from the function field
of `Y` to the residue field of `Y` at the image of the generic point of `X`. -/
def genericResidueEquivOfDominant {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsDominant f] :
    Y.functionField ≃+* Y.residueField (f (genericPoint X)) :=
  (Y.presheaf.stalkCongr
        (Inseparable.of_eq (map_genericPoint_of_isDominant f).symm)).commRingCatIsoToRingEquiv.trans
    (stalkResidueEquiv Y (f (genericPoint X)) (isField_stalk_map_genericPoint f))

/-- The homomorphism from the function field of `Y` to that of `X` given by a dominant morphism
`f : X ⟶ Y` of integral schemes: the stalk map at the generic point. -/
def functionFieldMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [IsDominant f] : Y.functionField →+* X.functionField :=
  ((Y.presheaf.stalkCongr (Inseparable.of_eq (map_genericPoint_of_isDominant f).symm)).hom ≫
    f.stalkMap (genericPoint X)).hom

/-- The homomorphism of function fields of a dominant morphism agrees with the map of residue fields
at the generic point. -/
theorem residueFieldMap_comp_genericResidueEquivOfDominant {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsDominant f] :
    (f.residueFieldMap (genericPoint X)).hom.comp
        (genericResidueEquivOfDominant f).toRingHom =
      (genericResidueEquiv X).toRingHom.comp (functionFieldMap f) := by
  have hnatural := congrArg CommRingCat.Hom.hom
    (Scheme.residue_residueFieldMap f (genericPoint X))
  change (f.residueFieldMap (genericPoint X)).hom.comp
      (Y.residue (f (genericPoint X))).hom =
    (X.residue (genericPoint X)).hom.comp
      (f.stalkMap (genericPoint X)).hom at hnatural
  simpa only [genericResidueEquivOfDominant, RingEquiv.toRingHom_trans, RingEquiv.toRingHom_trans',
    genericResidueEquiv, functionFieldMap, stalkResidueEquiv_toRingHom,
    TopCat.Presheaf.stalkCongr_hom, commRingCatIsoToRingEquiv_toRingHom,
    CategoryTheory.Iso.commRingCatIsoToRingEquiv_toRingHom,
    ← CommRingCat.hom_comp, Category.assoc, RingHom.comp_assoc,
    RingHom.comp_apply] using
      congrArg (fun g ↦ g.comp
        (Y.presheaf.stalkCongr
          (Inseparable.of_eq (map_genericPoint_of_isDominant f).symm)).hom.hom) hnatural

/-- The homomorphism of function fields of a dominant morphism `f : X ⟶ Y` is compatible with `f`
and the morphisms from the spectra of the function fields. -/
theorem functionFieldMap_fromSpecStalk {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsDominant f] :
    Spec.map (CommRingCat.ofHom (functionFieldMap f)) ≫
        Y.fromSpecStalk (genericPoint Y) =
      X.fromSpecStalk (genericPoint X) ≫ f := by
  simp only [functionFieldMap, CommRingCat.ofHom_hom, Spec.map_comp,
    Category.assoc, TopCat.Presheaf.stalkCongr_hom]
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk]
  congr 1
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk _

end AlgebraicGeometry

end
