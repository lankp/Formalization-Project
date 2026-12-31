/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/F6Rank128/FiberResidueField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Residue fields along a morphism surjective on stalks, and on a scheme-theoretic fibre

A morphism of schemes that is surjective on stalks induces isomorphisms of residue fields. In
particular a point `x` of `X` and the corresponding point of the fibre of `f : X ⟶ Y` over `f x`
have canonically isomorphic residue fields, as `κ(f x)`-algebras, and hence the same transcendence
degree over `κ(f x)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.bijective_residueFieldMap`: A morphism that is surjective on stalks
  induces a bijection of residue fields.
* `AlgebraicGeometry.SpecMap_algebraMap_residueField`: The `A`-algebra structure that a morphism `g
  : Z ⟶ Spec A` puts on a residue field of `Z` is characterised geometrically: `Spec` of its algebra
  map is `Z.fromSpecResidueField z ≫ g`.
* `AlgebraicGeometry.Scheme.Hom.fiberResidueFieldHom`: The comparison map from the residue field of
  `X` at `x` to the residue field of the scheme-theoretic fibre over `f x` at the corresponding
  point `f.asFiber x`.
* `AlgebraicGeometry.Scheme.Hom.fiberResidueFieldHom_algebraMap`: `Scheme.Hom.fiberResidueFieldHom`
  is a map of `κ(f x)`-algebras.
* `AlgebraicGeometry.Scheme.Hom.trdeg_residueField_fiber`: The residue field of a scheme-theoretic
  fibre at `f.asFiber x` has the same transcendence degree over `κ(f x)` as `κ(x)` does.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- A morphism that is surjective on stalks induces a bijection of residue fields. -/
theorem Scheme.Hom.bijective_residueFieldMap (i : Y ⟶ X) [SurjectiveOnStalks i] (y : Y) :
    Function.Bijective (i.residueFieldMap y).hom := by
  refine ⟨(i.residueFieldMap y).hom.injective, ?_⟩
  have h := (Y.residue_surjective y).comp (i.stalkMap_surjective y)
  change Function.Surjective (i.stalkMap y ≫ Y.residue y).hom at h
  rw [← Scheme.residue_residueFieldMap i y, CommRingCat.hom_comp, RingHom.coe_comp] at h
  exact h.of_comp

/-- The `A`-algebra structure that a morphism `g : Z ⟶ Spec A` puts on a residue field of `Z`
is characterised geometrically: `Spec` of its algebra map is `Z.fromSpecResidueField z ≫ g`. -/
theorem SpecMap_algebraMap_residueField {Z : Scheme.{u}} {A : CommRingCat.{u}} (g : Z ⟶ Spec A)
    (z : Z) :
    letI : Algebra A (Z.residueField z) :=
      ((Scheme.ΓSpecIso A).inv ≫ g.appTop ≫ Z.Γevaluation z).hom.toAlgebra
    Spec.map (CommRingCat.ofHom (algebraMap A (Z.residueField z))) =
      Z.fromSpecResidueField z ≫ g := by
  let _ : Algebra A (Z.residueField z) :=
    ((Scheme.ΓSpecIso A).inv ≫ g.appTop ≫ Z.Γevaluation z).hom.toAlgebra
  rw [← cancel_mono (Spec A).isoSpec.hom]
  change _ ≫ (Spec _).toSpecΓ = _ ≫ (Spec _).toSpecΓ
  conv_rhs => rw [Category.assoc, Scheme.toSpecΓ_naturality]
  simp only [Scheme.fromSpecResidueField, Category.assoc,
    Scheme.fromSpecStalk_toSpecΓ_assoc, ← AlgebraicGeometry.Spec.map_comp]
  rw [← SpecMap_ΓSpecIso_hom, ← AlgebraicGeometry.Spec.map_comp, Spec.map_inj]
  change (((Scheme.ΓSpecIso A).hom ≫ (Scheme.ΓSpecIso A).inv) ≫ g.appTop) ≫
      Z.Γevaluation z = _
  rw [Iso.hom_inv_id]
  exact congrArg (· ≫ Z.Γevaluation z) (Category.id_comp g.appTop)

section Fiber

variable (f : X ⟶ Y) (x : X)

/-- The comparison map from the residue field of `X` at `x` to the residue field of the
scheme-theoretic fibre over `f x` at the corresponding point `f.asFiber x`. -/
def Scheme.Hom.fiberResidueFieldHom :
    X.residueField x ⟶ (f.fiber (f x)).residueField (f.asFiber x) :=
  (X.residueFieldCongr (f.fiberι_asFiber x).symm).hom ≫
    (f.fiberι (f x)).residueFieldMap (f.asFiber x)

/-- The comparison map of residue fields along a fibre is bijective. -/
theorem Scheme.Hom.bijective_fiberResidueFieldHom :
    Function.Bijective (f.fiberResidueFieldHom x).hom := by
  rw [Scheme.Hom.fiberResidueFieldHom, CommRingCat.hom_comp]
  exact ((f.fiberι (f x)).bijective_residueFieldMap (f.asFiber x)).comp
    (ConcreteCategory.bijective_of_isIso (X.residueFieldCongr (f.fiberι_asFiber x).symm).hom)

/-- Geometric characterisation of `Scheme.Hom.fiberResidueFieldHom`: it intertwines the
canonical map from the spectrum of a residue field on `X` with the one on the fibre. -/
theorem Scheme.Hom.SpecMap_fiberResidueFieldHom :
    Spec.map (f.fiberResidueFieldHom x) ≫ X.fromSpecResidueField x =
      (f.fiber (f x)).fromSpecResidueField (f.asFiber x) ≫ f.fiberι (f x) := by
  rw [Scheme.Hom.fiberResidueFieldHom, Spec.map_comp, Category.assoc,
    Scheme.residueFieldCongr_fromSpecResidueField]
  exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (f.fiberι (f x)) (f.asFiber x)

/-- The `κ(f x)`-algebra structure on the residue field of the fibre at `f.asFiber x`. -/
private abbrev fiberAlgebra :
    Algebra (Y.residueField (f x)) ((f.fiber (f x)).residueField (f.asFiber x)) :=
  ((Scheme.ΓSpecIso (Y.residueField (f x))).inv ≫
    (f.fiberToSpecResidueField (f x)).appTop ≫
      (f.fiber (f x)).Γevaluation (f.asFiber x)).hom.toAlgebra

/-- `Scheme.Hom.fiberResidueFieldHom` is a map of `κ(f x)`-algebras. -/
theorem Scheme.Hom.fiberResidueFieldHom_algebraMap :
    letI : Algebra (Y.residueField (f x)) ((f.fiber (f x)).residueField (f.asFiber x)) :=
      ((Scheme.ΓSpecIso (Y.residueField (f x))).inv ≫
        (f.fiberToSpecResidueField (f x)).appTop ≫
          (f.fiber (f x)).Γevaluation (f.asFiber x)).hom.toAlgebra
    CommRingCat.ofHom
        (algebraMap (Y.residueField (f x)) ((f.fiber (f x)).residueField (f.asFiber x))) =
      f.residueFieldMap x ≫ f.fiberResidueFieldHom x := by
  let _ := fiberAlgebra f x
  apply Spec.map_injective
  rw [Spec.map_comp, ← cancel_mono (Y.fromSpecResidueField (f x)),
    SpecMap_algebraMap_residueField (f.fiberToSpecResidueField (f x)) (f.asFiber x)]
  conv_rhs => rw [Category.assoc,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f x, ← Category.assoc,
    f.SpecMap_fiberResidueFieldHom x, Category.assoc, Scheme.Hom.fiber_fac]
  rw [Category.assoc]

/-- The residue field of a scheme-theoretic fibre at `f.asFiber x` has the same transcendence
degree over `κ(f x)` as `κ(x)` does. -/
theorem Scheme.Hom.trdeg_residueField_fiber :
    letI : Algebra (Y.residueField (f x)) ((f.fiber (f x)).residueField (f.asFiber x)) :=
      ((Scheme.ΓSpecIso (Y.residueField (f x))).inv ≫
        (f.fiberToSpecResidueField (f x)).appTop ≫
          (f.fiber (f x)).Γevaluation (f.asFiber x)).hom.toAlgebra
    letI : Algebra (Y.residueField (f x)) (X.residueField x) :=
      (f.residueFieldMap x).hom.toAlgebra
    Algebra.trdeg (Y.residueField (f x)) ((f.fiber (f x)).residueField (f.asFiber x)) =
      Algebra.trdeg (Y.residueField (f x)) (X.residueField x) := by
  let _ := fiberAlgebra f x
  let _ : Algebra (Y.residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  let e : (X.residueField x : Type u) ≃ₐ[Y.residueField (f x)]
      ((f.fiber (f x)).residueField (f.asFiber x) : Type u) :=
    AlgEquiv.ofRingEquiv
      (f := RingEquiv.ofBijective (f.fiberResidueFieldHom x).hom
        (f.bijective_fiberResidueFieldHom x)) (fun a ↦ by
      have h := DFunLike.congr_fun
        (congrArg CommRingCat.Hom.hom (f.fiberResidueFieldHom_algebraMap x)) a
      simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp, RingHom.coe_comp,
        Function.comp_apply] at h
      exact h.symm)
  exact e.symm.trdeg_eq

end Fiber

end AlgebraicGeometry
