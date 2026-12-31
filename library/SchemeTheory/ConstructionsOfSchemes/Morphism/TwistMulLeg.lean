/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphism/TwistMulLeg.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistMultTransport.Structural

/-!
# The inverse image of a product of modules

For a morphism of schemes `f : X ⟶ Y`, a morphism `μ : P ⊗ Q ⟶ R` of modules on `Y` has an
inverse image `f^*P ⊗ f^*Q ⟶ f^*R`.

## Main definitions

* `DCAG.AlgebraicGeometry.TwistMulLeg.pbMul`: this inverse image.

## Main results

* `DCAG.AlgebraicGeometry.TwistMulLeg.mul_pullbackComp`: it is compatible with composition of
  morphisms of schemes.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.TwistMultTransport
namespace DCAG.AlgebraicGeometry.TwistMulLeg

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

section Generic

variable {C : Type*} [Category C]

/-- If `ab ≫ x = c ≫ e`, `uv` is a left inverse of `ab` and `d` a right inverse of `e`, then
`uv ≫ c = x ≫ d`. -/
private theorem swap_of_inv {P Q R T : C} {ab : P ⟶ Q} {uv : Q ⟶ P} {x : Q ⟶ R} {c : P ⟶ T}
    {e : T ⟶ R} {d : R ⟶ T} (huv : uv ≫ ab = 𝟙 Q) (hed : e ≫ d = 𝟙 T)
    (h : ab ≫ x = c ≫ e) : uv ≫ c = x ≫ d := by
  calc uv ≫ c = uv ≫ (c ≫ (e ≫ d)) := by rw [hed, Category.comp_id]
    _ = (uv ≫ (c ≫ e)) ≫ d := by simp only [Category.assoc]
    _ = x ≫ d := by rw [← h, ← Category.assoc, huv, Category.id_comp]

/-- If `i.hom ≫ x = c ≫ j.hom` for isomorphisms `i` and `j`, then `i.inv ≫ c = x ≫ j.inv`. -/
private theorem conj_nat_gen {P Q R T : C} (i : P ≅ Q) (j : T ≅ R) {c : P ⟶ T} {x : Q ⟶ R}
    (h : i.hom ≫ x = c ≫ j.hom) : i.inv ≫ c = x ≫ j.inv :=
  swap_of_inv i.inv_hom_id j.hom_inv_id h

/-- Two commutative squares side by side form a commutative square, for given factorizations of its
horizontal morphisms. -/
private theorem mul_of_split_gen {TP TQ Ap Aq Pmn Qmn : C} {mulP : TP ⟶ Pmn} {mulQ : TQ ⟶ Qmn}
    {u : TP ⟶ Ap} {m : Ap ⟶ Pmn} {u' : TQ ⟶ Aq} {m' : Aq ⟶ Qmn}
    {t : TP ⟶ TQ} {amn : Pmn ⟶ Qmn} {a : Ap ⟶ Aq}
    (hP : mulP = u ≫ m) (hQ : mulQ = u' ≫ m')
    (hu : u ≫ a = t ≫ u') (hm : m ≫ amn = a ≫ m') :
    mulP ≫ amn = t ≫ mulQ := by
  rw [hP, hQ, Category.assoc, hm, ← Category.assoc, hu, Category.assoc]

end Generic

variable {W Z Y T V X : Scheme.{u}}

/-- The inverse image `f^*P ⊗ f^*Q ≅ f^*(P ⊗ Q) ⟶ f^*R` of a morphism `P ⊗ Q ⟶ R` of modules on `Y`.
-/
def pbMul (f : X ⟶ Y) {Pm Pn Pmn : Y.Modules}
    (mul : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (Pm)).obj (Pn)) ⟶ Pmn) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨((X.toRingedSpace)).presheaf,
      ((X.toRingedSpace)).IsSheaf⟩).obj (((Scheme.Modules.pullback f).obj Pm))).obj
      (((Scheme.Modules.pullback f).obj Pn))) ⟶
      (Scheme.Modules.pullback f).obj Pmn :=
  (DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).inv.app (Pm, Pn) ≫
    (Scheme.Modules.pullback f).map mul

/-- The morphism `pbMul f mul` is the comparison `f^*P ⊗ f^*Q ≅ f^*(P ⊗ Q)` followed by `f^*mul`. -/
theorem pbMul_eq (f : X ⟶ Y) {Pm Pn Pmn : Y.Modules}
    (mul : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (Pm)).obj (Pn)) ⟶ Pmn) :
    pbMul f mul =
      (DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).inv.app (Pm, Pn) ≫
        (Scheme.Modules.pullback f).map mul := rfl

/-- The comparison `f^*(P ⊗ Q) ≅ f^*P ⊗ f^*Q` followed by `pbMul f mul` is `f^*mul`. -/
theorem comparison_comp_pbMul (f : X ⟶ Y) {Pm Pn Pmn : Y.Modules}
    (mul : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (Pm)).obj (Pn)) ⟶ Pmn) :
    (DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).hom.app (Pm, Pn) ≫
        pbMul f mul = (Scheme.Modules.pullback f).map mul :=
  Eq.trans (Category.assoc _ _ _).symm
    (Eq.trans
      (congrArg (fun k ↦ k ≫ (Scheme.Modules.pullback f).map mul)
        (Iso.hom_inv_id_app
          (DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom) (Pm, Pn)))
      (Category.id_comp _))

/-- The inverse form of `DCAG.AlgebraicGeometry.TwistMultTransport.comparison_pullbackComp_hom`: the
inverses of the comparisons for `h` and `k`, followed by `k^*h^* ≅ (k ≫ h)^*`, are the isomorphisms
`k^*h^* ≅ (k ≫ h)^*` on the factors, followed by the inverse of the comparison for `k ≫ h`. -/
private theorem conj_comparison_pullbackComp (k : W ⟶ Z) (h : Z ⟶ Y) (Pm Pn : Y.Modules) :
    (DCAG.PullbackTensorIso.pullbackTensorIso k.toLRSHom.toShHom).inv.app
          ((Scheme.Modules.pullback h).obj Pm, (Scheme.Modules.pullback h).obj Pn) ≫
        ((Scheme.Modules.pullback k).map
            ((DCAG.PullbackTensorIso.pullbackTensorIso
              h.toLRSHom.toShHom).inv.app (Pm, Pn)) ≫
          (Scheme.Modules.pullbackComp k h).hom.app
            (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
              ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩))).obj (Pm, Pn))) =
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨((W.toRingedSpace)).presheaf, ((W.toRingedSpace)).IsSheaf⟩)).map
        ((((Scheme.Modules.pullbackComp k h).hom.app Pm), ((Scheme.Modules.pullbackComp k h).hom.app
        Pn)) : (_, _) ⟶ (_, _))) ≫
        (DCAG.PullbackTensorIso.pullbackTensorIso
          (k ≫ h).toLRSHom.toShHom).inv.app (Pm, Pn) :=
  (Category.assoc _ _ _).symm.trans
    (conj_nat_gen
      ((Scheme.Modules.pullback k).mapIso
          ((DCAG.PullbackTensorIso.pullbackTensorIso h.toLRSHom.toShHom).app (Pm, Pn)) ≪≫
        (DCAG.PullbackTensorIso.pullbackTensorIso k.toLRSHom.toShHom).app
          ((Scheme.Modules.pullback h).obj Pm, (Scheme.Modules.pullback h).obj Pn))
      ((DCAG.PullbackTensorIso.pullbackTensorIso (k ≫ h).toLRSHom.toShHom).app (Pm, Pn))
      (comparison_pullbackComp_hom k h Pm Pn))

/-- The morphism `k^*(pbMul h mul)` followed by `k^*h^* ≅ (k ≫ h)^*` is `k^*` of the comparison for
`h`, followed by `k^*h^* ≅ (k ≫ h)^*` and by `(k ≫ h)^*mul`. -/
private theorem pullbackComp_hom_split (k : W ⟶ Z) (h : Z ⟶ Y) {Pm Pn Pmn : Y.Modules}
    (mul : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (Pm)).obj (Pn)) ⟶ Pmn) :
    (Scheme.Modules.pullback k).map (pbMul h mul) ≫
        (Scheme.Modules.pullbackComp k h).hom.app Pmn =
      ((Scheme.Modules.pullback k).map
            ((DCAG.PullbackTensorIso.pullbackTensorIso
              h.toLRSHom.toShHom).inv.app (Pm, Pn)) ≫
          (Scheme.Modules.pullbackComp k h).hom.app
            (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
              ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩))).obj (Pm, Pn))) ≫
        (Scheme.Modules.pullback (k ≫ h)).map mul :=
  (congrArg
      (fun z ↦ (Scheme.Modules.pullback k).map z ≫
        (Scheme.Modules.pullbackComp k h).hom.app Pmn)
      (pbMul_eq h mul)).trans
    ((congrArg (fun z ↦ z ≫ (Scheme.Modules.pullbackComp k h).hom.app Pmn)
          ((Scheme.Modules.pullback k).map_comp _ _)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg
            (fun z ↦ (Scheme.Modules.pullback k).map
              ((DCAG.PullbackTensorIso.pullbackTensorIso
                h.toLRSHom.toShHom).inv.app (Pm, Pn)) ≫ z)
            ((Scheme.Modules.pullbackComp k h).hom.naturality mul)).trans
          (Category.assoc _ _ _).symm)))

/-- The isomorphisms `k^*h^* ≅ (k ≫ h)^*` carry the inverse image along `k` of `pbMul h mul` to
`pbMul (k ≫ h) mul`. -/
theorem mul_pullbackComp (k : W ⟶ Z) (h : Z ⟶ Y) {Pm Pn Pmn : Y.Modules}
    (mul : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (Pm)).obj (Pn)) ⟶ Pmn) :
    pbMul k (pbMul h mul) ≫ (Scheme.Modules.pullbackComp k h).hom.app Pmn =
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨((W.toRingedSpace)).presheaf, ((W.toRingedSpace)).IsSheaf⟩)).map
        ((((Scheme.Modules.pullbackComp k h).hom.app Pm), ((Scheme.Modules.pullbackComp k h).hom.app
        Pn)) : (_, _) ⟶ (_, _))) ≫ pbMul (k ≫ h) mul :=
  mul_of_split_gen (pbMul_eq k (pbMul h mul)) (pbMul_eq (k ≫ h) mul)
    (conj_comparison_pullbackComp k h Pm Pn) (pullbackComp_hom_split k h mul)

end DCAG.AlgebraicGeometry.TwistMulLeg
