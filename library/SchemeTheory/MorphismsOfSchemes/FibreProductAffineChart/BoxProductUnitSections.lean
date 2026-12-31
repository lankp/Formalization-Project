/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreProductAffineChart/BoxProductUnitSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.TensorProduct.BaseChangeCancellation
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.ComparisonSections
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.BoxProductSections

/-!
# Pure tensors in the global sections of a tensor product of pullbacks

## Main results

* `DCAG.FibreProductAffineChart.tensorPullbackSectionsIso_hom_toTensorSheafSection`: the isomorphism
  of the global sections of the tensor product of two pullbacks to `Spec T` with a tensor product of
  modules takes the tensor of two pullbacks of sections to the pure tensor.

## References

* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct
open AlgebraicGeometry CommRingCat RingHomClass
open DCAG.ExternalTensorPullback
open DCAG.SheafOfModules.TensorStalkRingedSpace

namespace DCAG.FibreProductAffineChart

universe u

/-- If `e₁` takes `m` to `n` and `e₂` takes `n` to `p`, then `e₁ ≪≫ e₂` takes `m` to `p`. -/
theorem moduleIsoTrans_apply {R : Type u} [Ring R] {M N P : ModuleCat.{u} R} (e₁ : M ≅ N)
    (e₂ : N ≅ P) {m : M} {n : N} {p : P} (h₁ : e₁.hom m = n) (h₂ : e₂.hom n = p) :
    (e₁ ≪≫ e₂).hom m = p := by
  subst h₁ h₂; rfl

/-- The functor of global sections takes an isomorphism of modules on `Spec R` to its map over `⊤`.
-/
theorem moduleSpecΓFunctor_mapIso_hom_apply {R : CommRingCat.{u}} {M N : (Spec R).Modules}
    (e : M ≅ N) (s : moduleSpecΓFunctor.obj M) :
    (moduleSpecΓFunctor.mapIso e).hom s = Scheme.Modules.Hom.app e.hom ⊤ s := rfl

open scoped ChangeOfRings in
/-- The isomorphism `tensorPullbackSectionsIso` takes the tensor of the pullbacks of global sections
`s` and `t` to `(1 ⊗ s) ⊗ (1 ⊗ t)`. -/
theorem tensorPullbackSectionsIso_hom_toTensorSheafSection {A' B' T : CommRingCat.{u}}
    (φ : A' ⟶ T) (ψ : B' ⟶ T) (P : (Spec A').Modules) (Q : (Spec B').Modules)
    [P.IsQuasicoherent] [Q.IsQuasicoherent] (s : moduleSpecΓFunctor.obj P)
    (t : moduleSpecΓFunctor.obj Q) :
    (tensorPullbackSectionsIso φ ψ P Q).hom
        (toTensorSheafSection (Spec T).toRingedSpace
          ((Scheme.Modules.pullback (Spec.map φ)).obj P)
          ((Scheme.Modules.pullback (Spec.map ψ)).obj Q) (Opposite.op ⊤)
          (modulesPullbackUnit (Spec.map φ) P ⊤ s ⊗ₜ modulesPullbackUnit (Spec.map ψ) Q ⊤ t))
      = (((1 : T) ⊗ₜ[A', φ.hom] s) ⊗ₜ[T] ((1 : T) ⊗ₜ[B', ψ.hom] t) :
          ↑(MonoidalCategory.tensorObj
            ((ModuleCat.extendScalars φ.hom).obj (moduleSpecΓFunctor.obj P))
            ((ModuleCat.extendScalars ψ.hom).obj (moduleSpecΓFunctor.obj Q)))) := by
  have unit_inv : ∀ {A'' : CommRingCat.{u}} (χ : A'' ⟶ T) (M : (Spec A'').Modules)
      [M.IsQuasicoherent] (m : moduleSpecΓFunctor.obj M),
      (quasicoherentPullbackSectionsIso A'' T χ M).inv (modulesPullbackUnit (Spec.map χ) M ⊤ m) =
        (1 : T) ⊗ₜ[A'', χ.hom] m := fun χ M _ m ↦
    (congrArg (fun z ↦ (quasicoherentPullbackSectionsIso _ T χ M).inv z)
      (quasicoherentPullbackSectionsIso_hom_one_tmul _ T χ M m).symm).trans
        (Iso.hom_inv_id_apply _ _)
  have key := (TildeTensor.gammaTensorEquiv ((Scheme.Modules.pullback (Spec.map φ)).obj P)
      ((Scheme.Modules.pullback (Spec.map ψ)).obj Q)).symm_apply_apply
    (modulesPullbackUnit (Spec.map φ) P ⊤ s ⊗ₜ[T] modulesPullbackUnit (Spec.map ψ) Q ⊤ t)
  exact (congrArg (fun z ↦ (MonoidalCategory.tensorIso
        (quasicoherentPullbackSectionsIso A' T φ P).symm
        (quasicoherentPullbackSectionsIso B' T ψ Q).symm).hom z) key).trans
    (congrArg₂ (fun (z : (ModuleCat.extendScalars φ.hom).obj (moduleSpecΓFunctor.obj P))
        (w : (ModuleCat.extendScalars ψ.hom).obj (moduleSpecΓFunctor.obj Q)) ↦ z ⊗ₜ[T] w)
      (unit_inv φ P s) (unit_inv ψ Q t))

variable {X Y S : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
  (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (u : Spec (.of A) ⟶ X) (v : Spec (.of B) ⟶ Y) (w : Spec (.of R) ⟶ S)
  (hu : Spec.map (ofHom (algebraMap R A)) ≫ w = u ≫ a)
  (hv : Spec.map (ofHom (algebraMap R B)) ≫ w = v ≫ b)
  (F : X.Modules) (G : Y.Modules)

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The functor of global sections takes a component of a natural isomorphism to its map over `⊤`.
-/
theorem moduleSpecΓFunctor_mapIso_app_hom_apply {R : CommRingCat.{u}} {C : Type*} [Category C]
    {Φ Ψ : C ⥤ (Spec R).Modules} (e : Φ ≅ Ψ) (M : C)
    (s : moduleSpecΓFunctor.obj (Φ.obj M)) :
    (moduleSpecΓFunctor.mapIso (e.app M)).hom s =
      Scheme.Modules.Hom.app (e.hom.app M) ⊤ s := rfl

/-- The tensor product of two isomorphisms of modules takes `m ⊗ n` to the tensor of the images. -/
theorem moduleTensorIso_hom_tmul {R : Type u} [CommRing R] {M M' N N' : ModuleCat.{u} R}
    (e : M ≅ M') (e' : N ≅ N') {m : M} {n : N} {m' : M'} {n' : N'}
    (hm : e.hom m = m') (hn : e'.hom n = n') :
    (MonoidalCategory.tensorIso e e').hom (m ⊗ₜ[R] n) = m' ⊗ₜ[R] n' := by
  subst hm hn; rfl

end DCAG.FibreProductAffineChart
