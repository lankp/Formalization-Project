/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreProductAffineChart/BoxProductUnitSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.TensorProduct.BaseChangeCancellation
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.ComparisonSections
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.BoxProductSections

/-!
# Sections of a box product on an affine chart, attached to sections of the two factors

Let `a : X ⟶ S` and `b : Y ⟶ S`, let `F` and `G` be quasi-coherent modules on `X` and on `Y`, and
let `Spec (A ⊗_R B) ⟶ X ×_S Y` be an affine chart of the fibre product coming from open immersions
`Spec A ⟶ X` and `Spec B ⟶ Y` over `Spec R ⟶ S`. Global sections `x` of `F` and `y` of `G` give a
global section of `F ⊠ G` on the chart: the pure tensor of their pullbacks to `X ×_S Y`, pulled
back along the chart. The chart identifications carry this section to `s ⊗ t`, where `s` and `t`
are the pullbacks of `x` and `y` to `Spec A` and `Spec B`: a pure tensor of sections of `F` and of
`G` corresponds to a pure tensor of sections.

## Main results

* `DCAG.FibreProductAffineChart.tensorPullbackSectionsIso_hom_toTensorSheafSection`: the
  sections of a tensor product of two pullbacks on an affine scheme, on the section coming from a
  pure tensor of two pullback-unit images.

## References

* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct
open AlgebraicGeometry CommRingCat RingHomClass
open DCAG.ExternalTensorPullback
open DCAG.SheafOfModules.TensorStalkRingedSpace

namespace DCAG.FibreProductAffineChart

universe u

/-- The action on elements of a composite of two isomorphisms of modules: if the first carries `m`
to `n` and the second carries `n` to `p`, the composite carries `m` to `p`. -/
theorem moduleIsoTrans_apply {R : Type u} [Ring R] {M N P : ModuleCat.{u} R} (e₁ : M ≅ N)
    (e₂ : N ≅ P) {m : M} {n : N} {p : P} (h₁ : e₁.hom m = n) (h₂ : e₂.hom n = p) :
    (e₁ ≪≫ e₂).hom m = p := by
  subst h₁ h₂; rfl

/-- An isomorphism of modules on `Spec R` acts on global sections by its component over `⊤`. -/
theorem moduleSpecΓFunctor_mapIso_hom_apply {R : CommRingCat.{u}} {M N : (Spec R).Modules}
    (e : M ≅ N) (s : moduleSpecΓFunctor.obj M) :
    (moduleSpecΓFunctor.mapIso e).hom s = Scheme.Modules.Hom.app e.hom ⊤ s := rfl

/-! ### Sections of a tensor product of two pullbacks on an affine scheme -/

open scoped ChangeOfRings in
/-- **Sections of a tensor product of two pullbacks on pure tensors.** The identification of the
global sections on `Spec T` of `(Spec φ) ^* P ⊗ (Spec ψ) ^* Q` with the tensor product over `T` of
the two base-changed modules of sections carries the section coming from the pure tensor of the
pullbacks of `s` and of `t` to `(1 ⊗ s) ⊗ (1 ⊗ t)`. -/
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
        (1 : T) ⊗ₜ[A'', χ.hom] m := fun χ M _ m =>
    (congrArg (fun z => (quasicoherentPullbackSectionsIso _ T χ M).inv z)
      (quasicoherentPullbackSectionsIso_hom_one_tmul _ T χ M m).symm).trans
        (Iso.hom_inv_id_apply _ _)
  have key := (TildeTensor.gammaTensorEquiv ((Scheme.Modules.pullback (Spec.map φ)).obj P)
      ((Scheme.Modules.pullback (Spec.map ψ)).obj Q)).symm_apply_apply
    (modulesPullbackUnit (Spec.map φ) P ⊤ s ⊗ₜ[T] modulesPullbackUnit (Spec.map ψ) Q ⊤ t)
  exact (congrArg (fun z => (MonoidalCategory.tensorIso
        (quasicoherentPullbackSectionsIso A' T φ P).symm
        (quasicoherentPullbackSectionsIso B' T ψ Q).symm).hom z) key).trans
    (congrArg₂ (fun (z : (ModuleCat.extendScalars φ.hom).obj (moduleSpecΓFunctor.obj P))
        (w : (ModuleCat.extendScalars ψ.hom).obj (moduleSpecΓFunctor.obj Q)) => z ⊗ₜ[T] w)
      (unit_inv φ P s) (unit_inv ψ Q t))

/-! ### The section of a box product attached to a pair of sections -/

variable {X Y S : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
  (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (u : Spec (.of A) ⟶ X) (v : Spec (.of B) ⟶ Y) (w : Spec (.of R) ⟶ S)
  (hu : Spec.map (ofHom (algebraMap R A)) ≫ w = u ≫ a)
  (hv : Spec.map (ofHom (algebraMap R B)) ≫ w = v ≫ b)
  (F : X.Modules) (G : Y.Modules)

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-! ### Definitional identities on bare isomorphism variables -/

/-- A natural isomorphism of functors into the modules on `Spec R` acts on global sections by the
component of its underlying natural transformation. -/
theorem moduleSpecΓFunctor_mapIso_app_hom_apply {R : CommRingCat.{u}} {C : Type*} [Category C]
    {Φ Ψ : C ⥤ (Spec R).Modules} (e : Φ ≅ Ψ) (M : C)
    (s : moduleSpecΓFunctor.obj (Φ.obj M)) :
    (moduleSpecΓFunctor.mapIso (e.app M)).hom s =
      Scheme.Modules.Hom.app (e.hom.app M) ⊤ s := rfl

/-- The tensor product of two isomorphisms of modules, on a pure tensor. -/
theorem moduleTensorIso_hom_tmul {R : Type u} [CommRing R] {M M' N N' : ModuleCat.{u} R}
    (e : M ≅ M') (e' : N ≅ N') {m : M} {n : N} {m' : M'} {n' : N'}
    (hm : e.hom m = m') (hn : e'.hom n = n') :
    (MonoidalCategory.tensorIso e e').hom (m ⊗ₜ[R] n) = m' ⊗ₜ[R] n' := by
  subst hm hn; rfl

end DCAG.FibreProductAffineChart

end
