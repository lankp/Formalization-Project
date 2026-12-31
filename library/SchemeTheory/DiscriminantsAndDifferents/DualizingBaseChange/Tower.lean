/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Discriminant/DualizingBaseChange/Tower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.BaseChange

/-!
# Base change of the relative dualizing module along two ring maps

Let `A → A₁ → A₂` be ring maps and `A → B` a quasi-finite algebra. The base change maps of the
relative dualizing module along `A → A₁` and `A₁ → A₂` compose to the one along `A → A₂`.

## Main definitions

* `DCAG.Discriminant.dualizingModule.baseChangeTowerEquiv`: the canonical additive identification of
  the relative dualizing module of an iterated scalar extension with that of the direct one.

## Main results

* `DCAG.Discriminant.dualizingModule.baseChange_comp`: successive base change maps agree with direct
  base change after the canonical identification of the iterated tensor product with the direct one.

## References

* [Stacks Project, Tag 0BVC](https://stacks.math.columbia.edu/tag/0BVC)
-/

@[expose] public section

open scoped TensorProduct

universe u v w x y

namespace DCAG.Discriminant

namespace dualizingModule

attribute [local instance] algebraDualModule

/-- The canonical additive identification of the relative dualizing module of an iterated scalar
extension with that of the direct one. -/
noncomputable def baseChangeTowerEquiv
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (F : FiniteOpenFactorization.{u, v, w} A B)
    (A₁ : Type x) [CommRing A₁] [Algebra A A₁]
    (A₂ : Type y) [CommRing A₂] [Algebra A A₂] [Algebra A₁ A₂]
    [IsScalarTower A A₁ A₂] :
    {e : dualizingModule
          (FiniteOpenFactorization.baseChange
            (FiniteOpenFactorization.baseChange F A₁) A₂) ≃+
        dualizingModule
          (FiniteOpenFactorization.baseChange F A₂) //
      ∀ (f : Module.Dual A₂
            (FiniteOpenFactorization.baseChange
              (FiniteOpenFactorization.baseChange F A₁) A₂).middle)
          (b : A₂ ⊗[A₁] (A₁ ⊗[A] B)),
        e (dualizingModule.tmul
            (FiniteOpenFactorization.baseChange
              (FiniteOpenFactorization.baseChange F A₁) A₂)
            f b) =
          dualizingModule.tmul
            (FiniteOpenFactorization.baseChange F A₂)
            (f.comp (Algebra.TensorProduct.cancelBaseChange
              A A₁ A₂ A₂ F.middle).symm.toLinearMap)
            (Algebra.TensorProduct.cancelBaseChange A A₁ A₂ A₂ B b)} := by
  let cM := Algebra.TensorProduct.cancelBaseChange A A₁ A₂ A₂ F.middle
  let cB := Algebra.TensorProduct.cancelBaseChange A A₁ A₂ A₂ B
  let Fiter := FiniteOpenFactorization.baseChange
      (FiniteOpenFactorization.baseChange F A₁) A₂
  let Fdirect := FiniteOpenFactorization.baseChange F A₂
  let F₁ := FiniteOpenFactorization.baseChange F A₁
  letI : CommRing F₁.middle := F₁.commRingMiddle
  letI : Algebra A₁ F₁.middle := F₁.algebraMiddle
  letI : Algebra F₁.middle (A₁ ⊗[A] B) := F₁.algebraTarget
  letI : IsScalarTower A₁ F₁.middle (A₁ ⊗[A] B) := F₁.scalarTower
  let cM' : Fiter.middle ≃ₐ[A₂] Fdirect.middle := cM
  letI : CommRing (A₂ ⊗[A₁] (A₁ ⊗[A] F.middle)) := Fiter.commRingMiddle
  letI : Algebra A₂ (A₂ ⊗[A₁] (A₁ ⊗[A] F.middle)) := Fiter.algebraMiddle
  letI : Algebra (A₂ ⊗[A₁] (A₁ ⊗[A] F.middle))
      (A₂ ⊗[A₁] (A₁ ⊗[A] B)) := Fiter.algebraTarget
  letI : IsScalarTower A₂ (A₂ ⊗[A₁] (A₁ ⊗[A] F.middle))
      (A₂ ⊗[A₁] (A₁ ⊗[A] B)) := Fiter.scalarTower
  letI : CommRing (A₂ ⊗[A] F.middle) := Fdirect.commRingMiddle
  letI : Algebra A₂ (A₂ ⊗[A] F.middle) := Fdirect.algebraMiddle
  letI : Algebra (A₂ ⊗[A] F.middle) (A₂ ⊗[A] B) := Fdirect.algebraTarget
  letI : IsScalarTower A₂ (A₂ ⊗[A] F.middle) (A₂ ⊗[A] B) := Fdirect.scalarTower
  letI : RingHomInvPair cM'.toRingHom cM'.symm.toRingHom := by
    constructor <;> ext x <;> simp
  letI : RingHomInvPair cM'.symm.toRingHom cM'.toRingHom := by
    constructor <;> ext x <;> simp
  letI : Module Fiter.middle (Module.Dual A₂ Fiter.middle) :=
    algebraDualModule A₂ Fiter.middle
  letI : Module Fdirect.middle (Module.Dual A₂ Fdirect.middle) :=
    algebraDualModule A₂ Fdirect.middle
  letI : Algebra B (A₁ ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  letI : Module B (dualizingModule
      (FiniteOpenFactorization.baseChange F A₁)) :=
    Module.compHom _ (algebraMap B (A₁ ⊗[A] B))
  letI : Algebra (A₁ ⊗[A] B) (A₂ ⊗[A₁] (A₁ ⊗[A] B)) :=
    Algebra.TensorProduct.rightAlgebra
  letI : Module (A₁ ⊗[A] B) (dualizingModule
      (FiniteOpenFactorization.baseChange
        (FiniteOpenFactorization.baseChange F A₁) A₂)) :=
    Module.compHom _ (algebraMap (A₁ ⊗[A] B) (A₂ ⊗[A₁] (A₁ ⊗[A] B)))
  letI : Algebra B (A₂ ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  letI : Module B (dualizingModule
      (FiniteOpenFactorization.baseChange F A₂)) :=
    Module.compHom _ (algebraMap B (A₂ ⊗[A] B))
  let eDual : Module.Dual A₂
      Fiter.middle
      ≃ₛₗ[cM'.toRingHom]
      Module.Dual A₂ Fdirect.middle := {
    toFun := fun f ↦ f.comp cM'.symm.toLinearMap
    invFun := fun f ↦ f.comp cM'.toLinearMap
    left_inv := by intro f; ext x; simp
    right_inv := by intro f; ext x; simp
    map_add' := by intro f g; ext x; rfl
    map_smul' := by
      intro r f
      ext x
      simp [algebraDualModule_smul_apply] }
  let eCoeff :
      (A₂ ⊗[A₁] (A₁ ⊗[A] B)) ≃ₛₗ[cM'.toRingHom]
        (A₂ ⊗[A] B) := {
    toFun := cB
    invFun := cB.symm
    left_inv := cB.left_inv
    right_inv := cB.right_inv
    map_add' := cB.map_add
    map_smul' := by
      intro r b
      change cB (algebraMap _ _ r * b) = algebraMap _ _ (cM' r) * cB b
      have hscalarRaw (r : A₂ ⊗[A₁] (A₁ ⊗[A] F.middle)) :
          cB (algebraMap _ _ r) = algebraMap _ _ (cM r) := by
        induction r using TensorProduct.inductionOn with
        | tmul a₂ z =>
          induction z using TensorProduct.inductionOn with
          | tmul a₁ m =>
            have hinner :
                IsScalarTower.toAlgHom A₁ F₁.middle (A₁ ⊗[A] B)
                    (a₁ ⊗ₜ[A] m) = a₁ ⊗ₜ[A] algebraMap F.middle B m := by
              change (Algebra.TensorProduct.map (AlgHom.id A A₁)
                  (IsScalarTower.toAlgHom A F.middle B)) (a₁ ⊗ₜ[A] m) = _
              simp [Algebra.TensorProduct.map_tmul]
            change cB
                ((Algebra.TensorProduct.map (AlgHom.id A₁ A₂)
                    (IsScalarTower.toAlgHom A₁ F₁.middle (A₁ ⊗[A] B)))
                  (a₂ ⊗ₜ[A₁] (a₁ ⊗ₜ[A] m))) =
              (Algebra.TensorProduct.map (AlgHom.id A A₂)
                  (IsScalarTower.toAlgHom A F.middle B))
                (cM (a₂ ⊗ₜ[A₁] (a₁ ⊗ₜ[A] m)))
            have hmap := Algebra.TensorProduct.map_tmul (AlgHom.id A₁ A₂)
              (IsScalarTower.toAlgHom A₁ F₁.middle (A₁ ⊗[A] B)) a₂
              (a₁ ⊗ₜ[A] m)
            rw [hmap, AlgHom.id_apply, hinner]
            simp [cB, cM, Algebra.TensorProduct.map_tmul,
              Algebra.TensorProduct.cancelBaseChange_tmul]
          | add z₁ z₂ hz₁ hz₂ =>
            rw [TensorProduct.tmul_add]
            simp only [map_add, hz₁, hz₂]
        | add r₁ r₂ hr₁ hr₂ =>
          simp only [map_add, hr₁, hr₂]
      have hscalar (r : Fiter.middle) :
          cB (algebraMap _ _ r) = algebraMap _ _ (cM' r) :=
        hscalarRaw r
      rw [map_mul, hscalar]
  }
  let e := TensorProduct.congr eDual eCoeff
  refine ⟨e.toAddEquiv, ?_⟩
  intro f b
  change TensorProduct.congr eDual eCoeff
      (f ⊗ₜ[Fiter.middle] b) = _
  exact TensorProduct.congr_tmul eDual eCoeff f b

/-- Successive base change maps agree with direct base change after the canonical identification of
the iterated tensor product with the direct one. -/
@[stacks 0BVC "composition of base changes"]
theorem baseChange_comp
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (F : FiniteOpenFactorization.{u, v, w} A B)
    (A₁ : Type x) [CommRing A₁] [Algebra A A₁]
    (A₂ : Type y) [CommRing A₂] [Algebra A A₂] [Algebra A₁ A₂]
    [IsScalarTower A A₁ A₂]
    (ω : dualizingModule F) :
    (baseChangeTowerEquiv F A₁ A₂).1
        (dualizingModule.baseChange
          (FiniteOpenFactorization.baseChange F A₁) A₂
          (dualizingModule.baseChange F A₁ ω)) =
      dualizingModule.baseChange F A₂ ω := by
  induction ω using dualizingModule.induction_on F with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul f b =>
    refine ((baseChangeTowerEquiv F A₁ A₂).2 ((f.baseChange A₁).baseChange A₂)
      (1 ⊗ₜ[A₁] (1 ⊗ₜ[A] b))).trans (congrArg₂ (tmul (F.baseChange A₂)) ?_ ?_)
    · refine LinearMap.ext fun z ↦ ?_
      rw [Module.Dual.baseChange_baseChange]
      exact congrArg (f.baseChange A₂) ((Algebra.TensorProduct.cancelBaseChange
        A A₁ A₂ A₂ F.middle).apply_symm_apply z)
    · simp [Algebra.TensorProduct.cancelBaseChange_tmul]

end dualizingModule

end DCAG.Discriminant
