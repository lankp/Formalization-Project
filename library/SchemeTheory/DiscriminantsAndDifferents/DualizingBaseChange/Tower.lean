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

private theorem cancelBaseChange_map
    {A : Type u} {B : Type v} {C : Type w} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (g : C →ₐ[A] B) (A₁ : Type x) [CommRing A₁] [Algebra A A₁]
    (A₂ : Type y) [CommRing A₂] [Algebra A A₂] [Algebra A₁ A₂] [IsScalarTower A A₁ A₂]
    (r : A₂ ⊗[A₁] (A₁ ⊗[A] C)) :
    Algebra.TensorProduct.cancelBaseChange A A₁ A₂ A₂ B
        (Algebra.TensorProduct.map (AlgHom.id A₁ A₂)
          (Algebra.TensorProduct.map (AlgHom.id A₁ A₁) g) r) =
      Algebra.TensorProduct.map (AlgHom.id A A₂) g
        (Algebra.TensorProduct.cancelBaseChange A A₁ A₂ A₂ C r) := by
  induction r using TensorProduct.inductionOn with
  | add r₁ r₂ hr₁ hr₂ => simp only [map_add, hr₁, hr₂]
  | tmul a₂ z =>
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ => simp only [TensorProduct.tmul_add, map_add, hz₁, hz₂]
    | tmul a₁ m => simp [Algebra.TensorProduct.map_tmul]

/-- The cancellation isomorphisms for the target and the intermediate algebra of a finite-open
factorization are compatible with the structure maps. -/
theorem cancelBaseChange_algebraMap
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (F : FiniteOpenFactorization.{u, v, w} A B)
    (A₁ : Type x) [CommRing A₁] [Algebra A A₁]
    (A₂ : Type y) [CommRing A₂] [Algebra A A₂] [Algebra A₁ A₂]
    [IsScalarTower A A₁ A₂]
    (r : (FiniteOpenFactorization.baseChange (FiniteOpenFactorization.baseChange F A₁) A₂).middle) :
    Algebra.TensorProduct.cancelBaseChange A A₁ A₂ A₂ B
        (algebraMap _ (A₂ ⊗[A₁] (A₁ ⊗[A] B)) r) =
      algebraMap (FiniteOpenFactorization.baseChange F A₂).middle (A₂ ⊗[A] B)
        (Algebra.TensorProduct.cancelBaseChange A A₁ A₂ A₂ F.middle r) :=
  cancelBaseChange_map (IsScalarTower.toAlgHom A F.middle B) A₁ A₂ r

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
  let Fiter := FiniteOpenFactorization.baseChange (FiniteOpenFactorization.baseChange F A₁) A₂
  let Fdirect := FiniteOpenFactorization.baseChange F A₂
  let cM : Fiter.middle ≃ₐ[A₂] Fdirect.middle :=
    Algebra.TensorProduct.cancelBaseChange A A₁ A₂ A₂ F.middle
  let cB := Algebra.TensorProduct.cancelBaseChange A A₁ A₂ A₂ B
  letI : RingHomInvPair cM.toRingHom cM.symm.toRingHom := by constructor <;> ext x <;> simp
  letI : RingHomInvPair cM.symm.toRingHom cM.toRingHom := by constructor <;> ext x <;> simp
  letI : Module Fiter.middle (Module.Dual A₂ Fiter.middle) := algebraDualModule A₂ Fiter.middle
  letI : Module Fdirect.middle (Module.Dual A₂ Fdirect.middle) :=
    algebraDualModule A₂ Fdirect.middle
  let eDual : Module.Dual A₂ Fiter.middle ≃ₛₗ[cM.toRingHom] Module.Dual A₂ Fdirect.middle := {
    toFun := fun f ↦ f.comp cM.symm.toLinearMap
    invFun := fun f ↦ f.comp cM.toLinearMap
    left_inv := by intro f; ext x; simp
    right_inv := by intro f; ext x; simp
    map_add' := by intro f g; ext x; rfl
    map_smul' := by intro r f; ext x; simp [algebraDualModule_smul_apply] }
  let eCoeff : (A₂ ⊗[A₁] (A₁ ⊗[A] B)) ≃ₛₗ[cM.toRingHom] (A₂ ⊗[A] B) := {
    cB.toAddEquiv with
    map_smul' := fun r b ↦ (map_mul cB _ b).trans
      (congrArg (· * cB b) (cancelBaseChange_algebraMap F A₁ A₂ r)) }
  exact ⟨(TensorProduct.congr eDual eCoeff).toAddEquiv,
    fun f b ↦ TensorProduct.congr_tmul eDual eCoeff f b⟩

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
