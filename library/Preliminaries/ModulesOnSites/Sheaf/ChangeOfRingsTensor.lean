/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ChangeOfRingsTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction

/-!
# Extension of scalars of tensor products of presheaves of modules

Let `O₁ ⟶ O₂` be a morphism of presheaves of commutative rings.

## Main definitions

* `DCAG.PresheafOfModules.ChangeOfRings.changeOfRingsTensorObjIso`: the isomorphism `O₂ ⊗_{O₁} (A
  ⊗_{O₁} B) ≅ (O₂ ⊗_{O₁} A) ⊗_{O₂} (O₂ ⊗_{O₁} B)`, natural in `A` and `B`.

## References

* [Stacks Project, Tag 03CU](https://stacks.math.columbia.edu/tag/03CU)
* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

universe w v u

namespace DCAG.PresheafOfModules.ChangeOfRings

/-- The sections of `ringPresheaf O` form a commutative ring. -/
local instance commRingRingPresheafObj {C : Type u} [Category.{v} C]
    (O : Cᵒᵖ ⥤ CommRingCat.{w}) (X : Cᵒᵖ) : CommRing ((ringPresheaf O).obj X) :=
  inferInstanceAs (CommRing (O.obj X))

/-! ## Extensionality for linear maps out of a base-changed tensor product -/

section Ext

/-- Two `S`-linear maps on `S ⊗[R] M` are equal if they agree on the elements `a ⊗ₜ m`. -/
private theorem linearMap_ext_tmul_aux {R S : Type w} [CommRing R] [CommRing S] [Algebra R S]
    {M P : Type w} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module S P]
    {α β : (S ⊗[R] M) →ₗ[S] P} (h : ∀ (a : S) (m : M), α (a ⊗ₜ m) = β (a ⊗ₜ m)) : α = β :=
  LinearMap.ext fun t => by
    induction t using TensorProduct.inductionOn with
    | add p q hp hq => simp [hp, hq]
    | tmul a m => exact h a m

/-- Two `S`-linear maps on `S ⊗[R] (M ⊗[R] N)` agree on the elements `a ⊗ₜ t` if they agree on the
elements `a ⊗ₜ (m ⊗ₜ n)`. -/
private theorem apply_tmul_eq_of_tmul_tmul {R S : Type w} [CommRing R] [CommRing S] [Algebra R S]
    {M N P : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module S P] {α β : (S ⊗[R] (M ⊗[R] N)) →ₗ[S] P} {a : S}
    (h : ∀ (m : M) (n : N), α (a ⊗ₜ (m ⊗ₜ n)) = β (a ⊗ₜ (m ⊗ₜ n))) (t : M ⊗[R] N) :
    α (a ⊗ₜ t) = β (a ⊗ₜ t) := by
  induction t using TensorProduct.inductionOn with
  | add p q hp hq => simp [tmul_add, hp, hq]
  | tmul m n => exact h m n

/-- Two `S`-linear maps on `S ⊗[R] (M ⊗[R] N)` are equal if they agree on the elements `a ⊗ₜ (m ⊗ₜ
n)`. -/
theorem linearMap_ext_tmul_tmul {R S : Type w} [CommRing R] [CommRing S] [Algebra R S]
    {M N P : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module S P] {α β : (S ⊗[R] (M ⊗[R] N)) →ₗ[S] P}
    (h : ∀ (a : S) (m : M) (n : N), α (a ⊗ₜ (m ⊗ₜ n)) = β (a ⊗ₜ (m ⊗ₜ n))) : α = β :=
  linearMap_ext_tmul_aux fun a => apply_tmul_eq_of_tmul_tmul (h a)

end Ext

/-! ## The comparison isomorphism -/

section Comparison

variable {C : Type u} [Category.{v} C] {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : O₁ ⟶ O₂)
  (A B : PresheafOfModules.{w} (ringPresheaf O₁))

/-- The comparison isomorphism `O₂(X) ⊗_{O₁(X)} (A(X) ⊗_{O₁(X)} B(X)) ≅ (O₂(X) ⊗_{O₁(X)} A(X))
⊗_{O₂(X)} (O₂(X) ⊗_{O₁(X)} B(X))` on sections over a fixed object. -/
def changeOfRingsTensorAppIso (X : Cᵒᵖ) :
    (changeOfRingsObj θ (A ⊗ B)).obj X ≅
      ((changeOfRingsObj θ A) ⊗ (changeOfRingsObj θ B)).obj X :=
  letI := (θ.app X).hom.toAlgebra
  (TensorProduct.AlgebraTensorModule.distribBaseChange (O₁.obj X) (O₂.obj X)
    (A.obj X) (B.obj X)).toModuleIso

/-- The comparison isomorphism is compatible with the restriction maps of the presheaves. The
only fact used is that the restriction map of `O₂` preserves `1`. -/
theorem changeOfRingsTensorAppIso_naturality {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (changeOfRingsObj θ (A ⊗ B)).map f ≫
        (ModuleCat.restrictScalars ((ringPresheaf O₂).map f).hom).map
          (changeOfRingsTensorAppIso θ A B Y).hom =
      (changeOfRingsTensorAppIso θ A B X).hom ≫
        ((changeOfRingsObj θ A) ⊗ (changeOfRingsObj θ B)).map f := by
  let : Algebra ((ringPresheaf O₁).obj X) ((ringPresheaf O₂).obj X) := (θ.app X).hom.toAlgebra
  let : Algebra (O₁.obj X) ((ringPresheaf O₂).obj X) := (θ.app X).hom.toAlgebra
  let : Algebra ((ringPresheaf O₁).obj Y) ((ringPresheaf O₂).obj Y) := (θ.app Y).hom.toAlgebra
  let : Algebra (O₁.obj Y) ((ringPresheaf O₂).obj Y) := (θ.app Y).hom.toAlgebra
  refine ModuleCat.hom_ext (linearMap_ext_tmul_tmul fun a x y => ?_)
  have h1 : ((ringPresheaf O₂).map f).hom (1 : (ringPresheaf O₂).obj X) = 1 := map_one _
  change ((((ringPresheaf O₂).map f).hom a) ⊗ₜ[(ringPresheaf O₁).obj Y]
          (show A.obj Y from A.map f x)) ⊗ₜ[(ringPresheaf O₂).obj Y]
        ((1 : (ringPresheaf O₂).obj Y) ⊗ₜ[(ringPresheaf O₁).obj Y]
          (show B.obj Y from B.map f y)) =
      ((((ringPresheaf O₂).map f).hom a) ⊗ₜ[(ringPresheaf O₁).obj Y]
          (show A.obj Y from A.map f x)) ⊗ₜ[(ringPresheaf O₂).obj Y]
        ((((ringPresheaf O₂).map f).hom 1) ⊗ₜ[(ringPresheaf O₁).obj Y]
          (show B.obj Y from B.map f y))
  rw [h1]

/-- Extension of scalars of presheaves of modules commutes with tensor products: `O₂ ⊗_{O₁} (A
⊗_{O₁} B) ≅ (O₂ ⊗_{O₁} A) ⊗_{O₂} (O₂ ⊗_{O₁} B)`. -/
def changeOfRingsTensorObjIso :
    changeOfRingsObj θ (A ⊗ B) ≅ (changeOfRingsObj θ A) ⊗ (changeOfRingsObj θ B) :=
  PresheafOfModules.isoMk (changeOfRingsTensorAppIso θ A B)
    fun {_ _} f => changeOfRingsTensorAppIso_naturality θ A B f

end Comparison

/-! ## Naturality in the two module arguments -/

section Naturality

variable {C : Type u} [Category.{v} C] {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : O₁ ⟶ O₂)

/-- The isomorphism `changeOfRingsTensorObjIso` is natural in both modules. -/
theorem changeOfRingsTensorObjIso_naturality
    {A₁ A₂ B₁ B₂ : PresheafOfModules.{w} (ringPresheaf O₁)} (u : A₁ ⟶ A₂) (v : B₁ ⟶ B₂) :
    (changeOfRings θ).map (u ⊗ₘ v) ≫ (changeOfRingsTensorObjIso θ A₂ B₂).hom =
      (changeOfRingsTensorObjIso θ A₁ B₁).hom ≫
        ((changeOfRings θ).map u ⊗ₘ (changeOfRings θ).map v) := by
  refine PresheafOfModules.hom_ext fun X => ?_
  let : Algebra ((ringPresheaf O₁).obj X) ((ringPresheaf O₂).obj X) := (θ.app X).hom.toAlgebra
  let : Algebra (O₁.obj X) ((ringPresheaf O₂).obj X) := (θ.app X).hom.toAlgebra
  refine ModuleCat.hom_ext (linearMap_ext_tmul_tmul fun _ _ _ => ?_)
  rfl

end Naturality

end DCAG.PresheafOfModules.ChangeOfRings

end
