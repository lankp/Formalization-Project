/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Module/DescentData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Descent data for modules along a ring map

Let `A` be an `R`-algebra. A descent datum is an `A`-module `N` with an isomorphism
`N ⊗[R] A ≃ A ⊗[R] N` of `A ⊗[R] A`-modules that satisfies the cocycle condition.

## Main definitions

* `ModuleCat.DescentData`: the category of descent data for modules.
* `ModuleCat.DescentData.Hom`: a morphism of descent data.

## References

* [Stacks Project, Tag 023G](https://stacks.math.columbia.edu/tag/023G)
* [Stacks Project, Tag 03OB](https://stacks.math.columbia.edu/tag/03OB)
* [Stacks Project, Tag 08WX](https://stacks.math.columbia.edu/tag/08WX)
-/

@[expose] public section

universe u v w

noncomputable section

namespace ModuleCat

open CategoryTheory TensorProduct

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

/-- An `A`-module regarded as an `R`-module. -/
abbrev restrictModule (N : ModuleCat.{w} A) : ModuleCat.{w} R :=
  (ModuleCat.restrictScalars (algebraMap R A)).obj N

/-- An `A`-linear map regarded as an `R`-linear map. -/
abbrev restrictHom {N P : ModuleCat.{w} A} (g : N ⟶ P) :
    restrictModule R A N →ₗ[R] restrictModule R A P :=
  ((ModuleCat.restrictScalars (algebraMap R A)).map g).hom

/-- Restricting the identity of an `A`-module gives the identity `R`-linear map. -/
@[simp]
lemma restrictHom_id (N : ModuleCat.{w} A) :
    restrictHom R A (𝟙 N) = LinearMap.id := by ext x; rfl

/-- Restriction of scalars of `A`-linear maps preserves composition. -/
@[simp]
lemma restrictHom_comp {N P Q : ModuleCat.{w} A} (g : N ⟶ P) (h : P ⟶ Q) :
    restrictHom R A (g ≫ h) =
      (restrictHom R A h).comp (restrictHom R A g) := by ext x; rfl

/-- The action of `A` on an `A`-module by `R`-linear maps. -/
def restrictedScalarAction (N : ModuleCat.{w} A) :
    A →ₐ[R] Module.End R (restrictModule R A N) where
  toFun a := restrictHom R A (ModuleCat.ofHom (LinearMap.lsmul A N a))
  map_one' := by
    ext x
    change (1 : A) • (show N from x) = (show N from x)
    exact one_smul A _
  map_mul' a b := by
    ext x
    change (a * b) • (show N from x) = a • b • (show N from x)
    exact mul_smul a b _
  map_zero' := by
    ext x
    change (0 : A) • (show N from x) = 0
    exact zero_smul A _
  map_add' a b := by
    ext x
    change (a + b) • (show N from x) =
      a • (show N from x) + b • (show N from x)
    exact add_smul a b _
  commutes' r := by
    ext x
    change (algebraMap R A r) • (show N from x) = r • x
    simp

/-- The action of `a` on `N` is multiplication by `a`. -/
@[simp]
lemma restrictedScalarAction_apply (N : ModuleCat.{w} A) (a : A)
    (n : restrictModule R A N) :
    (show N from restrictedScalarAction R A N a n) = a • (show N from n) := rfl

/-- The action of `A` on the first factor of `N ⊗[R] A`. -/
def sourceLeftAction (N : ModuleCat.{w} A) :
    A →ₐ[R] Module.End R (restrictModule R A N ⊗[R] A) :=
  (Module.End.rTensorAlgHom R (restrictModule R A N) A).comp
    (restrictedScalarAction R A N)

/-- The action of `A` on the second factor of `N ⊗[R] A`. -/
def sourceRightAction (N : ModuleCat.{w} A) :
    A →ₐ[R] Module.End R (restrictModule R A N ⊗[R] A) :=
  (Module.End.lTensorAlgHom R A (restrictModule R A N)).comp (Algebra.lsmul R R A)

/-- The two actions of `A` on `N ⊗[R] A` commute. -/
lemma source_actions_commute (N : ModuleCat.{w} A) (a b : A) :
    Commute (sourceLeftAction R A N a) (sourceRightAction R A N b) := by
  rw [Commute]; ext n c; rfl

/-- The action of `A ⊗[R] A` on `N ⊗[R] A`. -/
def sourceTensorAction (N : ModuleCat.{w} A) :
    A ⊗[R] A →ₐ[R] Module.End R (restrictModule R A N ⊗[R] A) :=
  Algebra.TensorProduct.lift (sourceLeftAction R A N) (sourceRightAction R A N)
    (source_actions_commute R A N)

/-- The module structure of `N ⊗[R] A` over `A ⊗[R] A`. -/
instance sourceTensorModule (N : ModuleCat.{w} A) :
    Module (A ⊗[R] A) (restrictModule R A N ⊗[R] A) :=
  Module.compHom _ (sourceTensorAction R A N).toRingHom

/-- On `N ⊗[R] A`, `(a ⊗ b) • (n ⊗ c) = (a • n) ⊗ bc`. -/
@[simp]
lemma sourceTensor_smul_tmul (N : ModuleCat.{w} A) (a b c : A)
    (n : restrictModule R A N) :
    (a ⊗ₜ[R] b) • (n ⊗ₜ[R] c) =
      (restrictedScalarAction R A N a n) ⊗ₜ[R] (b * c) := rfl

/-- The action of `A` on the first factor of `A ⊗[R] N`. -/
def targetLeftAction (N : ModuleCat.{w} A) :
    A →ₐ[R] Module.End R (A ⊗[R] restrictModule R A N) :=
  (Module.End.rTensorAlgHom R A (restrictModule R A N)).comp (Algebra.lsmul R R A)

/-- The action of `A` on the second factor of `A ⊗[R] N`. -/
def targetRightAction (N : ModuleCat.{w} A) :
    A →ₐ[R] Module.End R (A ⊗[R] restrictModule R A N) :=
  (Module.End.lTensorAlgHom R (restrictModule R A N) A).comp
    (restrictedScalarAction R A N)

/-- The two actions of `A` on `A ⊗[R] N` commute. -/
lemma target_actions_commute (N : ModuleCat.{w} A) (a b : A) :
    Commute (targetLeftAction R A N a) (targetRightAction R A N b) := by
  rw [Commute]; ext c n; rfl

/-- The action of `A ⊗[R] A` on `A ⊗[R] N`. -/
def targetTensorAction (N : ModuleCat.{w} A) :
    A ⊗[R] A →ₐ[R] Module.End R (A ⊗[R] restrictModule R A N) :=
  Algebra.TensorProduct.lift (targetLeftAction R A N) (targetRightAction R A N)
    (target_actions_commute R A N)

/-- The module structure of `A ⊗[R] N` over `A ⊗[R] A`. -/
instance targetTensorModule (N : ModuleCat.{w} A) :
    Module (A ⊗[R] A) (A ⊗[R] restrictModule R A N) :=
  Module.compHom _ (targetTensorAction R A N).toRingHom

/-- On `A ⊗[R] N`, `(a ⊗ b) • (c ⊗ n) = ac ⊗ (b • n)`. -/
@[simp]
lemma targetTensor_smul_tmul (N : ModuleCat.{w} A) (a b c : A)
    (n : restrictModule R A N) :
    (a ⊗ₜ[R] b) • (c ⊗ₜ[R] n) =
      (a * c) ⊗ₜ[R] (restrictedScalarAction R A N b n) := rfl

/-- The actions of `R` and `A ⊗[R] A` on `N ⊗[R] A` are compatible. -/
instance sourceTensor_isScalarTower (N : ModuleCat.{w} A) :
    IsScalarTower R (A ⊗[R] A) (restrictModule R A N ⊗[R] A) :=
  IsScalarTower.of_algebraMap_smul (fun r x ↦ by
    induction x with
    | add x y hx hy => simp_all
    | tmul n a =>
      rw [show algebraMap R (A ⊗[R] A) r = algebraMap R A r ⊗ₜ[R] 1 from rfl,
        sourceTensor_smul_tmul, one_mul]
      change (restrictedScalarAction R A N (algebraMap R A r) n) ⊗ₜ[R] a =
        (r • n) ⊗ₜ[R] a
      congr 1)

/-- The actions of `R` and `A ⊗[R] A` on `A ⊗[R] N` are compatible. -/
instance targetTensor_isScalarTower (N : ModuleCat.{w} A) :
    IsScalarTower R (A ⊗[R] A) (A ⊗[R] restrictModule R A N) :=
  IsScalarTower.of_algebraMap_smul (fun r x ↦ by
    induction x with
    | add x y hx hy => simp_all
    | tmul a n =>
      rw [show algebraMap R (A ⊗[R] A) r = algebraMap R A r ⊗ₜ[R] 1 from rfl,
        targetTensor_smul_tmul]
      rw [show restrictedScalarAction R A N 1 n = n from
        LinearMap.congr_fun ((restrictedScalarAction R A N).map_one) n]
      change ((algebraMap R A r) * a) ⊗ₜ[R] n = r • (a ⊗ₜ[R] n)
      exact congrArg (fun z : A ↦ z ⊗ₜ[R] n) (Algebra.smul_def r a).symm)

/-- The pullback `φ₀₁` of an isomorphism `N ⊗[R] A ≃ A ⊗[R] N` to the triple tensor product. -/
def transition01 (N : ModuleCat.{w} A)
    (e : (restrictModule R A N ⊗[R] A) ≃ₗ[A ⊗[R] A]
      (A ⊗[R] restrictModule R A N)) :
    ((restrictModule R A N ⊗[R] A) ⊗[R] A) →ₗ[R]
      ((A ⊗[R] restrictModule R A N) ⊗[R] A) :=
  (e.toLinearMap.restrictScalars R).rTensor A

/-- The pullback `φ₁₂` of an isomorphism `N ⊗[R] A ≃ A ⊗[R] N` to the triple tensor product. -/
def transition12 (N : ModuleCat.{w} A)
    (e : (restrictModule R A N ⊗[R] A) ≃ₗ[A ⊗[R] A]
      (A ⊗[R] restrictModule R A N)) :
    ((A ⊗[R] restrictModule R A N) ⊗[R] A) →ₗ[R]
      ((A ⊗[R] A) ⊗[R] restrictModule R A N) :=
  (TensorProduct.assoc R A A (restrictModule R A N)).symm.toLinearMap.comp
    (((e.toLinearMap.restrictScalars R).lTensor A).comp
      (TensorProduct.assoc R A (restrictModule R A N) A).toLinearMap)

/-- The pullback `φ₀₂` of an isomorphism `N ⊗[R] A ≃ A ⊗[R] N` to the triple tensor product. -/
def transition02 (N : ModuleCat.{w} A)
    (e : (restrictModule R A N ⊗[R] A) ≃ₗ[A ⊗[R] A]
      (A ⊗[R] restrictModule R A N)) :
    ((restrictModule R A N ⊗[R] A) ⊗[R] A) →ₗ[R]
      ((A ⊗[R] A) ⊗[R] restrictModule R A N) :=
  (TensorProduct.rightComm R A (restrictModule R A N) A).toLinearMap.comp
    (((e.toLinearMap.restrictScalars R).rTensor A).comp
      (TensorProduct.rightComm R (restrictModule R A N) A A).toLinearMap)

/-- A descent datum for modules along `R → A`: an `A`-module with an isomorphism of its two
pullbacks to `A ⊗[R] A` such that `φ₁₂ ∘ φ₀₁ = φ₀₂`. -/
@[stacks 023G "descent data", stacks 08WX "cocycle condition", stacks 03OB "ring map"]
structure DescentData where
  /-- The underlying `A`-module. -/
  module : ModuleCat.{w} A
  /-- The isomorphism of the two pullbacks. -/
  transition : (restrictModule R A module ⊗[R] A) ≃ₗ[A ⊗[R] A]
    (A ⊗[R] restrictModule R A module)
  /-- The cocycle condition on the triple tensor product. -/
  cocycle : (transition12 R A module transition).comp (transition01 R A module transition) =
    transition02 R A module transition

namespace DescentData

/-- The isomorphism of a descent datum as an `R`-linear one. -/
def transitionRestrictScalars (D : DescentData.{u, v, w} R A) :
    (restrictModule R A D.module ⊗[R] A) ≃ₗ[R]
      (A ⊗[R] restrictModule R A D.module) :=
  D.transition.restrictScalars R

/-- The map `transitionRestrictScalars` has the values of the isomorphism of the descent datum. -/
@[simp]
lemma transitionRestrictScalars_apply (D : DescentData.{u, v, w} R A)
    (x : restrictModule R A D.module ⊗[R] A) :
    D.transitionRestrictScalars R A x = D.transition x := rfl

/-- A morphism of descent data: an `A`-linear map that commutes with the isomorphisms. -/
@[stacks 023G "morphisms", ext]
structure Hom (D E : DescentData.{u, v, w} R A) where
  /-- The underlying `A`-linear map. -/
  hom : D.module ⟶ E.module
  /-- It commutes with the isomorphisms of the descent data. -/
  comm : (E.transition.toLinearMap.restrictScalars R).comp
      ((restrictHom R A hom).rTensor A) =
    ((restrictHom R A hom).lTensor A).comp
      (D.transition.toLinearMap.restrictScalars R)

/-- The identity of a descent datum. -/
def Hom.id (D : DescentData.{u, v, w} R A) : Hom R A D D where
  hom := 𝟙 D.module
  comm := by simp [restrictHom_id]

/-- The composite of morphisms of descent data. -/
def Hom.comp {D E F : DescentData.{u, v, w} R A}
    (g : Hom R A D E) (h : Hom R A E F) : Hom R A D F where
  hom := g.hom ≫ h.hom
  comm := by
    rw [restrictHom_comp, LinearMap.rTensor_comp, LinearMap.lTensor_comp,
      ← LinearMap.comp_assoc, h.comm, LinearMap.comp_assoc, g.comm, ← LinearMap.comp_assoc]

/-- Identities and composition of morphisms of descent data. -/
instance : CategoryTheory.CategoryStruct (DescentData.{u, v, w} R A) where
  Hom := Hom R A
  id := Hom.id R A
  comp := Hom.comp R A

/-- The category of descent data for modules along `R → A`. -/
instance : CategoryTheory.Category (DescentData.{u, v, w} R A) where
  id_comp g := by apply Hom.ext; exact Category.id_comp g.hom
  comp_id g := by apply Hom.ext; exact Category.comp_id g.hom
  assoc g h k := by apply Hom.ext; exact Category.assoc g.hom h.hom k.hom

end DescentData

end ModuleCat
