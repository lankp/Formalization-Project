/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/TensorBaseChange/ModelTensor.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Preliminaries.MoreOnAlgebra.BaseChange.TorIndependence.PushoutBaseChange
public import Preliminaries.MoreOnAlgebra.MapHomologicalComplexMonoidal

/-!
# The model complex of a tensor product

For complexes `P`, `N` of `A`-modules, the model map of `P ⊗_A N` is `A' ⊗_A P` tensored with the
model map of `N`, through the projection formula `(B₀ ⊗_A P) ⊗_{B₀} Z ≅ (A' ⊗_A P) ⊗_{A'} Z` and
the monoidality of base change `A' ⊗_A (P ⊗_A N) ≅ (A' ⊗_A P) ⊗_{A'} (A' ⊗_A N)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct ChangeOfRings

universe u

namespace RingTheory.TorIndependence

section BaseChangeTensor

variable (C D : Type u) [CommRing C] [CommRing D] [Algebra C D]

/-- Base change `D ⊗_C -` preserves small colimits. -/
instance : PreservesColimitsOfSize.{0, 0} (baseChangeFunctor C D) :=
  preservesColimits_of_natIso (baseChangeIsoExtendScalars C D).symm

/-- Base change is monoidal: `D ⊗_C (X ⊗_C Y) ≅ (D ⊗_C X) ⊗_D (D ⊗_C Y)`. -/
def bcTensorEquiv (X Y : ModuleCat.{u} C) :
    (baseChangeFunctor C D).obj (X ⊗ Y) ≃ₗ[D]
      ((baseChangeFunctor C D).obj X ⊗ (baseChangeFunctor C D).obj Y : ModuleCat.{u} D) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange C D X Y

/-- Induction on `D ⊗_C (X ⊗_C Y)`: it suffices to treat the elements `d ⊗ (x ⊗ y)`. -/
private theorem induction_on_tmul_tmul_right {X Y : Type u} [AddCommGroup X] [Module C X]
    [AddCommGroup Y] [Module C Y] {motive : D ⊗[C] (X ⊗[C] Y) → Prop} (t : D ⊗[C] (X ⊗[C] Y))
    (add : ∀ t t', motive t → motive t' → motive (t + t'))
    (tmul : ∀ d x y, motive (d ⊗ₜ[C] (x ⊗ₜ[C] y))) : motive t := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => exact add _ _ ht ht'
  | tmul d z =>
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => simpa [TensorProduct.tmul_add] using add _ _ hz hz'
    | tmul x y => exact tmul d x y

/-- The isomorphism `D ⊗_C (X ⊗_C Y) ≃ (D ⊗_C X) ⊗_D (D ⊗_C Y)` is natural in `X`. -/
theorem distribBaseChange_naturality_left {X X' Y : Type u} [AddCommGroup X] [Module C X]
    [AddCommGroup X'] [Module C X'] [AddCommGroup Y] [Module C Y] (f : X →ₗ[C] X')
    (t : D ⊗[C] (X ⊗[C] Y)) :
    TensorProduct.AlgebraTensorModule.distribBaseChange C D X' Y
        ((f.rTensor Y).baseChange D t) =
      LinearMap.rTensor _ (f.baseChange D)
        (TensorProduct.AlgebraTensorModule.distribBaseChange C D X Y t) := by
  induction t using induction_on_tmul_tmul_right with
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul d x y => rfl

/-- The isomorphism `D ⊗_C (X ⊗_C Y) ≃ (D ⊗_C X) ⊗_D (D ⊗_C Y)` is natural in `Y`. -/
theorem distribBaseChange_naturality_right {X Y Y' : Type u} [AddCommGroup X] [Module C X]
    [AddCommGroup Y] [Module C Y] [AddCommGroup Y'] [Module C Y'] (g : Y →ₗ[C] Y')
    (t : D ⊗[C] (X ⊗[C] Y)) :
    TensorProduct.AlgebraTensorModule.distribBaseChange C D X Y'
        ((g.lTensor X).baseChange D t) =
      LinearMap.lTensor _ (g.baseChange D)
        (TensorProduct.AlgebraTensorModule.distribBaseChange C D X Y t) := by
  induction t using induction_on_tmul_tmul_right with
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul d x y => rfl

/-- The comparison `D ⊗_C (X ⊗_C Y) ≅ (D ⊗_C X) ⊗_D (D ⊗_C Y)`, as an isomorphism. -/
def bcTensorIso (X Y : ModuleCat.{u} C) :
    (baseChangeFunctor C D).obj (((curriedTensor (ModuleCat.{u} C)).obj X).obj Y) ≅
      ((curriedTensor (ModuleCat.{u} D)).obj ((baseChangeFunctor C D).obj X)).obj
        ((baseChangeFunctor C D).obj Y) :=
  (bcTensorEquiv C D X Y).toModuleIso

variable (M N : CochainComplex (ModuleCat.{u} C) ℤ)

/-- Base change of a total tensor complex: `D ⊗_C (M ⊗_C N) ≅ (D ⊗_C M) ⊗_D (D ⊗_C N)` for complexes
`M`, `N` of `C`-modules. -/
def bcComplexTensorIso :
    ((baseChangeFunctor C D).mapHomologicalComplex (ComplexShape.up ℤ)).obj (M ⊗ N) ≅
      ((baseChangeFunctor C D).mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⊗
        ((baseChangeFunctor C D).mapHomologicalComplex (ComplexShape.up ℤ)).obj N :=
  CategoryTheory.Functor.mapBifunctorTotalIso (curriedTensor (ModuleCat.{u} C))
    (curriedTensor (ModuleCat.{u} D)) (baseChangeFunctor C D) (baseChangeFunctor C D)
    (baseChangeFunctor C D) (bcTensorIso C D)
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    (fun f Y ↦ by ext t; exact distribBaseChange_naturality_left C D f.hom t)
    (fun X _ _ g ↦ by ext t; exact distribBaseChange_naturality_right C D g.hom t) M N

/-- On the summand `D ⊗_C (M^p ⊗_C N^q)`, the forward map of `bcComplexTensorIso` is
`bcTensorIso` followed by the inclusion of `(D ⊗_C M^p) ⊗_D (D ⊗_C N^q)`. -/
@[reassoc]
theorem ι_bcComplexTensorIso_hom (p q n : ℤ)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n) :
    (baseChangeFunctor C D).map (HomologicalComplex.ιMapBifunctor M N
        (curriedTensor (ModuleCat.{u} C)) (ComplexShape.up ℤ) p q n h) ≫
      (bcComplexTensorIso C D M N).hom.f n =
    (bcTensorIso C D (M.X p) (N.X q)).hom ≫
      HomologicalComplex.ιMapBifunctor
        (((baseChangeFunctor C D).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
        (((baseChangeFunctor C D).mapHomologicalComplex (ComplexShape.up ℤ)).obj N)
        (curriedTensor (ModuleCat.{u} D)) (ComplexShape.up ℤ) p q n h :=
  CategoryTheory.Functor.ι_mapBifunctorTotalIso_hom (curriedTensor (ModuleCat.{u} C))
    (curriedTensor (ModuleCat.{u} D)) (baseChangeFunctor C D) (baseChangeFunctor C D)
    (baseChangeFunctor C D) (bcTensorIso C D)
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    _ _ M N p q n h

end BaseChangeTensor

section Projection

variable {R A R' A' R₀ : Type u}
  [CommRing R] [CommRing A] [CommRing R'] [CommRing A'] [CommRing R₀]
  [Algebra R A] [Algebra R R'] [Algebra R A'] [Algebra A A'] [Algebra R' A']
  [IsScalarTower R A A'] [IsScalarTower R R' A']
  [Algebra R R₀] [Algebra R₀ R'] [IsScalarTower R R₀ R']

attribute [local instance] Algebra.TensorProduct.rightAlgebra

local notation "B₀" => A ⊗[R] R₀

variable (X : Type u) [AddCommGroup X] [Module A X] (W : ModuleCat.{u} A')

/-- For an `A`-module `X`, the functor `W ↦ (A' ⊗_A X) ⊗_{A'} W` preserves zero morphisms. -/
instance (X : ModuleCat.{u} A) :
    ((baseChangeFunctor A A' ⋙ curriedTensor (ModuleCat.{u} A')).obj X).PreservesZeroMorphisms :=
  inferInstanceAs (((curriedTensor (ModuleCat.{u} A')).obj
    ((baseChangeFunctor A A').obj X)).PreservesZeroMorphisms)

/-- The bifunctor `(X, W) ↦ (A' ⊗_A X) ⊗_{A'} W` preserves zero morphisms in `X`. -/
instance : (baseChangeFunctor A A' ⋙ curriedTensor (ModuleCat.{u} A')).PreservesZeroMorphisms :=
  inferInstance

end Projection

end RingTheory.TorIndependence

namespace RingTheory.TorIndependence

section TensorModel

variable {R A R' A' R₀ : Type u}
  [CommRing R] [CommRing A] [CommRing R'] [CommRing A'] [CommRing R₀]
  [Algebra R A] [Algebra R R'] [Algebra R A'] [Algebra A A'] [Algebra R' A']
  [IsScalarTower R A A'] [IsScalarTower R R' A']
  [Algebra R R₀] [Algebra R₀ R'] [IsScalarTower R R₀ R']

attribute [local instance] Algebra.TensorProduct.rightAlgebra

local notation "B₀" => A ⊗[R] R₀

end TensorModel

end RingTheory.TorIndependence
