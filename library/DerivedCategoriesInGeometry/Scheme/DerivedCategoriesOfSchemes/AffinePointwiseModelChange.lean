/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/AffinePointwiseModelChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePointwiseCriterion
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePointwiseLocalization
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.ModelTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.RingTensor
public import Preliminaries.CommutativeAlgebra.Flat.MittagLeffler
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyExact
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Module.Localization.UniversalInjectivity
public import SchemeTheory.MoreOnFlatness.Flattening.LocalizedModuleComp

/-!
# The model of a square of rings under localization

Let `R → A → B`, `R → R' → B` be a square of rings and `R₁ → A₁ → B`, `R₁ → R'₁ → B` a second one,
with compatible localizations `R → R₁`, `A → A₁`, `R₀ → R₀₁`. A model `(R₀, F)` of the first square
localizes to a model `(R₀₁, R₀₁ ⊗_{R₀} F)` of the second, and the model map of the second is the
localization of that of the first.

## Main definitions

* `RingTheory.TorIndependence.modelComplexLocMap`: the localization map of model complexes.

## Main results

* `RingTheory.TorIndependence.modelKappa_modelComplexLocMap`: it is compatible with the model maps.
* `RingTheory.TorIndependence.isLocalizedModule_modelKappa_iff_local`: the cohomology of one model
  map is a localization at the elements that become units in `B` if and only if that of the other
  is.

## References

* [Stacks Project, Tag 0DJ8](https://stacks.math.columbia.edu/tag/0DJ8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct ChangeOfRings
open CochainComplex.DerivedExtensionScalars

universe u

namespace RingTheory.TorIndependence

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] Algebra.TensorProduct.rightAlgebra

section TensorChange

variable {B₀ B₁ : Type u} [CommRing B₀] [CommRing B₁] [Algebra B₀ B₁]

variable (B₀ B₁) in
/-- The unit `Z ⟶ B₁ ⊗_{B₀} Z` of base change, for complexes of `B₀`-modules. -/
def baseChangeUnitComplex (Z : CochainComplex (ModuleCat.{u} B₀) ℤ) :
    Z ⟶ ((ModuleCat.restrictScalars (algebraMap B₀ B₁)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (((baseChangeFunctor B₀ B₁).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Z) where
  f n := ModuleCat.ofHom (X := Z.X n) (Y := (ModuleCat.restrictScalars (algebraMap B₀ B₁)).obj
      ((baseChangeFunctor B₀ B₁).obj (Z.X n)))
    { toFun := fun x ↦ ((1 : B₁) ⊗ₜ[B₀] x : B₁ ⊗[B₀] Z.X n)
      map_add' := fun x y ↦ TensorProduct.tmul_add _ _ _
      map_smul' := fun b x ↦ by
        change ((1 : B₁) ⊗ₜ[B₀] (b • x) : B₁ ⊗[B₀] Z.X n) =
          (algebraMap B₀ B₁ b) • ((1 : B₁) ⊗ₜ[B₀] x : B₁ ⊗[B₀] Z.X n)
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul] }
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun x ↦ rfl)

variable {X Y : CochainComplex (ModuleCat.{u} B₀) ℤ} {X₁ Y₁ : CochainComplex (ModuleCat.{u} B₁) ℤ}
  (eX : ((baseChangeFunctor B₀ B₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj X ≅ X₁)
  (eY : ((baseChangeFunctor B₀ B₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y ≅ Y₁)

/-- The map of complexes `X ⊗_{B₀} Y ⟶ X₁ ⊗_{B₁} Y₁`, `x ⊗ y ↦ eX(1 ⊗ x) ⊗ eY(1 ⊗ y)`, over `B₀`. -/
def tensorChangeMap : X ⊗ Y ⟶ ((ModuleCat.restrictScalars (algebraMap B₀ B₁)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (X₁ ⊗ Y₁) :=
  baseChangeUnitComplex B₀ B₁ (X ⊗ Y) ≫
    ((ModuleCat.restrictScalars (algebraMap B₀ B₁)).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((bcComplexTensorIso B₀ B₁ X Y).hom ≫ MonoidalCategory.tensorHom eX.hom eY.hom)

/-- In degree `(p, q)` the map `tensorChangeMap eX eY` sends `x ⊗ y` to `eX(1 ⊗ x) ⊗ eY(1 ⊗ y)`. -/
theorem tensorChangeMap_ι_apply (p q n : ℤ)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n)
    (x : X.X p) (y : Y.X q) :
    ((tensorChangeMap eX eY).f n).hom ((HomologicalComplex.ιMapBifunctor X Y
        (curriedTensor (ModuleCat.{u} B₀)) (ComplexShape.up ℤ) p q n h).hom (x ⊗ₜ[B₀] y)) =
      (HomologicalComplex.ιMapBifunctor X₁ Y₁ (curriedTensor (ModuleCat.{u} B₁))
        (ComplexShape.up ℤ) p q n h).hom
          ((eX.hom.f p).hom ((1 : B₁) ⊗ₜ[B₀] x) ⊗ₜ[B₁] (eY.hom.f q).hom ((1 : B₁) ⊗ₜ[B₀] y)) := by
  have h1 := congrArg (fun φ ↦ φ.hom ((1 : B₁) ⊗ₜ[B₀] (x ⊗ₜ[B₀] y)))
    (ι_bcComplexTensorIso_hom_assoc B₀ B₁ X Y p q n h
      ((MonoidalCategory.tensorHom eX.hom eY.hom).f n))
  have h2 := congrArg (fun φ ↦ φ.hom (((1 : B₁) ⊗ₜ[B₀] x) ⊗ₜ[B₁] ((1 : B₁) ⊗ₜ[B₀] y)))
    (HomologicalComplex.ι_mapBifunctorMap eX.hom eY.hom (curriedTensor (ModuleCat.{u} B₁))
      (ComplexShape.up ℤ) p q n h)
  exact h1.trans h2

/-- If `B₁` is a localization of `B₀`, the map `tensorChangeMap` is a localization in every degree.
-/
theorem isLocalizedModule_tensorChangeMap (T : Submonoid B₀) [IsLocalization T B₁] (n : ℤ) :
    IsLocalizedModule T ((tensorChangeMap eX eY).f n).hom := by
  let W := (X ⊗ Y).X n
  let e1 : (B₁ ⊗[B₀] W) ≃ₗ[B₀] (ModuleCat.restrictScalars (algebraMap B₀ B₁)).obj
      ((baseChangeFunctor B₀ B₁).obj W) :=
    { toFun := fun t ↦ t
      invFun := fun t ↦ t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun b t ↦ (algebraMap_smul B₁ b t).symm
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : IsLocalizedModule T (e1.toLinearMap ∘ₗ TensorProduct.mk B₀ B₁ W 1) :=
    IsLocalizedModule.of_linearEquiv T _ e1
  let e2 := (asIso ((((ModuleCat.restrictScalars (algebraMap B₀ B₁)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map ((bcComplexTensorIso B₀ B₁ X Y).hom ≫
      MonoidalCategory.tensorHom eX.hom eY.hom)).f n)).toLinearEquiv
  convert IsLocalizedModule.of_linearEquiv T (e1.toLinearMap ∘ₗ TensorProduct.mk B₀ B₁ W 1) e2
    using 1
  exact LinearMap.ext fun x ↦ rfl

end TensorChange

section Cancel

variable {C D C₁ E : Type u} [CommRing C] [CommRing D] [CommRing C₁] [CommRing E]
  [Algebra C D] [Algebra C C₁] [Algebra C E] [Algebra D E] [Algebra C₁ E]
  [IsScalarTower C D E] [IsScalarTower C C₁ E]

/-- `E ⊗_D (D ⊗_C X) ≅ E ⊗_{C₁} X₁` for an identification `C₁ ⊗_C X ≅ X₁`. -/
def cancelBaseChangeEquiv {X : ModuleCat.{u} C} {X₁ : ModuleCat.{u} C₁}
    (e : (baseChangeFunctor C C₁).obj X ≅ X₁) :
    (baseChangeFunctor D E).obj ((baseChangeFunctor C D).obj X) ≃ₗ[E]
      (baseChangeFunctor C₁ E).obj X₁ :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange C D E E X ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange C C₁ E E X).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl E E) e.toLinearEquiv

omit [Algebra C C₁] [Algebra C E] [Algebra C₁ E] [IsScalarTower C D E]
  [IsScalarTower C C₁ E] in
/-- Maps out of `E ⊗_D (D ⊗_C X)` that agree on the elements `y ⊗ (d ⊗ x)` are equal. -/
theorem baseChangeFunctor_hom_ext₂ {X : ModuleCat.{u} C} {M : ModuleCat.{u} E}
    {φ ψ : (baseChangeFunctor D E).obj ((baseChangeFunctor C D).obj X) ⟶ M}
    (h : ∀ (y : E) (d : D) (x : X), φ.hom (y ⊗ₜ[D] (d ⊗ₜ[C] x)) = ψ.hom (y ⊗ₜ[D] (d ⊗ₜ[C] x))) :
    φ = ψ := by
  apply baseChangeFunctor_hom_ext
  intro y t
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' =>
    exact (congrArg φ.hom (TensorProduct.tmul_add y t t')).trans ((map_add φ.hom _ _).trans
      ((congrArg₂ (· + ·) ht ht').trans ((map_add ψ.hom _ _).symm.trans
        (congrArg ψ.hom (TensorProduct.tmul_add y t t').symm))))
  | tmul d x => exact h y d x

/-- `E ⊗_D (D ⊗_C N) ≅ E ⊗_{C₁} N₁` on complexes, for an identification `C₁ ⊗_C N ≅ N₁`. -/
def cancelBaseChangeComplexIso {N : CochainComplex (ModuleCat.{u} C) ℤ}
    {N₁ : CochainComplex (ModuleCat.{u} C₁) ℤ}
    (e : ((baseChangeFunctor C C₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj N ≅ N₁) :
    ((baseChangeFunctor D E).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((baseChangeFunctor C D).mapHomologicalComplex (ComplexShape.up ℤ)).obj N) ≅
      ((baseChangeFunctor C₁ E).mapHomologicalComplex (ComplexShape.up ℤ)).obj N₁ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦ (cancelBaseChangeEquiv (D := D) (E := E)
      ((HomologicalComplex.eval _ _ p).mapIso e)).toModuleIso) (by
    intro p q _
    apply baseChangeFunctor_hom_ext₂
    intro y d x
    have hc := congrArg (fun φ ↦ φ.hom ((1 : C₁) ⊗ₜ[C] x)) (e.hom.comm p q)
    change (d • y) ⊗ₜ[C₁] (N₁.d p q).hom ((e.hom.f p).hom ((1 : C₁) ⊗ₜ[C] x)) =
      (d • y) ⊗ₜ[C₁] (e.hom.f q).hom ((1 : C₁) ⊗ₜ[C] (N.d p q).hom x)
    exact congrArg _ hc)

/-- In degree `p`, `cancelBaseChangeComplexIso e` sends `y ⊗ (d ⊗ x)` to `(d • y) ⊗ e(1 ⊗ x)`. -/
theorem cancelBaseChangeComplexIso_hom_f_tmul {N : CochainComplex (ModuleCat.{u} C) ℤ}
    {N₁ : CochainComplex (ModuleCat.{u} C₁) ℤ}
    (e : ((baseChangeFunctor C C₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj N ≅ N₁)
    (p : ℤ) (y : E) (d : D) (x : N.X p) :
    ((cancelBaseChangeComplexIso (D := D) (E := E) e).hom.f p).hom (y ⊗ₜ[D] (d ⊗ₜ[C] x)) =
      (d • y) ⊗ₜ[C₁] ((e.hom.f p).hom ((1 : C₁) ⊗ₜ[C] x)) :=
  rfl

end Cancel

section ModelElement

variable {R A R' A' R₀ : Type u}
  [CommRing R] [CommRing A] [CommRing R'] [CommRing A'] [CommRing R₀]
  [Algebra R A] [Algebra R R'] [Algebra R A'] [Algebra A A'] [Algebra R' A']
  [IsScalarTower R A A'] [IsScalarTower R R' A']
  [Algebra R R₀] [Algebra R₀ R'] [IsScalarTower R R₀ R']

local notation "B₀" => A ⊗[R] R₀

variable (F : CochainComplex (ModuleCat.{u} R₀) ℤ)
  (ε : F ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R₀) 0).obj (ModuleCat.of R₀ R'))

/-- In degree `(p, 0)` the model map sends `(b ⊗ x) ⊗ (b' ⊗ w)` to `(b' · ε(w) · b) ⊗ x`. -/
theorem modelMapE_ι_tmul (M : CochainComplex (ModuleCat.{u} A) ℤ) (p : ℤ)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, 0) = p)
    (b : B₀) (x : M.X p) (b' : B₀) (w : F.X 0) :
    ((modelMapE (R := R) (A := A) (R' := R') (A' := A') (R₀ := R₀) F ε M).f p).hom
        ((HomologicalComplex.ιMapBifunctor
          (((baseChangeFunctor A B₀).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
          (((baseChangeFunctor R₀ B₀).mapHomologicalComplex (ComplexShape.up ℤ)).obj F)
          (curriedTensor (ModuleCat.{u} B₀)) (ComplexShape.up ℤ) p 0 p h).hom
          ((b ⊗ₜ[A] x) ⊗ₜ[B₀] (b' ⊗ₜ[R₀] w))) =
      ((modelRingMap R A R' A' R₀ b' * algebraMap R' A' (augmentation F ε w) *
        modelRingMap R A R' A' R₀ b) ⊗ₜ[A, algebraMap A A'] x :
          (ModuleCat.extendScalars (algebraMap A A')).obj (M.X p)) := by
  refine (congrArg (fun φ ↦ φ.hom ((b ⊗ₜ[A] x) ⊗ₜ[B₀] (b' ⊗ₜ[R₀] w)))
    (ι_modelMapE (R := R) (A := A) (R' := R') (A' := A') (R₀ := R₀) F ε M p h)).trans ?_
  change (TensorProduct.congr (algebraRestrictLinearEquiv A A') (LinearEquiv.refl A (M.X p)))
      (modelTermAdd (R := R) (A := A) (R' := R') (A' := A') (R₀ := R₀) (M.X p)
        ((b ⊗ₜ[A] x) ⊗ₜ[B₀] (b' ⊗ₜ[R₀] augmentation F ε w))) = _
  exact congrArg (TensorProduct.congr (algebraRestrictLinearEquiv A A')
    (LinearEquiv.refl A (M.X p))) (modelTermAdd_tmul ..)

/-- The model map vanishes in the degrees `(p, q)` with `q ≠ 0`. -/
theorem modelMapE_ι_eq_zero (M : CochainComplex (ModuleCat.{u} A) ℤ) (p q n : ℤ) (hq : q ≠ 0)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n) :
    HomologicalComplex.ιMapBifunctor
        (((baseChangeFunctor A B₀).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
        (((baseChangeFunctor R₀ B₀).mapHomologicalComplex (ComplexShape.up ℤ)).obj F)
        (curriedTensor (ModuleCat.{u} B₀)) (ComplexShape.up ℤ) p q n h ≫
      (modelMapE (R := R) (A := A) (R' := R') (A' := A') (R₀ := R₀) F ε M).f n = 0 :=
  ι_modelMapE_eq_zero (R := R) (A := A) (R' := R') (A' := A') (R₀ := R₀) F ε M p q n hq h

end ModelElement

/-- In the extension of scalars, `c ⊗ m = c • (1 ⊗ m)`. -/
private theorem extendScalars_tmul_eq_smul {A S : Type u} [CommRing A] [CommRing S] [Algebra A S]
    {M : ModuleCat.{u} A} (c : S) (m : M)
    (y : (ModuleCat.extendScalars (algebraMap A S)).obj M)
    (hy : y = (1 : S) ⊗ₜ[A,algebraMap A S] m) :
    (c ⊗ₜ[A, algebraMap A S] m : (ModuleCat.extendScalars (algebraMap A S)).obj M) = c • y := by
  subst hy
  exact congrArg (· ⊗ₜ[A, algebraMap A S] m) (mul_one c).symm

/-- Let `C₁` be the localization of `C` at `T`, `l : M ⟶ M₁` a localization of `C`-modules at `T`
with `M₁` a `C₁`-module, and `g : M₁ ⟶ M₂` linear over `C₁`. For `ρ : C₁ → D`, the map `g` is a
localization at the elements of `C₁` that become units in `D` if and only if `g ∘ l` is one at the
elements of `C` that do. -/
private theorem isLocalizedModule_comp_restrictScalars_iff {C C₁ D : Type u} [CommRing C]
    [CommRing C₁] [CommRing D] [Algebra C C₁] (T : Submonoid C) [IsLocalization T C₁]
    (ρ : C₁ →+* D) {M : ModuleCat.{u} C} {M₁ M₂ : ModuleCat.{u} C₁}
    (l : M ⟶ (ModuleCat.restrictScalars (algebraMap C C₁)).obj M₁)
    (hl : IsLocalizedModule T l.hom) (g : M₁ ⟶ M₂) :
    IsLocalizedModule (IsLocalizedModule.unitsComap ρ) g.hom ↔
      IsLocalizedModule (IsLocalizedModule.unitsComap (ρ.comp (algebraMap C C₁)))
        (l ≫ (ModuleCat.restrictScalars (algebraMap C C₁)).map g).hom := by
  let : Module C M₁ := Module.compHom _ (algebraMap C C₁)
  let : Module C M₂ := Module.compHom _ (algebraMap C C₁)
  have : IsScalarTower C C₁ M₁ := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower C C₁ M₂ := .of_algebraMap_smul fun _ _ ↦ rfl
  have hg := IsLocalizedModule.iff_restrictScalars_unitsComap ρ T g.hom
  have hT : T ≤ IsLocalizedModule.unitsComap (ρ.comp (algebraMap C C₁)) := fun t ht ↦
    (IsLocalization.map_units C₁ (⟨t, ht⟩ : T)).map ρ
  rw [ModuleCat.hom_comp]
  refine ⟨fun h ↦ ?_, fun h ↦ hg.2 (@IsLocalizedModule.of_comp_of_le _ _ _ _ hT _ _ _ _ _ _ _ _ _
    l.hom _ hl h)⟩
  have : IsLocalizedModule (IsLocalizedModule.unitsComap (ρ.comp (algebraMap C C₁)))
      ((ModuleCat.restrictScalars (algebraMap C C₁)).map g).hom := hg.1 h
  exact IsLocalizedModule.comp_of_le T _ hT l.hom _

section Change

variable {R A R' B R₁ A₁ R'₁ R₀ R₀₁ : Type u} [CommRing R] [CommRing A] [CommRing R'] [CommRing B]
  [CommRing R₁] [CommRing A₁] [CommRing R'₁] [CommRing R₀] [CommRing R₀₁]
  [Algebra R A] [Algebra R R'] [Algebra R B] [Algebra A B] [Algebra R' B]
  [IsScalarTower R A B] [IsScalarTower R R' B]
  [Algebra R₁ A₁] [Algebra R₁ R'₁] [Algebra R₁ B] [Algebra A₁ B] [Algebra R'₁ B]
  [IsScalarTower R₁ A₁ B] [IsScalarTower R₁ R'₁ B]
  [Algebra R R₁] [Algebra A A₁] [Algebra R' R'₁] [Algebra R A₁]
  [IsScalarTower R A A₁] [IsScalarTower R R₁ A₁] [IsScalarTower A A₁ B] [IsScalarTower R' R'₁ B]
  [Algebra R R₀] [Algebra R₀ R'] [IsScalarTower R R₀ R']
  [Algebra R₁ R₀₁] [Algebra R₀₁ R'₁] [IsScalarTower R₁ R₀₁ R'₁]
  [Algebra R₀ R₀₁] [Algebra R R₀₁] [IsScalarTower R R₀ R₀₁] [IsScalarTower R R₁ R₀₁]

local notation "B₀" => A ⊗[R] R₀
local notation "B₁" => A₁ ⊗[R₁] R₀₁

local notation "β" => IsLocalization.tensorLocalizationMap R R₁ A A₁ R₀ R₀₁

/-- The ring map `A ⊗_R R₀ → B` is the localization map `A ⊗_R R₀ → A₁ ⊗_{R₁} R₀₁` followed by `A₁
⊗_{R₁} R₀₁ → B`. -/
theorem modelRingMap_tensorLocalizationMap
    (hσ : ∀ x : R₀, algebraMap R₀₁ R'₁ (algebraMap R₀ R₀₁ x) =
      algebraMap R' R'₁ (algebraMap R₀ R' x)) (b : B₀) :
    modelRingMap R₁ A₁ R'₁ B R₀₁ (β b) = modelRingMap R A R' B R₀ b := by
  induction b using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul a r =>
    rw [IsLocalization.tensorLocalizationMap_tmul, modelRingMap_tmul, modelRingMap_tmul, hσ,
      ← IsScalarTower.algebraMap_apply A A₁ B, ← IsScalarTower.algebraMap_apply R' R'₁ B]

variable (R R₁ A A₁ R₀ R₀₁) in
/-- `A₁ ⊗_{R₁} R₀₁` as an algebra over `A ⊗_R R₀`. -/
abbrev modelLocAlgebra : Algebra B₀ B₁ :=
  (IsLocalization.tensorLocalizationMap R R₁ A A₁ R₀ R₀₁).toAlgebra

variable (R₁ A₁ R₀ R₀₁) in
/-- `A₁ ⊗_{R₁} R₀₁` as an algebra over `R₀`. -/
abbrev modelLocAlgebraBase : Algebra R₀ B₁ :=
  ((algebraMap R₀₁ B₁).comp (algebraMap R₀ R₀₁)).toAlgebra

attribute [local instance] modelLocAlgebra modelLocAlgebraBase

/-- The scalar tower `R₀ → R₀₁ → A₁ ⊗_{R₁} R₀₁`. -/
instance : IsScalarTower R₀ R₀₁ B₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The scalar tower `A → A ⊗_R R₀ → A₁ ⊗_{R₁} R₀₁`. -/
instance : IsScalarTower A B₀ B₁ := IsScalarTower.of_algebraMap_eq fun a ↦
  ((IsLocalization.tensorLocalizationMap_tmul ..).trans
    (congrArg (algebraMap A A₁ a ⊗ₜ[R₁] ·) (map_one (algebraMap R₀ R₀₁)))).symm

/-- The scalar tower `R₀ → A ⊗_R R₀ → A₁ ⊗_{R₁} R₀₁`. -/
instance : IsScalarTower R₀ B₀ B₁ := IsScalarTower.of_algebraMap_eq fun r ↦
  ((IsLocalization.tensorLocalizationMap_tmul ..).trans
    (congrArg (· ⊗ₜ[R₁] algebraMap R₀ R₀₁ r) (map_one (algebraMap A A₁)))).symm

variable {N : CochainComplex (ModuleCat.{u} A) ℤ} {N₁ : CochainComplex (ModuleCat.{u} A₁) ℤ}
  (eN : ((baseChangeFunctor A A₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj N ≅ N₁)
  (F : CochainComplex (ModuleCat.{u} R₀) ℤ)

variable (R₀₁) in
/-- The localization map of model complexes `(B₀ ⊗_A N) ⊗_{B₀} (B₀ ⊗_{R₀} F) ⟶ (B₁ ⊗_{A₁} N₁) ⊗_{B₁}
(B₁ ⊗_{R₀₁} (R₀₁ ⊗_{R₀} F))`, where `B₀ = A ⊗_R R₀` and `B₁ = A₁ ⊗_{R₁} R₀₁`. -/
def modelComplexLocMap :
    modelComplex (R := R) A F N ⟶
      ((ModuleCat.restrictScalars (algebraMap B₀ B₁)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (modelComplex (R := R₁) A₁
        (((baseChangeFunctor R₀ R₀₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj F) N₁) :=
  tensorChangeMap (cancelBaseChangeComplexIso (C := A) (D := B₀) (C₁ := A₁) (E := B₁) eN)
    (cancelBaseChangeComplexIso (C := R₀) (D := B₀) (C₁ := R₀₁) (E := B₁) (Iso.refl _))

/-- If `A₁ ⊗_{R₁} R₀₁` is the localization of `A ⊗_R R₀` at `T`, then `modelComplexLocMap` is a
localization at `T` in every degree. -/
theorem isLocalizedModule_modelComplexLocMap (T : Submonoid B₀) [IsLocalization T B₁] (n : ℤ) :
    IsLocalizedModule T ((modelComplexLocMap (R := R) (R₁ := R₁) R₀₁ eN F).f n).hom :=
  isLocalizedModule_tensorChangeMap _ _ T n

/-- In degree `(p, q)` the map `modelComplexLocMap` sends `(b ⊗ x) ⊗ (b' ⊗ w)` to `(β b ⊗ eN(1 ⊗ x))
⊗ (β b' ⊗ (1 ⊗ w))`, where `β : A ⊗_R R₀ → A₁ ⊗_{R₁} R₀₁` is the localization map. -/
theorem modelComplexLocMap_ι_tmul (p q n : ℤ)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n)
    (b : B₀) (x : N.X p) (b' : B₀) (w : F.X q) :
    ((modelComplexLocMap (R := R) (R₁ := R₁) R₀₁ eN F).f n).hom
        ((HomologicalComplex.ιMapBifunctor
          (((baseChangeFunctor A B₀).mapHomologicalComplex (ComplexShape.up ℤ)).obj N)
          (((baseChangeFunctor R₀ B₀).mapHomologicalComplex (ComplexShape.up ℤ)).obj F)
          (curriedTensor (ModuleCat.{u} B₀)) (ComplexShape.up ℤ) p q n h).hom
          ((b ⊗ₜ[A] x) ⊗ₜ[B₀] (b' ⊗ₜ[R₀] w))) =
      (HomologicalComplex.ιMapBifunctor
          (((baseChangeFunctor A₁ B₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj N₁)
          (((baseChangeFunctor R₀₁ B₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (((baseChangeFunctor R₀ R₀₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj F))
          (curriedTensor (ModuleCat.{u} B₁)) (ComplexShape.up ℤ) p q n h).hom
        ((β b ⊗ₜ[A₁] (eN.hom.f p).hom ((1 : A₁) ⊗ₜ[A] x)) ⊗ₜ[B₁]
          (β b' ⊗ₜ[R₀₁] ((1 : R₀₁) ⊗ₜ[R₀] w))) := by
  have h1 := tensorChangeMap_ι_apply
    (cancelBaseChangeComplexIso (C := A) (D := B₀) (C₁ := A₁) (E := B₁) eN)
    (cancelBaseChangeComplexIso (C := R₀) (D := B₀) (C₁ := R₀₁) (E := B₁)
      (Iso.refl (((baseChangeFunctor R₀ R₀₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj F)))
    p q n h (b ⊗ₜ[A] x) (b' ⊗ₜ[R₀] w)
  have h2 := congrArg₂ (fun s t : B₁ ↦ (HomologicalComplex.ιMapBifunctor
      (((baseChangeFunctor A₁ B₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj N₁)
      (((baseChangeFunctor R₀₁ B₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((baseChangeFunctor R₀ R₀₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj F))
      (curriedTensor (ModuleCat.{u} B₁)) (ComplexShape.up ℤ) p q n h).hom
        ((s ⊗ₜ[A₁] (eN.hom.f p).hom ((1 : A₁) ⊗ₜ[A] x)) ⊗ₜ[B₁]
          (t ⊗ₜ[R₀₁] ((1 : R₀₁) ⊗ₜ[R₀] w))))
    (Algebra.algebraMap_eq_smul_one b).symm (Algebra.algebraMap_eq_smul_one b').symm
  rw [cancelBaseChangeComplexIso_hom_f_tmul, cancelBaseChangeComplexIso_hom_f_tmul] at h1
  exact h1.trans h2

/-- The ring map `A ⊗_R R₀ → B` of the first square is the one of the second square composed with
the localization map. -/
private theorem modelRingMap_eq_comp_algebraMap
    (hσ : ∀ x : R₀, algebraMap R₀₁ R'₁ (algebraMap R₀ R₀₁ x) =
      algebraMap R' R'₁ (algebraMap R₀ R' x)) :
    modelRingMap R A R' B R₀ = (modelRingMap R₁ A₁ R'₁ B R₀₁).comp (algebraMap B₀ B₁) :=
  RingHom.ext fun b ↦ (modelRingMap_tensorLocalizationMap hσ b).symm

omit [Algebra R R'] [Algebra R B] [Algebra A B] [Algebra R' B] [IsScalarTower R A B]
  [IsScalarTower R R' B] [Algebra R₁ A₁] [Algebra R₁ R'₁] [Algebra R₁ B] [Algebra A₁ B]
  [Algebra R'₁ B] [IsScalarTower R₁ A₁ B] [IsScalarTower R₁ R'₁ B] [Algebra R R₁] [Algebra A A₁]
  [Algebra R' R'₁] [Algebra R A₁] [IsScalarTower R A A₁] [IsScalarTower R R₁ A₁]
  [IsScalarTower A A₁ B] [IsScalarTower R' R'₁ B] [Algebra R₀ R'] [IsScalarTower R R₀ R']
  [Algebra R₁ R₀₁] [Algebra R₀₁ R'₁] [IsScalarTower R₁ R₀₁ R'₁] [Algebra R₀ R₀₁] [Algebra R R₀₁]
  [IsScalarTower R R₀ R₀₁] [IsScalarTower R R₁ R₀₁] in
/-- Maps out of `(B₀ ⊗_A X) ⊗_{B₀} (B₀ ⊗_{R₀} W)` that agree on the elements `(b ⊗ x) ⊗ (b' ⊗ w)`
are equal. -/
theorem baseChangeTensor_hom_ext {X : ModuleCat.{u} A} {W : ModuleCat.{u} R₀} {M : ModuleCat.{u} B₀}
    {φ ψ : (baseChangeFunctor A B₀).obj X ⊗ (baseChangeFunctor R₀ B₀).obj W ⟶ M}
    (h : ∀ (b : B₀) (x : X) (b' : B₀) (w : W),
      φ.hom ((b ⊗ₜ[A] x) ⊗ₜ[B₀] (b' ⊗ₜ[R₀] w)) = ψ.hom ((b ⊗ₜ[A] x) ⊗ₜ[B₀] (b' ⊗ₜ[R₀] w))) :
    φ = ψ := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun s t ↦ ?_
  have key : ∀ z z' : ((baseChangeFunctor A B₀).obj X ⊗ (baseChangeFunctor R₀ B₀).obj W :
      ModuleCat.{u} B₀), z = z' →
      φ.hom z' = ψ.hom z' → φ.hom z = ψ.hom z := fun z z' e h' ↦ e ▸ h'
  induction s using TensorProduct.inductionOn with
  | add s s' hs hs' =>
    exact key _ _ (TensorProduct.add_tmul s s' t) ((map_add φ.hom _ _).trans
      ((congrArg₂ (· + ·) hs hs').trans (map_add ψ.hom _ _).symm))
  | tmul b x =>
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' =>
      exact key _ _ (TensorProduct.tmul_add _ t t') ((map_add φ.hom _ _).trans
        ((congrArg₂ (· + ·) ht ht').trans (map_add ψ.hom _ _).symm))
    | tmul b' w => exact h b x b' w

variable {Z : CochainComplex (ModuleCat.{u} B) ℤ}
  (ε : F ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R₀) 0).obj (ModuleCat.of R₀ R'))
  (ε₁ : ((baseChangeFunctor R₀ R₀₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj F ⟶
    (CochainComplex.singleFunctor (ModuleCat.{u} R₀₁) 0).obj (ModuleCat.of R₀₁ R'₁))
  (α : ((ModuleCat.extendScalars (algebraMap A B)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj N ⟶ Z)
  (α₁ : ((ModuleCat.extendScalars (algebraMap A₁ B)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj N₁ ⟶ Z)

/-- The two model maps agree on the elements `(b ⊗ x) ⊗ (b' ⊗ w)`. -/
private theorem modelMapE_ι_tmul_eq
    (hσ : ∀ x : R₀, algebraMap R₀₁ R'₁ (algebraMap R₀ R₀₁ x) =
      algebraMap R' R'₁ (algebraMap R₀ R' x))
    (hε : ∀ w : F.X 0, augmentation _ ε₁ ((1 : R₀₁) ⊗ₜ[R₀] w) =
      algebraMap R' R'₁ (augmentation F ε w))
    (hα : ∀ i (m : N.X i), (α₁.f i).hom ((1 : B) ⊗ₜ[A₁, algebraMap A₁ B]
      (eN.hom.f i).hom ((1 : A₁) ⊗ₜ[A] m)) = (α.f i).hom ((1 : B) ⊗ₜ[A, algebraMap A B] m))
    (p q n : ℤ)
    (hpq : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n)
    (b : B₀) (x : N.X p) (b' : B₀) (w : F.X q) :
    (α₁.f n).hom (((modelMapE (R := R₁) (A := A₁) (R' := R'₁) (A' := B) (R₀ := R₀₁) _ ε₁
        N₁).f n).hom ((HomologicalComplex.ιMapBifunctor _ _ (curriedTensor (ModuleCat.{u} B₁))
          (ComplexShape.up ℤ) p q n hpq).hom
            ((β b ⊗ₜ[A₁] (eN.hom.f p).hom ((1 : A₁) ⊗ₜ[A] x)) ⊗ₜ[B₁]
              (β b' ⊗ₜ[R₀₁] ((1 : R₀₁) ⊗ₜ[R₀] w))))) =
      (α.f n).hom (((modelMapE (R := R) (A := A) (R' := R') (A' := B) (R₀ := R₀) F ε N).f n).hom
        ((HomologicalComplex.ιMapBifunctor _ _ (curriedTensor (ModuleCat.{u} B₀))
          (ComplexShape.up ℤ) p q n hpq).hom ((b ⊗ₜ[A] x) ⊗ₜ[B₀] (b' ⊗ₜ[R₀] w)))) := by
  by_cases hq : q = 0
  · subst hq
    obtain rfl : n = p := by simpa using hpq.symm
    have e1 := modelMapE_ι_tmul (R := R₁) (A := A₁) (R' := R'₁) (A' := B) (R₀ := R₀₁) _ ε₁ N₁ n
      hpq (β b) ((eN.hom.f n).hom ((1 : A₁) ⊗ₜ[A] x)) (β b') ((1 : R₀₁) ⊗ₜ[R₀] w)
    have e2 := modelMapE_ι_tmul (R := R) (A := A) (R' := R') (A' := B) (R₀ := R₀) F ε N n
      hpq b x b' w
    refine (congrArg (α₁.f n).hom e1).trans (Eq.trans ?_ (congrArg (α.f n).hom e2).symm)
    rw [hε, modelRingMap_tensorLocalizationMap hσ, modelRingMap_tensorLocalizationMap hσ,
      ← IsScalarTower.algebraMap_apply R' R'₁ B]
    set c := modelRingMap R A R' B R₀ b' * algebraMap R' B (augmentation F ε w) *
      modelRingMap R A R' B R₀ b
    let y₁ : (ModuleCat.extendScalars (algebraMap A₁ B)).obj (N₁.X n) :=
      (1 : B) ⊗ₜ[A₁, algebraMap A₁ B] (eN.hom.f n).hom ((1 : A₁) ⊗ₜ[A] x)
    let y : (ModuleCat.extendScalars (algebraMap A B)).obj (N.X n) :=
      (1 : B) ⊗ₜ[A, algebraMap A B] x
    have t1 := extendScalars_tmul_eq_smul c _ y₁ rfl
    have t2 := extendScalars_tmul_eq_smul c _ y rfl
    refine (congrArg (α₁.f n).hom t1).trans (Eq.trans ?_ (congrArg (α.f n).hom t2).symm)
    rw [map_smul, map_smul, hα]
  · have h1 := congrArg (fun ψ ↦ ψ.hom ((β b ⊗ₜ[A₁] (eN.hom.f p).hom ((1 : A₁) ⊗ₜ[A] x)) ⊗ₜ[B₁]
        (β b' ⊗ₜ[R₀₁] ((1 : R₀₁) ⊗ₜ[R₀] w))))
      (modelMapE_ι_eq_zero (R := R₁) (A := A₁) (R' := R'₁) (A' := B) (R₀ := R₀₁) _ ε₁ N₁ p q n
        hq hpq)
    have h2 := congrArg (fun ψ ↦ ψ.hom ((b ⊗ₜ[A] x) ⊗ₜ[B₀] (b' ⊗ₜ[R₀] w)))
      (modelMapE_ι_eq_zero (R := R) (A := A) (R' := R') (A' := B) (R₀ := R₀) F ε N p q n hq hpq)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
    refine (congrArg (α₁.f n).hom h1).trans (Eq.trans ?_ (congrArg (α.f n).hom h2).symm)
    exact (map_zero (α₁.f n).hom).trans (map_zero (α.f n).hom).symm

/-- The model map of the first square is `modelComplexLocMap` followed by the model map of the
second. -/
theorem modelKappa_modelComplexLocMap
    (hσ : ∀ x : R₀, algebraMap R₀₁ R'₁ (algebraMap R₀ R₀₁ x) =
      algebraMap R' R'₁ (algebraMap R₀ R' x))
    (hε : ∀ w : F.X 0, augmentation _ ε₁ ((1 : R₀₁) ⊗ₜ[R₀] w) =
      algebraMap R' R'₁ (augmentation F ε w))
    (hα : ∀ i (m : N.X i), (α₁.f i).hom ((1 : B) ⊗ₜ[A₁, algebraMap A₁ B]
      (eN.hom.f i).hom ((1 : A₁) ⊗ₜ[A] m)) = (α.f i).hom ((1 : B) ⊗ₜ[A, algebraMap A B] m))
    (n : ℤ) (z : (modelComplex (R := R) A F N).X n) :
    ((modelKappa (R := R₁) (A := A₁) (R' := R'₁) (A' := B) (R₀ := R₀₁) ε₁ N₁ Z α₁).f n).hom
        (((modelComplexLocMap (R := R) (R₁ := R₁) R₀₁ eN F).f n).hom z) =
      ((modelKappa (R := R) (A := A) (R' := R') (A' := B) (R₀ := R₀) ε N Z α).f n).hom z := by
  let φ : modelComplex (R := R) A F N ⟶ _ := modelComplexLocMap (R := R) (R₁ := R₁) R₀₁ eN F ≫
    ((ModuleCat.restrictScalars (algebraMap B₀ B₁)).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (modelKappa (R := R₁) (A := A₁) (R' := R'₁) (A' := B) (R₀ := R₀₁) ε₁ N₁ Z α₁)
  have hρ := modelRingMap_eq_comp_algebraMap (R := R) (A := A) (R' := R') (B := B) (R₁ := R₁)
    (A₁ := A₁) (R'₁ := R'₁) (R₀ := R₀) (R₀₁ := R₀₁) hσ
  have key : φ.f n ≫ (ModuleCat.restrictScalarsComp'App (algebraMap B₀ B₁)
      (modelRingMap R₁ A₁ R'₁ B R₀₁) (modelRingMap R A R' B R₀) hρ (Z.X n)).inv =
      (modelKappa (R := R) (A := A) (R' := R') (A' := B) (R₀ := R₀) ε N Z α).f n := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q hpq
    apply baseChangeTensor_hom_ext
    intro b x b' w
    simp only [φ, ModuleCat.hom_comp, LinearMap.comp_apply, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f]
    rw [modelComplexLocMap_ι_tmul (R := R) (R₁ := R₁) (R₀₁ := R₀₁) eN F p q n hpq b x b' w]
    exact modelMapE_ι_tmul_eq (R := R) (R₁ := R₁) (R₀₁ := R₀₁) eN F ε ε₁ α α₁ hσ hε hα p q n hpq
      b x b' w
  exact congrArg (fun ψ ↦ ψ.hom z) key

/-- Cohomology in the derived category commutes with restriction of scalars along `B₀ ⟶ B₁`. -/
abbrev derivedHomologyRestrictScalarsIso (n : ℤ) (Y : CochainComplex (ModuleCat.{u} B₁) ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} B₀) n).obj
        (DerivedCategory.Q.obj
          (((ModuleCat.restrictScalars (algebraMap B₀ B₁)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Y)) ≅
      (ModuleCat.restrictScalars (algebraMap B₀ B₁)).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} B₁) n).obj (DerivedCategory.Q.obj Y)) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} B₀) n).mapIso
      (((ModuleCat.restrictScalars (algebraMap B₀ B₁)).mapDerivedCategoryFactors.app Y).symm) ≪≫
    ((ModuleCat.restrictScalars (algebraMap B₀ B₁)).mapDerivedCategoryHomologyIso n).app
      (DerivedCategory.Q.obj Y)

/-- `derivedHomologyRestrictScalarsIso` is natural in the complex. -/
theorem derivedHomologyRestrictScalarsIso_naturality (n : ℤ)
    {Y Y' : CochainComplex (ModuleCat.{u} B₁) ℤ} (f : Y ⟶ Y') :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} B₀) n).map (DerivedCategory.Q.map
        (((ModuleCat.restrictScalars (algebraMap B₀ B₁)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map f)) ≫
        (derivedHomologyRestrictScalarsIso (R := R) (R₁ := R₁) (A := A)
          (A₁ := A₁) (R₀ := R₀) (R₀₁ := R₀₁) n Y').hom =
      (derivedHomologyRestrictScalarsIso (R := R) (R₁ := R₁) (A := A) (A₁ := A₁) (R₀ := R₀)
        (R₀₁ := R₀₁) n Y).hom ≫ (ModuleCat.restrictScalars (algebraMap B₀ B₁)).map
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} B₁) n).map
            (DerivedCategory.Q.map f)) := by
  have n1 := ((ModuleCat.restrictScalars (algebraMap B₀ B₁)).mapDerivedCategoryHomologyIso
    n).hom.naturality (DerivedCategory.Q.map f)
  have n2 :=
    ((ModuleCat.restrictScalars (algebraMap B₀ B₁)).mapDerivedCategoryFactors).inv.naturality f
  dsimp only [Functor.comp_map] at n1 n2
  dsimp only [derivedHomologyRestrictScalarsIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_inv, Iso.app_hom]
  have n2' := congrArg (DerivedCategory.homologyFunctor (ModuleCat.{u} B₀) n).map n2
  simp only [Functor.map_comp] at n2'
  simp only [Category.assoc]
  rw [← n1, reassoc_of% n2']

variable (Z) in
/-- Restriction of scalars of a complex along `A₁ ⊗_{R₁} R₀₁ → B` and then along
`A ⊗_R R₀ → A₁ ⊗_{R₁} R₀₁` is restriction of scalars along `A ⊗_R R₀ → B`. -/
private def restrictScalarsModelIso
    (hσ : ∀ x : R₀, algebraMap R₀₁ R'₁ (algebraMap R₀ R₀₁ x) =
      algebraMap R' R'₁ (algebraMap R₀ R' x)) :
    ((ModuleCat.restrictScalars (algebraMap B₀ B₁)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.restrictScalars (modelRingMap R₁ A₁ R'₁ B R₀₁)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj Z) ≅
      ((ModuleCat.restrictScalars (modelRingMap R A R' B R₀)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Z :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (ModuleCat.restrictScalarsComp'App (algebraMap B₀ B₁)
      (modelRingMap R₁ A₁ R'₁ B R₀₁) (modelRingMap R A R' B R₀)
      (modelRingMap_eq_comp_algebraMap hσ) (Z.X i)).symm)
    (fun _ _ _ ↦ rfl)

/-- The model map of the first square is the composite of `modelComplexLocMap` with the model map of
the second. -/
private theorem modelKappa_eq_comp
    (hσ : ∀ x : R₀, algebraMap R₀₁ R'₁ (algebraMap R₀ R₀₁ x) =
      algebraMap R' R'₁ (algebraMap R₀ R' x))
    (hε : ∀ w : F.X 0, augmentation _ ε₁ ((1 : R₀₁) ⊗ₜ[R₀] w) =
      algebraMap R' R'₁ (augmentation F ε w))
    (hα : ∀ i (m : N.X i), (α₁.f i).hom ((1 : B) ⊗ₜ[A₁, algebraMap A₁ B]
      (eN.hom.f i).hom ((1 : A₁) ⊗ₜ[A] m)) = (α.f i).hom ((1 : B) ⊗ₜ[A, algebraMap A B] m)) :
    modelKappa (R := R) (A := A) (R' := R') (A' := B) (R₀ := R₀) ε N Z α =
      modelComplexLocMap (R := R) (R₁ := R₁) R₀₁ eN F ≫
        ((ModuleCat.restrictScalars (algebraMap B₀ B₁)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map
          (modelKappa (R := R₁) (A := A₁) (R' := R'₁) (A' := B) (R₀ := R₀₁) ε₁ N₁ Z α₁) ≫
        (restrictScalarsModelIso (R := R) (A := A) (R₁ := R₁) (A₁ := A₁) Z hσ).hom := by
  ext i z
  exact (modelKappa_modelComplexLocMap (R := R) (R₁ := R₁) (R₀₁ := R₀₁) eN F ε ε₁ α α₁ hσ hε hα
    i z).symm

/-- If `a = l ≫ k ≫ i` and `k` corresponds to `g` under isomorphisms `e₁`, `e₂`, then
`a = (l ≫ e₁) ≫ g ≫ e₂⁻¹ ≫ i`. -/
private theorem eq_comp_of_comm {C : Type*} [Category C] {X₀ X₁ X₂ X₃ Y₁ Y₂ : C} {a : X₀ ⟶ X₃}
    {l : X₀ ⟶ X₁} {k : X₁ ⟶ X₂} {i : X₂ ⟶ X₃} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) {g : Y₁ ⟶ Y₂}
    (ha : a = l ≫ k ≫ i) (hk : k ≫ e₂.hom = e₁.hom ≫ g) :
    a = (l ≫ e₁.hom) ≫ g ≫ e₂.inv ≫ i := by
  rw [ha, (Iso.eq_comp_inv e₂).2 hk]
  simp only [Category.assoc]

variable (R₀₁) in
/-- If `A₁ ⊗_{R₁} R₀₁` is the localization of `A ⊗_R R₀` at `T`, then `modelComplexLocMap` induces a
localization at `T` on cohomology in the derived category. -/
private theorem isLocalizedModule_homology_modelComplexLocMap (T : Submonoid B₀)
    [IsLocalization T B₁] (n : ℤ) :
    IsLocalizedModule T ((DerivedCategory.homologyFunctor (ModuleCat.{u} B₀) n).map
      (DerivedCategory.Q.map (modelComplexLocMap (R := R) (R₁ := R₁) R₀₁ eN F)) ≫
      (derivedHomologyRestrictScalarsIso (R := R) (R₁ := R₁) (A := A) (A₁ := A₁) (R₀ := R₀)
        (R₀₁ := R₀₁) n (modelComplex (R := R₁) A₁ (((baseChangeFunctor R₀ R₀₁).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj F) N₁)).hom).hom := by
  rw [ModuleCat.hom_comp]
  refine (IsLocalizedModule.comp_iff_of_bijective_left _ _
    (Iso.toLinearEquiv _).bijective).2 ?_
  exact (isLocalizedModule_homologyFunctor_map_Q_iff T _ n).2
    (CochainComplex.isLocalizedModule_homologyMap T _
      (isLocalizedModule_modelComplexLocMap (R := R) (R₁ := R₁) (R₀₁ := R₀₁) eN F T) n)

/-- If `A₁ ⊗_{R₁} R₀₁` is the localization of `A ⊗_R R₀` at `T`, the cohomology of the model map of
the first square is a localization at `T`, followed by the cohomology of the model map of the second
square and by an isomorphism. -/
private theorem exists_homology_modelKappa_eq
    (hσ : ∀ x : R₀, algebraMap R₀₁ R'₁ (algebraMap R₀ R₀₁ x) =
      algebraMap R' R'₁ (algebraMap R₀ R' x))
    (hε : ∀ w : F.X 0, augmentation _ ε₁ ((1 : R₀₁) ⊗ₜ[R₀] w) =
      algebraMap R' R'₁ (augmentation F ε w))
    (hα : ∀ i (m : N.X i), (α₁.f i).hom ((1 : B) ⊗ₜ[A₁, algebraMap A₁ B]
      (eN.hom.f i).hom ((1 : A₁) ⊗ₜ[A] m)) = (α.f i).hom ((1 : B) ⊗ₜ[A, algebraMap A B] m))
    (T : Submonoid B₀) [IsLocalization T B₁] (n : ℤ) :
    ∃ (l : (DerivedCategory.homologyFunctor (ModuleCat.{u} B₀) n).obj (DerivedCategory.Q.obj
          (modelComplex (R := R) A F N)) ⟶
        (ModuleCat.restrictScalars (algebraMap B₀ B₁)).obj
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} B₁) n).obj (DerivedCategory.Q.obj
            (modelComplex (R := R₁) A₁ (((baseChangeFunctor R₀ R₀₁).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj F) N₁))))
      (e : (ModuleCat.restrictScalars (algebraMap B₀ B₁)).obj
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} B₁) n).obj (DerivedCategory.Q.obj
            (((ModuleCat.restrictScalars (modelRingMap R₁ A₁ R'₁ B R₀₁)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj Z))) ⟶
        (DerivedCategory.homologyFunctor (ModuleCat.{u} B₀) n).obj (DerivedCategory.Q.obj
          (((ModuleCat.restrictScalars (modelRingMap R A R' B R₀)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Z))),
      IsLocalizedModule T l.hom ∧ Function.Bijective e.hom ∧
      (DerivedCategory.homologyFunctor (ModuleCat.{u} B₀) n).map (DerivedCategory.Q.map
        (modelKappa (R := R) (A := A) (R' := R') (A' := B) (R₀ := R₀) ε N Z α)) =
      l ≫ (ModuleCat.restrictScalars (algebraMap B₀ B₁)).map
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} B₁) n).map (DerivedCategory.Q.map
          (modelKappa (R := R₁) (A := A₁) (R' := R'₁) (A' := B) (R₀ := R₀₁) ε₁ N₁ Z α₁))) ≫ e := by
  let G := DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} B₀) n
  let ιZ := (restrictScalarsModelIso (R := R) (A := A) (R' := R') (R₁ := R₁) (A₁ := A₁)
    (R'₁ := R'₁) (R₀ := R₀) (R₀₁ := R₀₁) Z hσ).hom
  let eZ := derivedHomologyRestrictScalarsIso (R := R) (R₁ := R₁) (A := A) (A₁ := A₁) (R₀ := R₀)
    (R₀₁ := R₀₁) n
    (((ModuleCat.restrictScalars (modelRingMap R₁ A₁ R'₁ B R₀₁)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Z)
  refine ⟨_, eZ.inv ≫ G.map ιZ, isLocalizedModule_homology_modelComplexLocMap R₀₁ eN F T n,
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance, ?_⟩
  exact eq_comp_of_comm _ eZ
    ((congrArg G.map (modelKappa_eq_comp (R := R) (R₁ := R₁) (R₀₁ := R₀₁) eN F ε ε₁ α α₁
      hσ hε hα)).trans ((G.map_comp _ _).trans (congrArg (_ ≫ ·) (G.map_comp _ _))))
    (derivedHomologyRestrictScalarsIso_naturality (R := R) (R₁ := R₁) (A := A) (A₁ := A₁)
      (R₀ := R₀) (R₀₁ := R₀₁) n
      (modelKappa (R := R₁) (A := A₁) (R' := R'₁) (A' := B) (R₀ := R₀₁) ε₁ N₁ Z α₁))

/-- Let `R → R₁`, `A → A₁`, `R₀ → R₀₁` be localizations compatible with the two squares. The
cohomology of the model map of the second square is a localization at the elements that become units
in `B` if and only if that of the first is. -/
theorem isLocalizedModule_modelKappa_iff_local (U : Submonoid R) [IsLocalization U R₁]
    (W : Submonoid A) [IsLocalization W A₁] (Zs : Submonoid R₀) [IsLocalization Zs R₀₁]
    (hσ : ∀ x : R₀, algebraMap R₀₁ R'₁ (algebraMap R₀ R₀₁ x) =
      algebraMap R' R'₁ (algebraMap R₀ R' x))
    (hε : ∀ w : F.X 0, augmentation _ ε₁ ((1 : R₀₁) ⊗ₜ[R₀] w) =
      algebraMap R' R'₁ (augmentation F ε w))
    (hα : ∀ i (m : N.X i), (α₁.f i).hom ((1 : B) ⊗ₜ[A₁, algebraMap A₁ B]
      (eN.hom.f i).hom ((1 : A₁) ⊗ₜ[A] m)) = (α.f i).hom ((1 : B) ⊗ₜ[A, algebraMap A B] m))
    (n : ℤ) :
    IsLocalizedModule (IsLocalizedModule.unitsComap (modelRingMap R₁ A₁ R'₁ B R₀₁))
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} B₁) n).map (DerivedCategory.Q.map
        (modelKappa (R := R₁) (A := A₁) (R' := R'₁) (A' := B) (R₀ := R₀₁) ε₁ N₁ Z α₁))).hom ↔
    IsLocalizedModule (IsLocalizedModule.unitsComap (modelRingMap R A R' B R₀))
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} B₀) n).map (DerivedCategory.Q.map
        (modelKappa (R := R) (A := A) (R' := R') (A' := B) (R₀ := R₀) ε N Z α))).hom := by
  let T := IsLocalization.tensorSubmonoid (R := R) A R₀ W Zs
  have : IsLocalization T B₁ := IsLocalization.isLocalization_tensorLocalizationMap U W Zs
  have hU := congrArg IsLocalizedModule.unitsComap (modelRingMap_eq_comp_algebraMap (R := R)
    (A := A) (R' := R') (B := B) (R₁ := R₁) (A₁ := A₁) (R'₁ := R'₁) (R₀ := R₀) (R₀₁ := R₀₁) hσ)
  obtain ⟨l, e, hl, he, h⟩ := exists_homology_modelKappa_eq (R := R) (R₁ := R₁) (R₀₁ := R₀₁)
    eN F ε ε₁ α α₁ hσ hε hα T n
  rw [h, hU, ← Category.assoc, ModuleCat.hom_comp,
    IsLocalizedModule.comp_iff_of_bijective_left _ _ he]
  exact isLocalizedModule_comp_restrictScalars_iff T _ _ hl _

end Change

end RingTheory.TorIndependence
