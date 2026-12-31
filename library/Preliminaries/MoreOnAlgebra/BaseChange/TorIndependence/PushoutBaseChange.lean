/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/PushoutBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.MoreOnAlgebra.TotalComplexTransport

/-!
# Base change along a pushout square of rings

Let `A` and `R₀` be `R`-algebras and `B₀ = A ⊗_R R₀`. For an `A`-module `X` and an `R₀`-module `W`,
`(B₀ ⊗_A X) ⊗_{B₀} (B₀ ⊗_{R₀} W) ≅ (R₀ ⊗_R X) ⊗_{R₀} W` over `R₀`, naturally in `X` and `W`. The
same holds for total tensor products of complexes.

## Main definitions

* `RingTheory.TorIndependence.baseChangeFunctor`: the base change `X ↦ D ⊗_C X` along an algebra;
  `baseChangeIsoExtendScalars` identifies it with Mathlib's extension of scalars
* `RingTheory.TorIndependence.baseChangeSwap`: `(A ⊗_R R₀) ⊗_A X ≃ R₀ ⊗_R X` over `R₀`
* `RingTheory.TorIndependence.tensorBaseChangeLinearEquiv`: the isomorphism above
* `RingTheory.TorIndependence.modelBifunctor`: the bifunctor
  `(X, W) ↦ (B₀ ⊗_A X) ⊗_{B₀} (B₀ ⊗_{R₀} W)`
* `RingTheory.TorIndependence.modelComplexRestrictIso`: the isomorphism for complexes
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct ChangeOfRings

universe u

namespace RingTheory.TorIndependence

/-- The base change of modules `X ↦ D ⊗_C X` along an algebra. -/
def baseChangeFunctor (C D : Type u) [CommRing C] [CommRing D] [Algebra C D] :
    ModuleCat.{u} C ⥤ ModuleCat.{u} D where
  obj X := ModuleCat.of D (D ⊗[C] X)
  map f := ModuleCat.ofHom (f.hom.baseChange D)
  map_id X := by ext : 1; exact LinearMap.baseChange_id
  map_comp f g := by ext : 1; exact LinearMap.baseChange_comp f.hom g.hom

/-- Base change along an algebra is an additive functor. -/
instance (C D : Type u) [CommRing C] [CommRing D] [Algebra C D] :
    (baseChangeFunctor C D).Additive where
  map_add {_ _ f g} := by
    ext : 1
    exact LinearMap.baseChange_add f.hom g.hom

section Generic

variable (C D : Type u) [CommRing C] [CommRing D] [Algebra C D]

/-- Morphisms from a base change agree if they agree on pure tensors. -/
theorem baseChangeFunctor_hom_ext {X : ModuleCat.{u} C} {M : ModuleCat.{u} D}
    {φ ψ : (baseChangeFunctor C D).obj X ⟶ M}
    (h : ∀ (d : D) (x : X), φ.hom (d ⊗ₜ[C] x) = ψ.hom (d ⊗ₜ[C] x)) : φ = ψ := by
  ext t
  induction t using TensorProduct.inductionOn with
  | tmul d x => exact h d x
  | add t t' ht ht' =>
    exact (map_add φ.hom _ _).trans ((congrArg₂ (· + ·) ht ht').trans (map_add ψ.hom _ _).symm)

/-- The two `C`-module structures on `D` agree. -/
def algebraRestrictLinearEquiv :
    D ≃ₗ[C] (ModuleCat.restrictScalars (algebraMap C D)).obj (ModuleCat.of D D) where
  toFun d := d
  invFun d := d
  map_add' _ _ := rfl
  map_smul' c d := by
    change c • d = algebraMap C D c * d
    exact Algebra.smul_def c d
  left_inv _ := rfl
  right_inv _ := rfl

/-- The base change `D ⊗_C X` is the extension of scalars of `X`. -/
def baseChangeExtendScalarsLinearEquiv (X : ModuleCat.{u} C) :
    (baseChangeFunctor C D).obj X ≃ₗ[D] (ModuleCat.extendScalars (algebraMap C D)).obj X :=
  let e : D ⊗[C] X ≃+ (ModuleCat.extendScalars (algebraMap C D)).obj X :=
    (TensorProduct.congr (algebraRestrictLinearEquiv C D) (.refl C X)).toAddEquiv
  have he (d : D) (t : D ⊗[C] X) : e (d • t) = d • e t := by
    induction t using TensorProduct.inductionOn with
    | tmul d' x =>
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      exact (ModuleCat.ExtendScalars.smul_tmul (algebraMap C D) d d' x).symm
    | add t t' ht ht' => rw [smul_add, map_add, ht, ht', map_add, smul_add]
  { e with map_smul' := he }

/-- The base change of a module is its extension of scalars. -/
def baseChangeIsoExtendScalarsApp (X : ModuleCat.{u} C) :
    (baseChangeFunctor C D).obj X ≅ (ModuleCat.extendScalars (algebraMap C D)).obj X :=
  (baseChangeExtendScalarsLinearEquiv C D X).toModuleIso

/-- The base change along an algebra is the extension of scalars. -/
def baseChangeIsoExtendScalars :
    baseChangeFunctor C D ≅ ModuleCat.extendScalars (algebraMap C D) :=
  NatIso.ofComponents (baseChangeIsoExtendScalarsApp C D) fun {X Y} f ↦ by
    exact baseChangeFunctor_hom_ext C D fun d x ↦ rfl

end Generic

variable {R A R₀ : Type u} [CommRing R] [CommRing A] [CommRing R₀] [Algebra R A] [Algebra R R₀]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

section Swap

variable (X : Type u) [AddCommGroup X] [Module A X] [Module R X] [IsScalarTower R A X]

/-- The additive isomorphism `(A ⊗_R R₀) ⊗_A X ≃ R₀ ⊗_R X`, `(a ⊗ r) ⊗ x ↦ r ⊗ a x`. -/
def baseChangeSwapAddEquiv : (A ⊗[R] R₀) ⊗[A] X ≃+ R₀ ⊗[R] X :=
  (TensorProduct.comm A (A ⊗[R] R₀) X).toAddEquiv.trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R A A X R₀).toAddEquiv.trans
      (TensorProduct.comm R X R₀).toAddEquiv)

/-- `baseChangeSwapAddEquiv` sends `(a ⊗ r) ⊗ x` to `r ⊗ (a • x)`. -/
theorem baseChangeSwapAddEquiv_tmul (a : A) (r : R₀) (x : X) :
    baseChangeSwapAddEquiv X ((a ⊗ₜ[R] r) ⊗ₜ[A] x) = r ⊗ₜ[R] (a • x) := rfl

/-- The `R₀`-linear isomorphism `(A ⊗_R R₀) ⊗_A X ≃ R₀ ⊗_R X`, `(a ⊗ r) ⊗ x ↦ r ⊗ a x`. -/
def baseChangeSwap : (A ⊗[R] R₀) ⊗[A] X ≃ₗ[R₀] R₀ ⊗[R] X :=
  { baseChangeSwapAddEquiv X with
    map_smul' := fun r t ↦ by
      change baseChangeSwapAddEquiv X (r • t) = r • baseChangeSwapAddEquiv X t
      induction t using TensorProduct.inductionOn with
      | tmul b x =>
        induction b using TensorProduct.inductionOn with
        | tmul a r' =>
          have h : r • (a ⊗ₜ[R] r') = a ⊗ₜ[R] (r * r') := by
            rw [Algebra.smul_def, Algebra.TensorProduct.right_algebraMap_apply,
              Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          rw [TensorProduct.smul_tmul', h, baseChangeSwapAddEquiv_tmul, baseChangeSwapAddEquiv_tmul,
            TensorProduct.smul_tmul', smul_eq_mul]
        | add b b' hb hb' =>
          rw [TensorProduct.add_tmul, smul_add, map_add, hb, hb', map_add, smul_add]
      | add t t' ht ht' => rw [smul_add, map_add, ht, ht', map_add, smul_add] }

end Swap

section Pushout

local notation "B₀" => A ⊗[R] R₀

/-- An `A`-module with its restriction of scalars to `R` is a scalar tower. -/
instance isScalarTower_restrictScalars_algebraMap (X : ModuleCat.{u} A) :
    IsScalarTower R A ((ModuleCat.restrictScalars (algebraMap R A)).obj X) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable (X : ModuleCat.{u} A) (W : ModuleCat.{u} R₀)

/-- The additive isomorphism `(B₀ ⊗_A X) ⊗_{B₀} (B₀ ⊗_{R₀} W) ≃ (R₀ ⊗_R X) ⊗_{R₀} W`. -/
def tensorBaseChangeAddEquiv : (B₀ ⊗[A] X) ⊗[B₀] (B₀ ⊗[R₀] W) ≃+
    (R₀ ⊗[R] ((ModuleCat.restrictScalars (algebraMap R A)).obj X)) ⊗[R₀] W :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R₀ B₀ B₀ (B₀ ⊗[A] X) W).toAddEquiv.trans
    (LinearEquiv.rTensor W
      (baseChangeSwap (R := R) (A := A) (R₀ := R₀)
        ((ModuleCat.restrictScalars (algebraMap R A)).obj X))).toAddEquiv

/-- The value of `tensorBaseChangeAddEquiv` on `((a ⊗ r) ⊗ x) ⊗ (b ⊗ w)`. -/
theorem tensorBaseChangeAddEquiv_tmul (a : A) (r : R₀) (x : X) (b : B₀) (w : W) :
    tensorBaseChangeAddEquiv X W (((a ⊗ₜ[R] r) ⊗ₜ[A] x) ⊗ₜ[B₀] (b ⊗ₜ[R₀] w)) =
      baseChangeSwap (R := R) (A := A) (R₀ := R₀)
        ((ModuleCat.restrictScalars (algebraMap R A)).obj X)
        (b • ((a ⊗ₜ[R] r) ⊗ₜ[A] x)) ⊗ₜ[R₀] w := rfl

/-- The isomorphism `tensorBaseChangeAddEquiv` is `R₀`-linear. -/
theorem tensorBaseChangeAddEquiv_smul (r : R₀) (t : (B₀ ⊗[A] X) ⊗[B₀] (B₀ ⊗[R₀] W)) :
    tensorBaseChangeAddEquiv X W (algebraMap R₀ B₀ r • t) = r • tensorBaseChangeAddEquiv X W t := by
  change (LinearEquiv.rTensor W _) ((TensorProduct.AlgebraTensorModule.cancelBaseChange R₀ B₀ B₀
      (B₀ ⊗[A] X) W) (algebraMap R₀ B₀ r • t)) = r • (LinearEquiv.rTensor W _)
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange R₀ B₀ B₀ (B₀ ⊗[A] X) W) t)
  rw [map_smul, algebraMap_smul, map_smul]

/-- Let `B₀ = A ⊗_R R₀`. For an `A`-module `X` and an `R₀`-module `W`,
`(B₀ ⊗_A X) ⊗_{B₀} (B₀ ⊗_{R₀} W) ≅ (R₀ ⊗_R X) ⊗_{R₀} W` over `R₀`. -/
def tensorBaseChangeLinearEquiv :
    (ModuleCat.restrictScalars (algebraMap R₀ B₀)).obj
        ((baseChangeFunctor A B₀).obj X ⊗ (baseChangeFunctor R₀ B₀).obj W) ≃ₗ[R₀]
      ((baseChangeFunctor R R₀).obj ((ModuleCat.restrictScalars (algebraMap R A)).obj X) ⊗ W :
        ModuleCat.{u} R₀) where
  toFun t := tensorBaseChangeAddEquiv X W t
  invFun t := (tensorBaseChangeAddEquiv X W).symm t
  map_add' := map_add (tensorBaseChangeAddEquiv X W)
  map_smul' := tensorBaseChangeAddEquiv_smul X W
  left_inv := (tensorBaseChangeAddEquiv X W).left_inv
  right_inv := (tensorBaseChangeAddEquiv X W).right_inv

/-- Morphisms from `(B₀ ⊗_A X) ⊗_{B₀} (B₀ ⊗_{R₀} W)` over `R₀` agree if they agree on the elements
`((a ⊗ r) ⊗ x) ⊗ (b ⊗ w)`. -/
theorem tensorBaseChange_hom_ext {X : ModuleCat.{u} A} {W : ModuleCat.{u} R₀}
    {M : ModuleCat.{u} R₀}
    {φ ψ : (ModuleCat.restrictScalars (algebraMap R₀ B₀)).obj
        ((baseChangeFunctor A B₀).obj X ⊗ (baseChangeFunctor R₀ B₀).obj W) ⟶ M}
    (h : ∀ (a : A) (r : R₀) (x : X) (b : B₀) (w : W),
      φ.hom (((a ⊗ₜ[R] r) ⊗ₜ[A] x) ⊗ₜ[B₀] (b ⊗ₜ[R₀] w)) =
        ψ.hom (((a ⊗ₜ[R] r) ⊗ₜ[A] x) ⊗ₜ[B₀] (b ⊗ₜ[R₀] w))) : φ = ψ := by
  ext t
  have ha : ∀ s s', φ.hom s = ψ.hom s → φ.hom s' = ψ.hom s' → φ.hom (s + s') = ψ.hom (s + s') :=
    fun s s' hs hs' ↦ (map_add φ.hom _ _).trans
      ((congrArg₂ (· + ·) hs hs').trans (map_add ψ.hom _ _).symm)
  have hc : ∀ s s', s = s' → φ.hom s' = ψ.hom s' → φ.hom s = ψ.hom s := by
    intro s s' e h'
    rw [e]
    exact h'
  induction t using TensorProduct.inductionOn with
  | add s s' hs hs' => exact ha s s' hs hs'
  | tmul m n =>
    induction m using TensorProduct.inductionOn with
    | add m m' hm hm' => exact hc _ _ (TensorProduct.add_tmul m m' n) (ha _ _ hm hm')
    | tmul c x =>
      induction c using TensorProduct.inductionOn with
      | add c c' hc' hc'' =>
        exact hc _ _ ((congrArg (fun m : (baseChangeFunctor A B₀).obj X ↦ m ⊗ₜ[B₀] n)
          (TensorProduct.add_tmul c c' x)).trans (TensorProduct.add_tmul _ _ n)) (ha _ _ hc' hc'')
      | tmul a r =>
        induction n using TensorProduct.inductionOn with
        | add n n' hn hn' => exact hc _ _ (TensorProduct.tmul_add _ n n') (ha _ _ hn hn')
        | tmul b w => exact h a r x b w

/-- The bifunctor `(X, W) ↦ (B₀ ⊗_A X) ⊗_{B₀} (B₀ ⊗_{R₀} W)`. -/
def modelBifunctor : ModuleCat.{u} A ⥤ ModuleCat.{u} R₀ ⥤ ModuleCat.{u} B₀ :=
  baseChangeFunctor A B₀ ⋙ curriedTensor (ModuleCat.{u} B₀) ⋙
    (Functor.whiskeringLeft _ _ _).obj (baseChangeFunctor R₀ B₀)

/-- `modelBifunctor` preserves zero morphisms in its first variable. -/
instance : (modelBifunctor (R := R) (A := A) (R₀ := R₀)).PreservesZeroMorphisms where
  map_zero X₁ Y₁ := by
    ext W₁ : 2
    exact (congrArg (fun k ↦ k ▷ _) ((baseChangeFunctor A B₀).map_zero X₁ Y₁)).trans
      (MonoidalPreadditive.zero_whiskerRight ..)

/-- `modelBifunctor` preserves zero morphisms in its second variable. -/
instance (X₁ : ModuleCat.{u} A) :
    ((modelBifunctor (R := R) (A := A) (R₀ := R₀)).obj X₁).PreservesZeroMorphisms where
  map_zero W₁ W₂ := (congrArg (_ ◁ ·) ((baseChangeFunctor R₀ B₀).map_zero W₁ W₂)).trans
    (MonoidalPreadditive.whiskerLeft_zero ..)

/-- The restriction of `modelBifunctor` to `R₀` is `(X, W) ↦ (R₀ ⊗_R X) ⊗_{R₀} W`. -/
def modelBifunctorIso (X : ModuleCat.{u} A) (W : ModuleCat.{u} R₀) :
    (ModuleCat.restrictScalars (algebraMap R₀ B₀)).obj
        ((modelBifunctor.obj X).obj W) ≅
      ((curriedTensor (ModuleCat.{u} R₀)).obj
        ((ModuleCat.restrictScalars (algebraMap R A) ⋙ baseChangeFunctor R R₀).obj X)).obj
          ((𝟭 (ModuleCat.{u} R₀)).obj W) :=
  (tensorBaseChangeLinearEquiv X W).toModuleIso

/-- `modelBifunctorIso` is natural in the `A`-module. -/
theorem modelBifunctorIso_naturality_left {X X' : ModuleCat.{u} A} (f : X ⟶ X')
    (W : ModuleCat.{u} R₀) :
    (ModuleCat.restrictScalars (algebraMap R₀ B₀)).map ((modelBifunctor.map f).app W) ≫
        (modelBifunctorIso X' W).hom =
      (modelBifunctorIso X W).hom ≫ ((curriedTensor (ModuleCat.{u} R₀)).map
        ((ModuleCat.restrictScalars (algebraMap R A) ⋙ baseChangeFunctor R R₀).map f)).app
          ((𝟭 (ModuleCat.{u} R₀)).obj W) := by
  refine tensorBaseChange_hom_ext fun a r x b w ↦ ?_
  change baseChangeSwap (R := R) (A := A) (R₀ := R₀)
      ((ModuleCat.restrictScalars (algebraMap R A)).obj X') (b • ((a ⊗ₜ[R] r) ⊗ₜ[A] f x)) ⊗ₜ[R₀] w =
    (LinearMap.lTensor R₀ ((ModuleCat.restrictScalars (algebraMap R A)).map f).hom
      (baseChangeSwap (R := R) (A := A) (R₀ := R₀)
        ((ModuleCat.restrictScalars (algebraMap R A)).obj X) (b • ((a ⊗ₜ[R] r) ⊗ₜ[A] x)))) ⊗ₜ[R₀] w
  rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
  congr 1
  generalize b • (a ⊗ₜ[R] r) = c
  induction c using TensorProduct.inductionOn with
  | tmul a' r' =>
    exact congrArg (fun y : (ModuleCat.restrictScalars (algebraMap R A)).obj X' ↦ r' ⊗ₜ[R] y)
      (map_smul f.hom a' x).symm
  | add c c' hc hc' =>
    rw [TensorProduct.add_tmul, TensorProduct.add_tmul]
    refine (map_add (baseChangeSwap (R := R) (A := A) (R₀ := R₀) _) _ _).trans ?_
    rw [hc, hc']
    exact ((congrArg (LinearMap.lTensor R₀ _)
      (map_add (baseChangeSwap (R := R) (A := A) (R₀ := R₀) _) _ _)).trans (map_add _ _ _)).symm

/-- `modelBifunctorIso` is natural in the `R₀`-module. -/
theorem modelBifunctorIso_naturality_right (X : ModuleCat.{u} A) {W W' : ModuleCat.{u} R₀}
    (g : W ⟶ W') :
    (ModuleCat.restrictScalars (algebraMap R₀ B₀)).map ((modelBifunctor.obj X).map g) ≫
        (modelBifunctorIso X W').hom =
      (modelBifunctorIso X W).hom ≫ ((curriedTensor (ModuleCat.{u} R₀)).obj
        ((ModuleCat.restrictScalars (algebraMap R A) ⋙ baseChangeFunctor R R₀).obj X)).map
          ((𝟭 (ModuleCat.{u} R₀)).map g) :=
  tensorBaseChange_hom_ext fun _ _ _ _ _ ↦ rfl

variable (M : CochainComplex (ModuleCat.{u} A) ℤ) (F : CochainComplex (ModuleCat.{u} R₀) ℤ)

/-- For complexes `M` of `A`-modules and `F` of `R₀`-modules, the total complex of
`(B₀ ⊗_A M) ⊗_{B₀} (B₀ ⊗_{R₀} F)` is over `R₀` that of `(R₀ ⊗_R M) ⊗_{R₀} F`. -/
def modelComplexRestrictIso :
    ((ModuleCat.restrictScalars (algebraMap R₀ B₀)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.mapBifunctor M F (modelBifunctor (R := R)) (ComplexShape.up ℤ)) ≅
      HomologicalComplex.mapBifunctor
        ((ModuleCat.restrictScalars (algebraMap R A) ⋙ baseChangeFunctor R R₀).mapHomologicalComplex
          (ComplexShape.up ℤ) |>.obj M)
        ((𝟭 (ModuleCat.{u} R₀)).mapHomologicalComplex (ComplexShape.up ℤ) |>.obj F)
        (curriedTensor (ModuleCat.{u} R₀)) (ComplexShape.up ℤ) :=
  CategoryTheory.Functor.mapBifunctorTotalIso (modelBifunctor (R := R))
    (curriedTensor (ModuleCat.{u} R₀))
    (ModuleCat.restrictScalars (algebraMap R A) ⋙ baseChangeFunctor R R₀) (𝟭 _)
    (ModuleCat.restrictScalars (algebraMap R₀ B₀)) modelBifunctorIso
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    modelBifunctorIso_naturality_left modelBifunctorIso_naturality_right M F

end Pushout

end RingTheory.TorIndependence
