/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/TensorFunctorUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Preliminaries.CommutativeAlgebra.Flat.LinearFunctorFlatComparison

/-!
# Linear functors on flat modules, with values in another universe

Let `Φ : ModuleCat.{uA} A ⥤ ModuleCat.{max uA w} A` be an `A`-linear functor that preserves filtered
colimits.

## Main definitions

* `DCAG.FlatDevissage.tensorLeftFunctor`: the functor `P ⊗_A -` from `ModuleCat.{v} A` to
  `ModuleCat.{max v w} A` for `P : Type w`.
* `DCAG.FlatDevissage.internalHomFunctor`, `DCAG.FlatDevissage.tensorLeftAdjunction`: the functor
  `P →ₗ[A] -` and its left adjoint `P ⊗_A -` in one universe.
* `DCAG.FlatDevissage.tensorComparisonUniv`: the natural map `Φ(A) ⊗_A M ⟶ Φ(M)`,
  `x ⊗ m ↦ Φ(a ↦ a • m)(x)`.

## Main results

* `DCAG.FlatDevissage.isIso_tensorComparisonUniv_app_of_flat`: this map is an isomorphism for flat
  `M`.

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
* [Stacks Project, Tag 058G](https://stacks.math.columbia.edu/tag/058G)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

namespace DCAG.FlatDevissage

universe uA w v j j'

variable {A : Type uA} [CommRing A]

/-- For `P` an `A`-module in `Type w` this is the functor `M ↦ P ⊗[A] M` from `A`-modules in
`Type v` to `A`-modules in `Type (max v w)`, which is where the tensor product lives. -/
def tensorLeftFunctor (P : ModuleCat.{w} A) : ModuleCat.{v} A ⥤ ModuleCat.{max v w} A where
  obj M := ModuleCat.of A (P ⊗[A] M)
  map u := ModuleCat.ofHom (LinearMap.lTensor P u.hom)
  map_id M := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x m ↦ ?_)
    simp
  map_comp u u' := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x m ↦ ?_)
    simp

/-- The functor `tensorLeftFunctor P` sends `u : M ⟶ N` to the map `x ⊗ m ↦ x ⊗ u m`. -/
@[simp]
theorem tensorLeftFunctor_map_tmul (P : ModuleCat.{w} A) {M N : ModuleCat.{v} A} (u : M ⟶ N)
    (x : P) (m : M) :
    ((tensorLeftFunctor P).map u).hom (x ⊗ₜ[A] m) = x ⊗ₜ[A] u.hom m :=
  rfl

/-- Tensoring on the left is an additive functor. -/
instance tensorLeftFunctor_additive (P : ModuleCat.{w} A) :
    (tensorLeftFunctor.{uA, w, v} P).Additive where
  map_add {_ _ u u'} := ModuleCat.hom_ext (LinearMap.lTensor_add P u.hom u'.hom)

/-- Tensoring on the left is an `A`-linear functor. -/
instance tensorLeftFunctor_linear (P : ModuleCat.{w} A) :
    Functor.Linear A (tensorLeftFunctor.{uA, w, v} P) where
  map_smul {_ _ u a} := ModuleCat.hom_ext (LinearMap.lTensor_smul P a u.hom)

/-- If `P` and `N` are `A`-modules in `Type v` then so is `P →ₗ[A] N`; this is the functor
`N ↦ (P →ₗ[A] N)`, which is right adjoint to tensoring with `P`. -/
def internalHomFunctor (P : ModuleCat.{v} A) : ModuleCat.{v} A ⥤ ModuleCat.{v} A where
  obj N := ModuleCat.of A (P →ₗ[A] N)
  map u := ModuleCat.ofHom
    { toFun := fun f ↦ u.hom ∘ₗ f
      map_add' := fun f g ↦ by ext x; simp
      map_smul' := fun a f ↦ by ext x; simp }
  map_id N := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  map_comp u u' := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- Tensoring with `P` is left adjoint to the internal hom out of `P`, when the module universe is
the universe of `P`. The hom equivalence is the universal property of the tensor product,
`TensorProduct.lift` and `TensorProduct.curry`. -/
def tensorLeftAdjunction (P : ModuleCat.{v} A) :
    tensorLeftFunctor.{uA, v, v} P ⊣ internalHomFunctor P :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ ModuleCat.ofHom (TensorProduct.curry f.hom).flip
          invFun := fun g ↦ ModuleCat.ofHom (TensorProduct.lift g.hom.flip)
          left_inv := fun _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
          right_inv := fun _ ↦
            ModuleCat.hom_ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl) }
      homEquiv_naturality_left_symm := fun _ _ ↦
        ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
      homEquiv_naturality_right := fun _ _ ↦
        ModuleCat.hom_ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl) }

/-- Tensoring with a module in the ambient module universe preserves all colimits, being a left
adjoint. -/
theorem preservesColimitsOfSize_tensorLeftFunctor_self (P : ModuleCat.{v} A) :
    PreservesColimitsOfSize.{j, j'} (tensorLeftFunctor.{uA, v, v} P) :=
  (tensorLeftAdjunction P).leftAdjoint_preservesColimits

/-- Colimits in `ModuleCat` are reflected by the forgetful functor to abelian groups, and the
universe lift of abelian groups preserves colimits of arbitrary size. -/
theorem preservesColimitsOfSize_moduleCat_uliftFunctor :
    PreservesColimitsOfSize.{v, v} (ModuleCat.uliftFunctor.{w, v} A) where
  preservesColimitsOfShape {J _} := by
    have : PreservesColimitsOfShape J
        (ModuleCat.uliftFunctor.{w, v} A ⋙ forget₂ (ModuleCat.{max v w} A) AddCommGrpCat) := by
      change PreservesColimitsOfShape J
        (forget₂ (ModuleCat.{v} A) AddCommGrpCat ⋙ AddCommGrpCat.uliftFunctor.{w, v})
      infer_instance
    exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget₂ _ AddCommGrpCat)

/-- Tensoring across universes is a universe lift followed by tensoring inside one universe. -/
def tensorLeftFunctorUliftIso (P : ModuleCat.{w} A) :
    tensorLeftFunctor.{uA, w, v} P ≅
      ModuleCat.uliftFunctor.{w, v} A ⋙
        tensorLeftFunctor.{uA, max v w, max v w} (ModuleCat.of A (ULift.{v, w} P)) :=
  NatIso.ofComponents
    (fun _ ↦ (TensorProduct.congr ULift.moduleEquiv.symm ULift.moduleEquiv.symm).toModuleIso)
    fun _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)

/-- Tensoring on the left with a fixed module preserves all colimits of size `v`, where `v` is the
module universe of its source. In particular, it preserves filtered colimits of that size. -/
instance preservesColimitsOfSize_tensorLeftFunctor (P : ModuleCat.{w} A) :
    PreservesColimitsOfSize.{v, v} (tensorLeftFunctor.{uA, w, v} P) := by
  have : PreservesColimitsOfSize.{v, v} (ModuleCat.uliftFunctor.{w, v} A) :=
    preservesColimitsOfSize_moduleCat_uliftFunctor
  have : PreservesColimitsOfSize.{v, v}
      (tensorLeftFunctor.{uA, max v w, max v w} (ModuleCat.of A (ULift.{v, w} P))) :=
    preservesColimitsOfSize_tensorLeftFunctor_self _
  exact preservesColimits_of_natIso (tensorLeftFunctorUliftIso P).symm

variable (Φ : ModuleCat.{uA} A ⥤ ModuleCat.{max uA w} A) [Φ.Additive] [Functor.Linear A Φ]

/-- The `A`-linear map `M →ₗ[A] (Φ(A) →ₗ[A] Φ(M))` sending `m` to `Φ(spanHom m)`.  Additivity and
homogeneity in `m` come from `DCAG.FlatDevissage.spanHom_add` and
`DCAG.FlatDevissage.spanHom_smul` together with the `A`-linearity of `Φ`. -/
def tensorComparisonUnivMap (M : ModuleCat.{uA} A) :
    M →ₗ[A] (Φ.obj (unitModule A) →ₗ[A] Φ.obj M) where
  toFun m := (Φ.map (spanHom m)).hom
  map_add' m n := by rw [spanHom_add, Φ.map_add, ModuleCat.hom_add]
  map_smul' a m := by rw [spanHom_smul, Φ.map_smul, ModuleCat.hom_smul, RingHom.id_apply]

/-- The canonical map `Φ(A) ⊗_A M ⟶ Φ(M)` across universes, the component of
`DCAG.FlatDevissage.tensorComparisonUniv` at `M`. It sends `x ⊗ m` to `Φ(spanHom m)(x)`. -/
def tensorComparisonUnivApp (M : ModuleCat.{uA} A) :
    (tensorLeftFunctor (Φ.obj (unitModule A))).obj M ⟶ Φ.obj M :=
  ModuleCat.ofHom (TensorProduct.lift (tensorComparisonUnivMap Φ M).flip)

/-- The map `tensorComparisonUnivApp Φ M` sends `x ⊗ m` to `Φ(spanHom m)(x)`. -/
@[simp]
theorem tensorComparisonUnivApp_tmul (M : ModuleCat.{uA} A) (x : Φ.obj (unitModule A)) (m : M) :
    (tensorComparisonUnivApp Φ M).hom (x ⊗ₜ[A] m) = (Φ.map (spanHom m)).hom x :=
  rfl

/-- The canonical map `Φ(A) ⊗_A - ⟶ Φ` across universes, as a natural transformation out of
`DCAG.FlatDevissage.tensorLeftFunctor`. Naturality is the identity
`spanHom m ≫ u = spanHom (u m)`. -/
def tensorComparisonUniv : tensorLeftFunctor (Φ.obj (unitModule A)) ⟶ Φ where
  app := tensorComparisonUnivApp Φ
  naturality M N u := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x m ↦ ?_)
    change (Φ.map (spanHom (u.hom m))).hom x = (Φ.map u).hom ((Φ.map (spanHom m)).hom x)
    simp [← spanHom_comp, Φ.map_comp]

/-- The component of `tensorComparisonUniv Φ` at `M` is `tensorComparisonUnivApp Φ M`. -/
@[simp]
theorem tensorComparisonUniv_app (M : ModuleCat.{uA} A) :
    (tensorComparisonUniv Φ).app M = tensorComparisonUnivApp Φ M :=
  rfl

/-- The isomorphism `Φ(A) ⊗_A A ≅ Φ(A)`. -/
def tensorComparisonUnivUnitIso :
    (tensorLeftFunctor (Φ.obj (unitModule A))).obj (unitModule A) ≅ Φ.obj (unitModule A) :=
  (TensorProduct.rid A (Φ.obj (unitModule A))).toModuleIso

/-- Indeed `spanHom a = a • 𝟙`, and an `A`-linear functor sends that to `a • 𝟙`, so the formula
`x ⊗ a ↦ Φ(spanHom a)(x)` reads `x ⊗ a ↦ a • x`. -/
theorem tensorComparisonUniv_app_unit :
    (tensorComparisonUniv Φ).app (unitModule A) = (tensorComparisonUnivUnitIso Φ).hom := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun x a ↦ ?_)
  change (Φ.map (spanHom (M := unitModule A) a)).hom x
      = TensorProduct.rid A (Φ.obj (unitModule A)) (x ⊗ₜ[A] a)
  rw [spanHom_unit, Φ.map_smul, Φ.map_id, TensorProduct.rid_tmul]
  simp

/-- The comparison is invertible at the free module of rank one. -/
instance isIso_tensorComparisonUniv_app_unit :
    IsIso ((tensorComparisonUniv Φ).app (unitModule A)) := by
  rw [tensorComparisonUniv_app_unit]
  infer_instance

/-- The map `Φ(A) ⊗_A M ⟶ Φ(M)` is an isomorphism for flat `M`. -/
theorem isIso_tensorComparisonUniv_app_of_flat
    [PreservesFilteredColimitsOfSize.{uA, uA} Φ] (M : ModuleCat.{uA} A) [Module.Flat A M] :
    IsIso ((tensorComparisonUniv Φ).app M) :=
  isIso_app_of_flat (tensorComparisonUniv Φ) (isIso_tensorComparisonUniv_app_unit Φ) M

end DCAG.FlatDevissage
