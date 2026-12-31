/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/TensorRightSplitUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The tensor product with a module, for a ring in an independent universe

Mathlib's `MonoidalCategory.tensorRight` needs a ring in the universe of the modules.

## Main definitions

* `ModuleCat.tensorRightSplit`: the functor `N ↦ N ⊗ M`.
* `ModuleCat.ihomSplit`: the functor `N ↦ (M →ₗ[R] N)`.
* `ModuleCat.tensorHomAdjunctionSplit`: their adjunction.
-/

@[expose] public section

universe m w

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace ModuleCat

variable {R : Type w} [CommRing R]

/-- The functor `N ↦ N ⊗ M` on `R`-modules. -/
noncomputable def tensorRightSplit (M : ModuleCat.{m} R) :
    ModuleCat.{m} R ⥤ ModuleCat.{m} R where
  obj N := ModuleCat.of R (N ⊗[R] M)
  map {_ _} f := ofHom (LinearMap.rTensor M f.hom)
  map_id _ :=
    ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
  map_comp {_ _ _} _ _ :=
    ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl

/-- The functor `N ↦ N ⊗ M` sends `f` to the map `n ⊗ x ↦ f n ⊗ x`. -/
@[simp]
lemma tensorRightSplit_map_tmul {M N N' : ModuleCat.{m} R} (f : N ⟶ N') (n : N) (x : M) :
    (tensorRightSplit M).map f (n ⊗ₜ[R] x) = f n ⊗ₜ[R] x := rfl

/-- The functor `N ↦ (M →ₗ[R] N)` on `R`-modules. -/
noncomputable def ihomSplit (M : ModuleCat.{m} R) :
    ModuleCat.{m} R ⥤ ModuleCat.{m} R where
  obj N := ModuleCat.of R (M →ₗ[R] N)
  map {_ N'} g := ofHom
    { toFun := fun h ↦ g.hom ∘ₗ h
      map_add' := fun h₁ h₂ ↦ by ext x; simp
      map_smul' := fun r h ↦ by ext x; simp }
  map_id N := by
    apply ModuleCat.hom_ext
    ext h x
    rfl
  map_comp {N₁ N₂ N₃} f g := by
    apply ModuleCat.hom_ext
    ext h x
    rfl

/-- The functor `N ↦ N ⊗ M` is left adjoint to `N ↦ (M →ₗ[R] N)`. -/
noncomputable def tensorHomAdjunctionSplit (M : ModuleCat.{m} R) :
    tensorRightSplit M ⊣ ihomSplit M :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N P ↦
        { toFun := fun φ ↦ ofHom (TensorProduct.curry φ.hom)
          invFun := fun ψ ↦ ofHom (TensorProduct.lift ψ.hom)
          left_inv := fun φ ↦
            ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
          right_inv := fun ψ ↦ by
            apply ModuleCat.hom_ext
            ext n x
            rfl }
      homEquiv_naturality_left_symm := fun {N N' P} f g ↦
        ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
      homEquiv_naturality_right := fun {N P P'} f g ↦ by
        apply ModuleCat.hom_ext
        ext n
        rfl }

/-- The functor `N ↦ N ⊗ M` is a left adjoint. -/
instance isLeftAdjoint_tensorRightSplit (M : ModuleCat.{m} R) :
    (tensorRightSplit M).IsLeftAdjoint :=
  ⟨_, ⟨tensorHomAdjunctionSplit M⟩⟩

/-- The functor `N ↦ N ⊗ M` preserves colimits. -/
instance preservesColimitsOfSize_tensorRightSplit (M : ModuleCat.{m} R) :
    PreservesColimitsOfSize.{m, m} (tensorRightSplit M) :=
  (tensorHomAdjunctionSplit M).leftAdjoint_preservesColimits

/-- The functor `N ↦ N ⊗ M` preserves finite colimits. -/
instance preservesFiniteColimits_tensorRightSplit (M : ModuleCat.{m} R) :
    PreservesFiniteColimits (tensorRightSplit M) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

/-- The functor `N ↦ N ⊗ M` is additive. -/
instance additive_tensorRightSplit (M : ModuleCat.{m} R) : (tensorRightSplit M).Additive where
  map_add {_ _} f g :=
    ModuleCat.hom_ext <| TensorProduct.ext' fun n x ↦ TensorProduct.add_tmul (f n) (g n) x

end ModuleCat
