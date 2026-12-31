/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/MixedUniverseTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.Tensor

/-!
# Tensor products of presheaves of modules in independent universes

## Main definitions

* `PresheafOfModules.ulift`: a presheaf of modules with its sections lifted to a larger universe, as
  a functor.

## Main results

* `PresheafOfModules.MixedTensor.tensorObj_map_tmul`: the restriction maps of the objectwise tensor
  product on pure tensors.

## References

* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

universe m n t v v₁ u₁ u

open CategoryTheory TensorProduct

namespace PresheafOfModules

variable {C : Type u₁} [Category.{v₁} C]

section ULift

variable {R₀ : Cᵒᵖ ⥤ RingCat.{u}}

/-- The presheaf of modules with the sections `ULift (M(X))`. -/
public noncomputable def uliftSections (M : PresheafOfModules.{v} R₀) :
    PresheafOfModules.{max t v} R₀ where
  obj X := ModuleCat.of (R₀.obj X) (ULift.{t} (M.obj X))
  map {X Y} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (R₀.map f).hom).obj
      (ModuleCat.of (R₀.obj Y) (ULift.{t} (M.obj Y))))
    { toFun := fun x ↦ ULift.up (M.restrictₛₗ f x.down)
      map_add' := fun x y ↦ congrArg ULift.up (map_add (M.restrictₛₗ f) x.down y.down)
      map_smul' := fun a x ↦ congrArg ULift.up (map_smulₛₗ (M.restrictₛₗ f) a x.down) }
  map_id X := by ext x; exact congrArg ULift.up (M.restrictₛₗ_id_apply X x.down)
  map_comp f g := by ext x; exact congrArg ULift.up (M.restrictₛₗ_comp_apply f g x.down)

/-- The restriction maps of `uliftSections M` are those of `M`. -/
@[simp] public theorem uliftSections_map_up (M : PresheafOfModules.{v} R₀) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : M.obj X) :
    ((M.uliftSections.{t}).map f).hom (ULift.up x) = ULift.up (M.restrictₛₗ f x) := rfl

/-- Two morphisms from `uliftSections M` are equal if they agree on the lifts of the sections of
`M`. -/
public theorem uliftSections_hom_ext {M : PresheafOfModules.{v} R₀}
    {N : PresheafOfModules.{max t v} R₀} {f g : M.uliftSections.{t} ⟶ N}
    (h : ∀ (X : Cᵒᵖ) (x : M.obj X), (f.app X).hom (ULift.up x) = (g.app X).hom (ULift.up x)) :
    f = g :=
  hom_ext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ h X x.down)

/-- The functor `M ↦ uliftSections M`. -/
public noncomputable def ulift :
    PresheafOfModules.{v} R₀ ⥤ PresheafOfModules.{max t v} R₀ where
  obj M := M.uliftSections
  map {_ _} φ :=
    { app := fun X ↦ ModuleCat.ofHom
        { toFun := fun x ↦ ULift.up ((φ.app X).hom x.down)
          map_add' := fun x y ↦ congrArg ULift.up (map_add (φ.app X).hom x.down y.down)
          map_smul' := fun a x ↦ congrArg ULift.up (map_smul (φ.app X).hom a x.down) }
      naturality := fun {_ _} f ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
        congrArg ULift.up (naturality_apply φ f x.down)) }
  map_id _ := uliftSections_hom_ext fun _ _ ↦ rfl
  map_comp _ _ := uliftSections_hom_ext fun _ _ ↦ rfl

/-- The functor `ulift` sends `φ` to the lift of `φ` on sections. -/
@[simp] public theorem ulift_map_app_up {M N : PresheafOfModules.{v} R₀} (φ : M ⟶ N) (X : Cᵒᵖ)
    (x : M.obj X) :
    ((ulift.{t}.map φ).app X).hom (ULift.up x) = ULift.up ((φ.app X).hom x) := rfl

/-- The value of `ulift` at `M` is `uliftSections M`. -/
@[simp] public theorem ulift_obj (M : PresheafOfModules.{v} R₀) :
    ulift.{t}.obj M = M.uliftSections.{t} := rfl

end ULift

namespace MixedTensor

variable {R : Cᵒᵖ ⥤ CommRingCat.{u}}

section

variable (M₁ : PresheafOfModules.{m} (R ⋙ forget₂ CommRingCat RingCat))
  (M₂ : PresheafOfModules.{n} (R ⋙ forget₂ CommRingCat RingCat))

/-- The restriction maps of the objectwise tensor product send `x ⊗ y` to the tensor product of the
restrictions. -/
@[simp] public theorem tensorObj_map_tmul {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : M₁.obj X) (y : M₂.obj X) :
    ((tensorObj M₁ M₂).map f).hom (x ⊗ₜ y) = M₁.restrictₛₗ f x ⊗ₜ M₂.restrictₛₗ f y := rfl

end

/-- The restriction maps of the lifted objectwise tensor product, on pure tensors. -/
@[simp] public theorem tensorObjUlift_map_up
    {M₁ : PresheafOfModules.{m} (R ⋙ forget₂ CommRingCat RingCat)}
    {M₂ : PresheafOfModules.{n} (R ⋙ forget₂ CommRingCat RingCat)} {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : M₁.obj X) (y : M₂.obj X) :
    (((tensorObj M₁ M₂).uliftSections.{u}).map f).hom (ULift.up (x ⊗ₜ y)) =
      ULift.up (M₁.restrictₛₗ f x ⊗ₜ M₂.restrictₛₗ f y) := rfl

end MixedTensor

end PresheafOfModules

end
