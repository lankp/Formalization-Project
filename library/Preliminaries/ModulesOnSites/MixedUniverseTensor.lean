/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/MixedUniverseTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.ULift
public import Preliminaries.ModulesOnSites.Presheaf.Tensor

/-!
# The objectwise tensor product of presheaves of modules in independent universes

Let `R : Cᵒᵖ ⥤ CommRingCat.{u}` be a presheaf of commutative rings on a category `C`.  The
tensor product of two modules over a commutative ring makes sense when the two factors lie in
independent universes, the result lying in their maximum, and the same is therefore true of the
objectwise tensor product of two presheaves of `R`-modules. The canonical construction is
`PresheafOfModules.tensorObj`, with its native curried `PresheafOfModules.tensorBifunctor`.
This file supplies ordinary-module tensor helpers, generic universe lifts of presheaves of
modules, and computations for the canonical tensor product.

## Main definitions

* `PresheafOfModules.uliftSections` raises the universe of the sections of a presheaf of modules,
  and `PresheafOfModules.ulift` is the functor doing so.
* Applying `PresheafOfModules.uliftSections` directly to `PresheafOfModules.tensorObj`
  includes the coefficient universe in the universe of the sections. Whiskering the canonical
  bifunctor with `PresheafOfModules.ulift` gives the corresponding functorial construction.

## Implementation notes

The monoidal structure on `ModuleCat R` for `R : Type u` is available in the library only on
`ModuleCat.{u} R`, that is, with the universe of the modules equal to the universe of the ring,
and consequently the monoidal structure on presheaves of modules is available only on
`PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)`.  The restriction comes from the
monoidal unit: the unit object is `R` itself, so it lives in `ModuleCat.{u} R` and nowhere else.
Tensor products of objects and of morphisms, by contrast, need no such hypothesis, and neither
does the associator.  So the constructions below carry no universe hypothesis at all, while a
monoidal structure with sections outside the universe of the coefficient rings is not to be
expected: there is no unit object.

A second constraint is worth stating, since it is easy to mistake for an accident of the
construction.  `ModuleCat.{v} S` is a category at one universe `v`, so a morphism whose source
is a module with carrier in `Type (max m n)` has its target there too.  Hence a morphism out of
a tensor product cannot land in an arbitrary third universe, and a universal property of the
tensor product is a statement about targets at `max m n` exactly.  To reach a larger universe
one applies `uliftSections` to the tensor product itself. The resulting sections in
`Type (max u m n)` are used by the mixed-universe quasi-coherent tensor constructions.

Naming the definitional equation between the construction here and the library's monoidal
tensor product as `tensorObj_eq` and `tensorHom_eq` is what lets results proved for one
spelling be applied to the other without a transparency override.

`PresheafOfModules.uliftSections` is the same construction as `PresheafOfModules.uliftObj` of
`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/AssociatedSheafIsos.lean`, which
raises the
sections of a presheaf of modules in the same way but takes the amount lifted as its last
universe argument rather than its first, and carries a different downstream API
(`uliftMap` and `uliftFunctor` there, `ulift` here).  The two differ only in their
implementation; they are kept apart under distinct names rather than merged, since merging them
means rewriting the universe applications of both APIs.

## References

* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

universe m n t v v₁ u₁ u

open CategoryTheory MonoidalCategory TensorProduct

namespace PresheafOfModules

variable {C : Type u₁} [Category.{v₁} C]

/-- The restriction of a section along an identity morphism is the section itself. -/
public theorem restrictₛₗ_id {R₀ : Cᵒᵖ ⥤ RingCat.{u}} (M : PresheafOfModules.{v} R₀) (X : Cᵒᵖ)
    (x : M.obj X) : M.restrictₛₗ (𝟙 X) x = x := by
  rw [restrictₛₗ_apply, M.map_id]
  rfl

/-- Restriction of sections along a composite is the composite of the restrictions. -/
public theorem restrictₛₗ_comp {R₀ : Cᵒᵖ ⥤ RingCat.{u}} (M : PresheafOfModules.{v} R₀)
    {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (x : M.obj X) :
    M.restrictₛₗ (f ≫ g) x = M.restrictₛₗ g (M.restrictₛₗ f x) :=
  M.map_comp_apply f g x

section ULift

variable {R₀ : Cᵒᵖ ⥤ RingCat.{u}}

/-- A presheaf of modules with the universe of its sections raised: the sections over an object
are the universe lift of the original ones. -/
public noncomputable def uliftSections (M : PresheafOfModules.{v} R₀) :
    PresheafOfModules.{max t v} R₀ where
  obj X := ModuleCat.of (R₀.obj X) (ULift.{t} (M.obj X))
  map {X Y} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (R₀.map f).hom).obj
      (ModuleCat.of (R₀.obj Y) (ULift.{t} (M.obj Y))))
    { toFun := fun x ↦ ULift.up (M.restrictₛₗ f x.down)
      map_add' := fun x y ↦ congrArg ULift.up (map_add (M.restrictₛₗ f) x.down y.down)
      map_smul' := fun a x ↦ congrArg ULift.up (map_smulₛₗ (M.restrictₛₗ f) a x.down) }
  map_id X := by ext x; exact congrArg ULift.up (M.restrictₛₗ_id X x.down)
  map_comp f g := by ext x; exact congrArg ULift.up (M.restrictₛₗ_comp f g x.down)

@[simp] public theorem uliftSections_map_up (M : PresheafOfModules.{v} R₀) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : M.obj X) :
    ((M.uliftSections.{t}).map f).hom (ULift.up x) = ULift.up (M.restrictₛₗ f x) := rfl

/-- A morphism out of a presheaf of modules with raised sections is determined by its values on
the lifts of the original sections. -/
public theorem uliftSections_hom_ext {M : PresheafOfModules.{v} R₀}
    {N : PresheafOfModules.{max t v} R₀} {f g : M.uliftSections.{t} ⟶ N}
    (h : ∀ (X : Cᵒᵖ) (x : M.obj X), (f.app X).hom (ULift.up x) = (g.app X).hom (ULift.up x)) :
    f = g :=
  hom_ext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ h X x.down)

/-- Raising the universe of the sections of a presheaf of modules is functorial. -/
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

@[simp] public theorem ulift_map_app_up {M N : PresheafOfModules.{v} R₀} (φ : M ⟶ N) (X : Cᵒᵖ)
    (x : M.obj X) :
    ((ulift.{t}.map φ).app X).hom (ULift.up x) = ULift.up ((φ.app X).hom x) := rfl

@[simp] public theorem ulift_obj (M : PresheafOfModules.{v} R₀) :
    ulift.{t}.obj M = M.uliftSections.{t} := rfl

end ULift

namespace MixedTensor

variable {R : Cᵒᵖ ⥤ CommRingCat.{u}}

section

variable (M₁ : PresheafOfModules.{m} (R ⋙ forget₂ CommRingCat RingCat))
  (M₂ : PresheafOfModules.{n} (R ⋙ forget₂ CommRingCat RingCat))

@[simp] public theorem tensorObj_map_tmul {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : M₁.obj X) (y : M₂.obj X) :
    ((tensorObj M₁ M₂).map f).hom (x ⊗ₜ y) = M₁.restrictₛₗ f x ⊗ₜ M₂.restrictₛₗ f y := rfl

end

@[simp] public theorem tensorObjUlift_map_up
    {M₁ : PresheafOfModules.{m} (R ⋙ forget₂ CommRingCat RingCat)}
    {M₂ : PresheafOfModules.{n} (R ⋙ forget₂ CommRingCat RingCat)} {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : M₁.obj X) (y : M₂.obj X) :
    (((tensorObj M₁ M₂).uliftSections.{u}).map f).hom (ULift.up (x ⊗ₜ y)) =
      ULift.up (M₁.restrictₛₗ f x ⊗ₜ M₂.restrictₛₗ f y) := rfl

end MixedTensor

end PresheafOfModules

end
