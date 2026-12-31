/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UliftTensorPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.MixedUniverseTensor
public import Preliminaries.SitesAndSheaves.UniverseLiftColimits

/-!
# The lift of presheaves of modules to a larger universe and tensor products

## Main definitions

* `DCAG.SheafOfModules.UliftTensor.presheafUliftTensorIso`: the lift commutes with tensor products.

## References

* [Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

open scoped TensorProduct

universe u v w z z₁ t

namespace DCAG.SheafOfModules.UliftTensor

variable {C : Type u} [Category.{v} C]

variable {C : Type u} [Category.{v} C]

section Presheaf

variable {R : Cᵒᵖ ⥤ RingCat.{w}}

/-- The lift of a morphism of presheaves of modules. -/
noncomputable def presheafUliftMap {M N : PresheafOfModules.{z} R} (φ : M ⟶ N) :
    PresheafOfModules.uliftSections.{t} M ⟶ PresheafOfModules.uliftSections.{t} N :=
  { app := fun X ↦ ModuleCat.ofHom
      (X := ModuleCat.of (R.obj X) (ULift.{t} (M.obj X)))
      (Y := ModuleCat.of (R.obj X) (ULift.{t} (N.obj X))) {
      toFun := fun x ↦ ULift.up (φ.app X x.down)
      map_add' := fun x y ↦ congrArg ULift.up (map_add (φ.app X).hom x.down y.down)
      map_smul' := fun a x ↦ congrArg ULift.up (map_smul (φ.app X).hom a x.down) }
    naturality := fun {X Y} f ↦ by
      ext x
      exact congrArg ULift.up (PresheafOfModules.naturality_apply φ f x.down) }

variable {J : GrothendieckTopology C}

/-- The lift of a locally injective morphism of presheaves of modules is locally injective. -/
theorem isLocallyInjective_presheafUliftMap {M N : PresheafOfModules.{z} R} (φ : M ⟶ N)
    (h : PresheafOfModules.IsLocallyInjective J φ) :
    PresheafOfModules.IsLocallyInjective J (presheafUliftMap.{u, v, w, z, t} φ) :=
  have := h
  DCAG.Sheaves.UniverseLift.isLocallyInjective_uliftFunctor
    ((PresheafOfModules.toPresheaf R).map φ)

/-- The lift of a locally surjective morphism of presheaves of modules is locally surjective. -/
theorem isLocallySurjective_presheafUliftMap {M N : PresheafOfModules.{z} R} (φ : M ⟶ N)
    (h : PresheafOfModules.IsLocallySurjective J φ) :
    PresheafOfModules.IsLocallySurjective J (presheafUliftMap.{u, v, w, z, t} φ) :=
  have := h
  DCAG.Sheaves.UniverseLift.isLocallySurjective_uliftFunctor
    ((PresheafOfModules.toPresheaf R).map φ)

end Presheaf

section Tensor

variable {O : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- The lift of a tensor product of presheaves of modules is the tensor product in the larger
universe. -/
noncomputable def tensorPresheafUliftIso
    (F : PresheafOfModules.{z} (O ⋙ forget₂ _ RingCat))
    (G : PresheafOfModules.{z₁} (O ⋙ forget₂ _ RingCat)) :
    PresheafOfModules.tensorObj (PresheafOfModules.uliftSections.{t} F)
        (PresheafOfModules.uliftSections.{t} G) ≅
      PresheafOfModules.uliftSections.{t} (PresheafOfModules.tensorObj F G) :=
  PresheafOfModules.isoMk
    (fun X ↦ ((TensorProduct.congr ULift.moduleEquiv ULift.moduleEquiv).trans
      ULift.moduleEquiv.symm).toModuleIso)
    (by
      intro X Y f
      refine ModuleCat.tensor_ext fun x y ↦ ?_
      rfl)

/-- The lift of a tensor product of presheaves of modules is the tensor product of the lifts. -/
noncomputable def presheafUliftTensorIso
    (F : PresheafOfModules.{z} (O ⋙ forget₂ _ RingCat))
    (G : PresheafOfModules.{z₁} (O ⋙ forget₂ _ RingCat)) :
    PresheafOfModules.uliftSections.{t} (PresheafOfModules.tensorObj F G) ≅
      PresheafOfModules.tensorObj (PresheafOfModules.uliftSections.{t} F)
        (PresheafOfModules.uliftSections.{t} G) :=
  (tensorPresheafUliftIso.{u, v, w, z, z₁, t} F G).symm

end Tensor

section Sheafify

variable {J : GrothendieckTopology C}

/-- Two sheaves of modules receiving locally bijective maps from isomorphic presheaves of modules
are isomorphic. -/
noncomputable def isoOfLocallyBijective [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
    {R : Sheaf J RingCat.{w}} {P Q : PresheafOfModules.{z} R.obj}
    {M N : SheafOfModules.{z} R} (f : P ⟶ M.val) (g : Q ⟶ N.val)
    (hfi : PresheafOfModules.IsLocallyInjective J f)
    (hfs : PresheafOfModules.IsLocallySurjective J f)
    (hgi : PresheafOfModules.IsLocallyInjective J g)
    (hgs : PresheafOfModules.IsLocallySurjective J g)
    (e : P ≅ Q) : M ≅ N := by
  have := hfi
  have := hfs
  have := hgi
  have := hgs
  let ef (T : SheafOfModules.{z} R) :=
    PresheafOfModules.homEquivOfIsLocallyBijective f (N := T.val) T.isSheaf
  let eg (T : SheafOfModules.{z} R) :=
    PresheafOfModules.homEquivOfIsLocallyBijective g (N := T.val) T.isSheaf
  let a := (ef N).symm (e.hom ≫ g)
  let b := (eg M).symm (e.inv ≫ f)
  have ha : f ≫ a = e.hom ≫ g := (ef N).apply_symm_apply _
  have hb : g ≫ b = e.inv ≫ f := (eg M).apply_symm_apply _
  refine ⟨⟨a⟩, ⟨b⟩, ?_, ?_⟩
  · apply SheafOfModules.hom_ext
    apply (ef M).injective
    change f ≫ (a ≫ b) = f ≫ 𝟙 _
    rw [← Category.assoc, ha, Category.assoc, hb]
    simp
  · apply SheafOfModules.hom_ext
    apply (eg N).injective
    change g ≫ (b ≫ a) = g ≫ 𝟙 _
    rw [← Category.assoc, hb, Category.assoc, ha]
    simp

end Sheafify

end DCAG.SheafOfModules.UliftTensor

end
