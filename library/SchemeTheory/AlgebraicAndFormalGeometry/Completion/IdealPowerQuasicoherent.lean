/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/IdealPowerQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.DividedPowerAlgebra.Ring.Basic
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.SubmoduleCompleteLattice
public import SchemeTheory.Schemes.Duality.ExtensionZeroCoherent.SheafSubmodule

/-!
# Kernels as submodules and the multiplication by a sheaf of ideals

## Main definitions

* `DCAG.Algebraization.kernelSubmodule`: the kernel of a morphism of sheaves of modules as a
  submodule.
* `DCAG.Algebraization.idealAction`: the multiplication `J ⊗ F ⟶ F` of a sheaf of ideals `J`.

## Main results

* `DCAG.Algebraization.idealKernel_isQuasicoherent`: the ideal sheaf of a closed subscheme is
  quasi-coherent.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct
open TopologicalSpace Scheme.Modules

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

/-- The kernel of a morphism of sheaves of modules, as a submodule. -/
noncomputable def kernelSubmodule {X : Scheme.{u}} {F G : X.Modules}
    (f : F ⟶ G) : F.Submodule :=
  AlgebraicGeometry.sheafSubmoduleComap f ⊥

/-- The sections of `kernelSubmodule f` are the kernel of `f` on sections. -/
lemma kernelSubmodule_toSubmodule_obj {X : Scheme.{u}} {F G : X.Modules}
    (f : F ⟶ G) (U : (Opens X)ᵒᵖ) :
    (kernelSubmodule f).toSubmodule.obj U = (f.val.app U).hom.ker :=
  (congrArg (fun s ↦ Submodule.comap (ModuleCat.Hom.hom (f.val.app U)) s)
    (SheafOfModules.Submodule.bot_obj G U)).trans (Submodule.comap_bot _)

/-- The kernel of `f` in the category of sheaves of modules maps into `kernelSubmodule f`. -/
lemma top_le_comap_kernelSubmodule {X : Scheme.{u}} {F G : X.Modules} (f : F ⟶ G) :
    (⊤ : (kernel (C := X.Modules) f).Submodule) ≤
      AlgebraicGeometry.sheafSubmoduleComap (kernel.ι (C := X.Modules) f) (kernelSubmodule f) := by
  refine SheafOfModules.Submodule.le_iff.mpr fun U x _ ↦ ?_
  have hz : (f.val.app U).hom (((kernel.ι (C := X.Modules) f).val.app U).hom x) = 0 :=
    congrArg (fun t : (kernel (C := X.Modules) f) ⟶ G ↦ (t.val.app U).hom x)
      (kernel.condition (C := X.Modules) f)
  have hmem : (f.val.app U).hom (((kernel.ι (C := X.Modules) f).val.app U).hom x) ∈
      (⊥ : G.Submodule).toSubmodule.obj U :=
    hz ▸ Submodule.zero_mem _
  exact hmem

/-- The morphism from `kernelSubmodule f` to the kernel of `f`. -/
noncomputable def kernelSubmoduleLift {X : Scheme.{u}} {F G : X.Modules}
    (f : F ⟶ G) :
    ((kernelSubmodule f).toSheafOfModules : X.Modules) ⟶ kernel (C := X.Modules) f :=
  kernel.lift (C := X.Modules) f (kernelSubmodule f).ι (by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.Hom.ext
    funext U
    apply ModuleCat.Hom.ext
    ext s
    have hs : s.1 ∈ (f.val.app U).hom.ker :=
      (kernelSubmodule_toSubmodule_obj f U) ▸ s.property
    exact LinearMap.mem_ker.mp hs)

/-- The morphism from the kernel of `f` to `kernelSubmodule f`. -/
noncomputable def kernelSubmoduleCorestrict {X : Scheme.{u}} {F G : X.Modules}
    (f : F ⟶ G) :
    (kernel (C := X.Modules) f) ⟶ ((kernelSubmodule f).toSheafOfModules : X.Modules) :=
  (AlgebraicGeometry.sheafTopIso (kernel (C := X.Modules) f)).inv ≫
    AlgebraicGeometry.sheafSubmoduleMap (kernel.ι (C := X.Modules) f) ⊤ (kernelSubmodule f)
      (top_le_comap_kernelSubmodule f)

/-- `kernelSubmoduleCorestrict` respects the inclusions. -/
lemma kernelSubmoduleCorestrict_comp_ι {X : Scheme.{u}} {F G : X.Modules} (f : F ⟶ G) :
    kernelSubmoduleCorestrict f ≫ (kernelSubmodule f).ι = kernel.ι (C := X.Modules) f :=
  (Category.assoc _ _ _).trans
    ((congrArg (fun g ↦ (AlgebraicGeometry.sheafTopIso (kernel (C := X.Modules) f)).inv ≫ g)
        (AlgebraicGeometry.sheafSubmoduleMap_comp_ι _ _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun g ↦ g ≫ kernel.ι (C := X.Modules) f)
            (AlgebraicGeometry.sheafTopIso (kernel (C := X.Modules) f)).inv_hom_id).trans
          (Category.id_comp _))))

/-- The composition of `kernelSubmoduleLift` and `kernelSubmoduleCorestrict` respects the inclusion.
-/
lemma kernelSubmoduleInvIdAux {X : Scheme.{u}} {F G : X.Modules} (f : F ⟶ G) :
    (kernelSubmoduleLift f ≫ kernelSubmoduleCorestrict f) ≫ (kernelSubmodule f).ι =
      (kernelSubmodule f).ι :=
  (Category.assoc _ _ _).trans
    ((congrArg (fun g ↦ kernelSubmoduleLift f ≫ g)
      (kernelSubmoduleCorestrict_comp_ι f)).trans
      (kernel.lift_ι (C := X.Modules) f (kernelSubmodule f).ι _))

/-- The composition of `kernelSubmoduleCorestrict` and `kernelSubmoduleLift` respects the inclusion.
-/
lemma kernelSubmoduleIdAux {X : Scheme.{u}} {F G : X.Modules} (f : F ⟶ G) :
    (kernelSubmoduleCorestrict f ≫ kernelSubmoduleLift f) ≫ kernel.ι (C := X.Modules) f =
      kernel.ι (C := X.Modules) f :=
  (Category.assoc _ _ _).trans
    ((congrArg (fun g ↦ kernelSubmoduleCorestrict f ≫ g)
        (kernel.lift_ι (C := X.Modules) f (kernelSubmodule f).ι _)).trans
      (kernelSubmoduleCorestrict_comp_ι f))

/-- The submodule `kernelSubmodule f` is the kernel of `f` in the category of sheaves of modules. -/
noncomputable def kernelSubmoduleIso {X : Scheme.{u}} {F G : X.Modules}
    (f : F ⟶ G) : (kernelSubmodule f).toSheafOfModules ≅ kernel (C := X.Modules) f where
  hom := kernelSubmoduleLift f
  inv := kernelSubmoduleCorestrict f
  hom_inv_id := AlgebraicGeometry.cancel_sheafSubmodule_ι (kernelSubmodule f) _ _
    ((kernelSubmoduleInvIdAux f).trans (Category.id_comp _).symm)
  inv_hom_id := (cancel_mono (kernel.ι (C := X.Modules) f)).1
    ((kernelSubmoduleIdAux f).trans (Category.id_comp _).symm)

/-- On an affine open, the kernel of `𝒪_X ⟶ ι_* 𝒪_Z` is the ideal sheaf of `Z`. -/
lemma kernelSubmodule_obj_affine {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    (kernelSubmodule
      (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)).toSubmodule.obj
        (op U) = I.ideal U :=
  (kernelSubmodule_toSubmodule_obj _ (op U.1)).trans (I.ker_subschemeι_app U)

/-- A section lies in a submodule if its restrictions to affine opens do. -/
lemma mem_submodule_of_affine {X : Scheme.{u}} {F : X.Modules}
    (N : F.Submodule) (U : X.Opens) (s : Γ(F, U))
    (h : ∀ (V : X.affineOpens) (i : V.1 ⟶ U),
      F.val.map i.op s ∈ N.toSubmodule.obj (op V.1)) :
    s ∈ N.toSubmodule.obj (op U) := by
  apply N.isSheaf
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  exact ⟨V, homOfLE hVU, h ⟨V, hV⟩ (homOfLE hVU), hxV⟩

/-- The kernel of `𝒪_X ⟶ ι_* 𝒪_Z` is quasi-coherent, for a closed subscheme `Z`. -/
lemma idealKernel_isQuasicoherent {X : Scheme.{u}} (I : X.IdealSheafData) :
    (kernelSubmodule (SheafOfModules.unitToPushforwardObjUnit
      I.subschemeι.toRingCatSheafHom)).toSheafOfModules.IsQuasicoherent := by
  have h : (kernel (SheafOfModules.unitToPushforwardObjUnit
      I.subschemeι.toRingCatSheafHom)).IsQuasicoherent := inferInstance
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (kernelSubmoduleIso _).symm h

/-- The sections of an `𝒪_X`-module on `U` are a module over `Γ(X, U)`. -/
local instance sectionsModuleΓ {X : Scheme.{u}} (M : X.Modules) (U : (Opens X)ᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  inferInstanceAs (Module (X.ringCatSheaf.obj.obj U) (M.val.obj U))

/-- The sections of a sheaf of `X.ringCatSheaf`-modules on `U` are a module over `Γ(X, U)`. -/
local instance sectionsModuleΓSheaf {X : Scheme.{u}}
    (M : SheafOfModules.{u} X.ringCatSheaf) (U : (Opens X)ᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  inferInstanceAs (Module (X.ringCatSheaf.obj.obj U) (M.val.obj U))

/-- The sections of an `𝒪_X`-module on `U` are a module over the sections of `X.ringCatSheaf`. -/
local instance sectionsModuleRingCatSheaf {X : Scheme.{u}} (M : X.Modules) (U : (Opens X)ᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj U) (M.presheaf.obj U) :=
  inferInstanceAs (Module (X.ringCatSheaf.obj.obj U) (M.val.obj U))

/-- The multiplications by functions on sections commute. -/
local instance sectionsSMulCommClassΓ {X : Scheme.{u}} (M : X.Modules) (U : (Opens X)ᵒᵖ) :
    SMulCommClass (X.presheaf.obj U) (X.presheaf.obj U) (M.val.obj U) :=
  ⟨fun a b m ↦ by
    rw [← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul, mul_comm]⟩

/-- The multiplication `J ⊗ F ⟶ F` of a sheaf of ideals, on the tensor product of presheaves. -/
def idealActionPresheaf {X : Scheme.{u}}
    (J : (SheafOfModules.unit X.ringCatSheaf).Submodule) (F : X.Modules) :
    (PresheafOfModules.tensorObj (O := (X.toRingedSpace).presheaf) (J.toSheafOfModules.val)
      (F.val)) ⟶ F.val where
  app U := ModuleCat.MonoidalCategory.tensorLift
    (fun a m ↦ (show X.presheaf.obj U from a.1) • m)
    (by intros; exact add_smul (R := X.presheaf.obj U) _ _ _)
    (by intros; exact mul_smul (α := X.presheaf.obj U) _ _ _)
    (by intros; exact smul_add (M := X.presheaf.obj U) _ _ _)
    (by intros; exact smul_comm (M := X.presheaf.obj U) (N := X.presheaf.obj U) _ _ _)
  naturality {U V} i := ModuleCat.MonoidalCategory.tensor_ext fun a m ↦
    (F.val.map_smul i a.1 m).symm

/-- The multiplication `J ⊗ F ⟶ F` of a sheaf of ideals. -/
def idealAction {X : Scheme.{u}}
    (J : (SheafOfModules.unit X.ringCatSheaf).Submodule) (F : X.Modules) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj J.toSheafOfModules).obj F ⟶ F :=
  ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
    ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).homEquiv _ _).symm
      (idealActionPresheaf J F)

/-- `idealAction` on the tensor product of presheaves is `idealActionPresheaf`. -/
private theorem unit_comp_idealAction {X : Scheme.{u}}
    (J : (SheafOfModules.unit X.ringCatSheaf).Submodule) (F : X.Modules) :
    (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).unit.app
        (PresheafOfModules.tensorObj (O := (X.toRingedSpace).presheaf) J.toSheafOfModules.val
          F.val) ≫ (idealAction J F).val = idealActionPresheaf J F :=
  ((Adjunction.homEquiv_unit _ _ _ _).symm.trans (Equiv.apply_symm_apply _ _))

/-- `idealAction` maps `a ⊗ m` to `a • m`. -/
lemma idealAction_tmul {X : Scheme.{u}}
    (J : (SheafOfModules.unit X.ringCatSheaf).Submodule) (F : X.Modules)
    (U : (Opens X)ᵒᵖ) (a : J.toSheafOfModules.val.obj U) (m : F.val.obj U) :
    (idealAction J F).val.app U
      (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace
        J.toSheafOfModules F U
        (a ⊗ₜ[X.presheaf.obj U] m)) = (show X.presheaf.obj U from a.1) • m :=
  (congrArg (fun x ↦ (idealAction J F).val.app U x)
    (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app_app_apply
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩
      (PresheafOfModules.tensorObj (O := (X.toRingedSpace).presheaf) J.toSheafOfModules.val
        F.val) U (a ⊗ₜ[X.presheaf.obj U] m)).symm).trans
    (PresheafOfModules.hom_congr_apply (unit_comp_idealAction J F) U _)

/-- The multiplication `J ⊗ F ⟶ N` to a submodule that contains the products, on presheaves. -/
def idealActionLiftPresheaf {X : Scheme.{u}}
    (J : (SheafOfModules.unit X.ringCatSheaf).Submodule) (F : X.Modules)
    (N : F.Submodule)
    (h : ∀ (U : (Opens X)ᵒᵖ) (a : J.toSheafOfModules.val.obj U) (m : F.val.obj U),
      (show X.presheaf.obj U from a.1) • m ∈ N.toSubmodule.obj U) :
    (PresheafOfModules.tensorObj (O := (X.toRingedSpace).presheaf) (J.toSheafOfModules.val)
      (F.val)) ⟶
      N.toSheafOfModules.val where
  app U := ModuleCat.MonoidalCategory.tensorLift
    (fun a m ↦ ⟨(show X.presheaf.obj U from a.1) • m, h U a m⟩)
    (by intros; exact Subtype.ext (add_smul (R := X.presheaf.obj U) _ _ _))
    (by intros; exact Subtype.ext (mul_smul (α := X.presheaf.obj U) _ _ _))
    (by intros; exact Subtype.ext (smul_add (M := X.presheaf.obj U) _ _ _))
    (by intros; exact Subtype.ext ((sectionsSMulCommClassΓ F U).smul_comm _ _ _))
  naturality {U V} i := ModuleCat.MonoidalCategory.tensor_ext fun a m ↦
    Subtype.ext (F.val.map_smul i a.1 m).symm

/-- `idealActionLiftPresheaf` after the inclusion is `idealActionPresheaf`. -/
lemma idealActionLiftPresheaf_comp_ι {X : Scheme.{u}}
    (J : (SheafOfModules.unit X.ringCatSheaf).Submodule) (F : X.Modules)
    (N : F.Submodule)
    (h : ∀ (U : (Opens X)ᵒᵖ) (a : J.toSheafOfModules.val.obj U) (m : F.val.obj U),
      (show X.presheaf.obj U from a.1) • m ∈ N.toSubmodule.obj U) :
    idealActionLiftPresheaf J F N h ≫ N.ι.val = idealActionPresheaf J F := by
  ext U : 1
  exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl

/-- The multiplication `J ⊗ F ⟶ N` to a submodule that contains the products. -/
def idealActionLift {X : Scheme.{u}}
    (J : (SheafOfModules.unit X.ringCatSheaf).Submodule) (F : X.Modules)
    (N : F.Submodule)
    (h : ∀ (U : (Opens X)ᵒᵖ) (a : J.toSheafOfModules.val.obj U) (m : F.val.obj U),
      (show X.presheaf.obj U from a.1) • m ∈ N.toSubmodule.obj U) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj J.toSheafOfModules).obj F ⟶
      N.toSheafOfModules :=
  ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
    ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).homEquiv _ _).symm
      (idealActionLiftPresheaf J F N h)

/-- `idealActionLift` after the inclusion is `idealAction`. -/
lemma idealActionLift_fac {X : Scheme.{u}}
    (J : (SheafOfModules.unit X.ringCatSheaf).Submodule) (F : X.Modules)
    (N : F.Submodule)
    (h : ∀ (U : (Opens X)ᵒᵖ) (a : J.toSheafOfModules.val.obj U) (m : F.val.obj U),
      (show X.presheaf.obj U from a.1) • m ∈ N.toSubmodule.obj U) :
    idealActionLift J F N h ≫ N.ι = idealAction J F :=
  (Adjunction.homEquiv_naturality_right_symm _ _ N.ι).symm.trans
    (congrArg _ (idealActionLiftPresheaf_comp_ι J F N h))

end DCAG.Algebraization

end
