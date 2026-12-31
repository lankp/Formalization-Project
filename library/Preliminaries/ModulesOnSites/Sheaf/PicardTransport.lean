/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PicardTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Picard
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence

/-!
# Invertible sheaves of modules along a functor that respects tensor products

## References

* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
-/

@[expose] public section

open CategoryTheory
open DCAG (ringPresheaf)

universe v₁ u₁ v₂ u₂ w

namespace DCAG.SheafOfModules.Picard

open DCAG.SheafOfModules.TensorSheafification (structureSheaf)

variable {C₁ : Type u₁} [Category.{v₁} C₁] {J₁ : GrothendieckTopology C₁}
  (O₁ : C₁ᵒᵖ ⥤ CommRingCat.{w}) (hO₁ : Presheaf.IsSheaf J₁ (ringPresheaf O₁))
  [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J₁ AddCommGrpCat.{w}]
  {C₂ : Type u₂} [Category.{v₂} C₂] {J₂ : GrothendieckTopology C₂}
  (O₂ : C₂ᵒᵖ ⥤ CommRingCat.{w}) (hO₂ : Presheaf.IsSheaf J₂ (ringPresheaf O₂))
  [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J₂ AddCommGrpCat.{w}]
  (F : SheafOfModules.{w} (structureSheaf O₁ hO₁) ⥤ SheafOfModules.{w} (structureSheaf O₂ hO₂))

/-- An isomorphism `F(O₁) ≅ O₂`. -/
abbrev UnitIso : Type _ :=
  F.obj (SheafOfModules.unit (structureSheaf O₁ hO₁)) ≅
    SheafOfModules.unit (structureSheaf O₂ hO₂)

/-- Isomorphisms `F(M ⊗ N) ≅ F(M) ⊗ F(N)`. -/
abbrev TensorIso : Type _ :=
  ∀ L N : SheafOfModules.{w} (structureSheaf O₁ hO₁),
    F.obj (((((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O₁, Presheaf.isSheaf_of_isSheaf_comp _ (O₁) (forget₂ CommRingCat RingCat) (hO₁)⟩).obj
      (L)).obj (N)))) ≅
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨O₂, Presheaf.isSheaf_of_isSheaf_comp _ (O₂) (forget₂ CommRingCat RingCat) (hO₂)⟩).obj
        ((F.obj L))).obj ((F.obj N))))

/-- Isomorphisms `F(M ⊗ N) ≅ F(M) ⊗ F(N)` for `M` and `N` with the property `P`. -/
abbrev TensorIsoOn (P : SheafOfModules.{w} (structureSheaf O₁ hO₁) → Prop) : Type _ :=
  ∀ L N : SheafOfModules.{w} (structureSheaf O₁ hO₁), P L → P N →
    (F.obj (((((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O₁, Presheaf.isSheaf_of_isSheaf_comp _ (O₁) (forget₂ CommRingCat RingCat) (hO₁)⟩).obj
      (L)).obj (N)))) ≅
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨O₂, Presheaf.isSheaf_of_isSheaf_comp _ (O₂) (forget₂ CommRingCat RingCat) (hO₂)⟩).obj
        ((F.obj L))).obj ((F.obj N)))))

/-- If `F(O₁) ≅ O₂` and `F(M ⊗ N) ≅ F(M) ⊗ F(N)` for `M` and `N` in a class that contains the
invertible modules, then `F` preserves invertible modules. -/
theorem isInvertible_map_obj_of_tensorIsoOn
    {P : SheafOfModules.{w} (structureSheaf O₁ hO₁) → Prop}
    (hP : ∀ M : SheafOfModules.{w} (structureSheaf O₁ hO₁), IsInvertible O₁ hO₁ M → P M)
    (hunit : UnitIso O₁ hO₁ O₂ hO₂ F) (hten : TensorIsoOn O₁ hO₁ O₂ hO₂ F P)
    (L : SheafOfModules.{w} (structureSheaf O₁ hO₁)) (hL : IsInvertible O₁ hO₁ L) :
    IsInvertible O₂ hO₂ (F.obj L) := by
  obtain ⟨N, ⟨e⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit L).1 hL
  have hN : IsInvertible O₁ hO₁ N :=
    (isInvertible_iff_exists_tensor_iso_unit N).2
      ⟨L, ⟨tensorSheafBraiding O₁ hO₁ N L ≪≫ e⟩⟩
  refine (isInvertible_iff_exists_tensor_iso_unit (F.obj L)).2 ⟨F.obj N, ⟨?_⟩⟩
  exact (hten L N (hP L hL) (hP N hN)).symm ≪≫ F.mapIso e ≪≫ hunit

/-- If `F(O₁) ≅ O₂` and `F(M ⊗ N) ≅ F(M) ⊗ F(N)`, then `F` preserves invertible modules. -/
theorem isInvertible_map_obj (hunit : UnitIso O₁ hO₁ O₂ hO₂ F) (hten : TensorIso O₁ hO₁ O₂ hO₂ F)
    (L : SheafOfModules.{w} (structureSheaf O₁ hO₁)) (hL : IsInvertible O₁ hO₁ L) :
    IsInvertible O₂ hO₂ (F.obj L) :=
  isInvertible_map_obj_of_tensorIsoOn O₁ hO₁ O₂ hO₂ F (P := fun _ ↦ True)
    (fun _ _ ↦ trivial) hunit (fun L N _ _ ↦ hten L N) L hL

end DCAG.SheafOfModules.Picard
