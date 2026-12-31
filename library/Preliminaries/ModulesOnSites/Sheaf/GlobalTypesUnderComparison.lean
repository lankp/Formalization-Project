/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GlobalTypesUnderComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Generating sections and a comparison functor

Let `Φ` be a functor between categories of sheaves of modules that preserves colimits and sends the
structure sheaf to the structure sheaf.

## Main definitions

* `DCAG.Sheaves.GlobalTypeComparison.mapFreeIso`: `Φ` sends the free sheaf of modules on a type to
  the free one on the same type.
* `DCAG.Sheaves.GlobalTypeComparison.generatingSectionsMap`: the image of a family of generating
  sections.
* `DCAG.Sheaves.GlobalTypeComparison.generatingSectionsOfMap`: the family of generating sections of
  `F` of one of `Φ F`, for a fully faithful `Φ`.

## References

* [Stacks Project, Tag 05VG](https://stacks.math.columbia.edu/tag/05VG)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Sheaves.GlobalTypeComparison

universe w t v₁ u₁ v₂ u₂

variable {C₁ : Type u₁} [Category.{v₁} C₁] {J₁ : GrothendieckTopology C₁}
  {R₁ : Sheaf J₁ RingCat.{w}}
  {C₂ : Type u₂} [Category.{v₂} C₂] {J₂ : GrothendieckTopology C₂}
  {R₂ : Sheaf J₂ RingCat.{w}}
  (Φ : SheafOfModules.{w} R₁ ⥤ SheafOfModules.{w} R₂)
  (u : Φ.obj (SheafOfModules.unit R₁) ≅ SheafOfModules.unit R₂)

/-- The image under `Φ` of a coproduct of copies of the structure sheaf is a coproduct of copies of
the structure sheaf. -/
def isColimitCofanMap {B : Type t} [PreservesColimitsOfShape (Discrete B) Φ]
    {F : SheafOfModules.{w} R₁} (ι : ∀ _ : B, SheafOfModules.unit R₁ ⟶ F)
    (h : IsColimit (Cofan.mk F ι)) :
    IsColimit (Cofan.mk (Φ.obj F) fun b ↦ u.inv ≫ Φ.map (ι b)) :=
  ((IsColimit.precomposeHomEquiv
      (Discrete.natIso
        (F := Discrete.functor fun _ : B ↦ SheafOfModules.unit R₂)
        (G := Discrete.functor (fun _ : B ↦ SheafOfModules.unit R₁) ⋙ Φ)
        fun _ ↦ u.symm)
      (Φ.mapCocone (Cofan.mk F ι))).symm
    (isColimitOfPreserves Φ h))

variable [Φ.Full] [Φ.Faithful] [PreservesColimitsOfSize.{w, w} Φ]

/-- `Φ` preserves colimits indexed by small categories in universe `0`. -/
local instance : PreservesColimitsOfSize.{0, 0} Φ := preservesColimitsOfSize_shrink _

section Generation

variable [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The functor `Φ` sends the free sheaf of modules on a type to the free sheaf of modules on the
same type. -/
def mapFreeIso (B : Type w) :
    SheafOfModules.free (R := R₂) B ≅ Φ.obj (SheafOfModules.free (R := R₁) B) :=
  (SheafOfModules.isColimitFreeCofan B).coconePointUniqueUpToIso
    (isColimitCofanMap Φ u _ (SheafOfModules.isColimitFreeCofan B))

/-- The generating sections of `Φ F` of a family of generating sections of `F`. -/
def generatingSectionsMap {F : SheafOfModules.{w} R₁} (σ : F.GeneratingSections) :
    (Φ.obj F).GeneratingSections where
  I := σ.I
  s := (Φ.obj F).freeHomEquiv ((mapFreeIso Φ u σ.I).hom ≫ Φ.map σ.π)
  epi := by
    have : Φ.PreservesEpimorphisms := inferInstance
    simp only [Equiv.symm_apply_apply, epi_comp_iff_of_epi]
    infer_instance

/-- The generating sections of `F` of a family of generating sections of `Φ F`. -/
def generatingSectionsOfMap {F : SheafOfModules.{w} R₁} (σ : (Φ.obj F).GeneratingSections) :
    F.GeneratingSections where
  I := σ.I
  s := F.freeHomEquiv (Φ.preimage ((mapFreeIso Φ u σ.I).inv ≫ σ.π))
  epi := by
    simp only [Equiv.symm_apply_apply]
    refine Φ.epi_of_epi_map ?_
    rw [Φ.map_preimage]
    infer_instance

end Generation

end DCAG.Sheaves.GlobalTypeComparison

end
