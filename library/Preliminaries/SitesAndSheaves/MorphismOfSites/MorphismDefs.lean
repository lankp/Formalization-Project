/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/MorphismOfSites/MorphismDefs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Continuous
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Morphisms of sites in any universe

## Main definitions

* `IsMorphismOfSites`: a continuous functor such that the restriction of sheaves of sets along it
  has a left exact left adjoint.

## Main results

* `isMorphismOfSites_comp`: morphisms of sites compose.

## References

* [Stacks Project, Tag 00X1](https://stacks.math.columbia.edu/tag/00X1)
* [Stacks Project, Tag 03CB](https://stacks.math.columbia.edu/tag/03CB)
-/

@[expose] public section

open CategoryTheory

universe w

/-- A continuous functor `F : C ⥤ D` is a morphism of sites if the restriction of sheaves of sets
along `F` has a left exact left adjoint. -/
@[sga "4 IV 4.9.1"]
class IsMorphismOfSites
    {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    : Prop extends F.IsContinuous J K where
  /-- The restriction of sheaves of sets along `F` has a left exact left adjoint. -/
  hasExactLeftAdjoint :
    ∃ (L : Sheaf J (Type w) ⥤ Sheaf K (Type w)),
      Nonempty (L ⊣ F.sheafPushforwardContinuous (Type w) J K) ∧
      Limits.PreservesFiniteLimits L

/-- If `v : C₃ ⥤ C₂` and `u : C₂ ⥤ C₁` are morphisms of sites, then so is `v ⋙ u`. -/
@[stacks 03CB]
theorem isMorphismOfSites_comp
    {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
    (J₁ : GrothendieckTopology C₁) (J₂ : GrothendieckTopology C₂)
    (J₃ : GrothendieckTopology C₃)
    (v : C₃ ⥤ C₂) (u : C₂ ⥤ C₁)
    [IsMorphismOfSites.{w} v J₃ J₂] [IsMorphismOfSites.{w} u J₂ J₁] :
    IsMorphismOfSites.{w} (v ⋙ u) J₃ J₁ := by
  have : (v ⋙ u).IsContinuous J₃ J₁ := Functor.isContinuous_comp v u J₃ J₂ J₁
  obtain ⟨Lu, ⟨adjU⟩, _⟩ := (‹IsMorphismOfSites.{w} u J₂ J₁›).hasExactLeftAdjoint
  obtain ⟨Lv, ⟨adjV⟩, _⟩ := (‹IsMorphismOfSites.{w} v J₃ J₂›).hasExactLeftAdjoint
  exact ⟨Lv ⋙ Lu, ⟨(adjV.comp adjU).ofNatIsoRight
      (Functor.sheafPushforwardContinuousComp v u (Type w) J₃ J₂ J₁)⟩,
    Limits.comp_preservesFiniteLimits Lv Lu⟩
