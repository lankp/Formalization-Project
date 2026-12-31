/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/MorphismOfSites/DenseSubsiteMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs

/-!
# Dense subsites and morphisms of sites

## Main results

* `IsMorphismOfSites.ofIsDenseSubsite`: the inclusion of a dense subsite is a morphism of sites.
  In particular, both functors of an equivalence of sites are.

## References

* [Stacks Project, Tag 00X1](https://stacks.math.columbia.edu/tag/00X1)
* [Stacks Project, Tag 03CB](https://stacks.math.columbia.edu/tag/03CB)
* [Stacks Project, Tag 03CH](https://stacks.math.columbia.edu/tag/03CH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w u₁ v₁ u₂ v₂

section DenseSubsite

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (F : C ⥤ D)

/-- The inclusion of a dense subsite is a morphism of sites. -/
theorem IsMorphismOfSites.ofIsDenseSubsite [F.IsContinuous J K] [F.IsDenseSubsite J K]
    [∀ X : Dᵒᵖ, HasLimitsOfShape (StructuredArrow X F.op) (Type w)] :
    IsMorphismOfSites.{w} F J K :=
  { __ := ‹F.IsContinuous J K›
    hasExactLeftAdjoint :=
      ⟨(F.sheafPushforwardContinuous (Type w) J K).inv,
        ⟨(F.sheafPushforwardContinuous (Type w) J K).asEquivalence.symm.toAdjunction⟩,
        inferInstance⟩ }

end DenseSubsite
