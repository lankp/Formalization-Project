/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FpqcCoveringAtlas.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Pullback
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedSubspaceIdeals
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Thickenings
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings

/-!
# Recognising an fpqc covering of algebraic spaces on an étale atlas

Let `S` be a scheme contained in a big fppf site `B`, let `X` be an algebraic space over `S`
and let `a : U ⟶ X` be a surjective étale morphism from a scheme in the site. A family of
morphisms of algebraic spaces with target `X` is an fpqc covering exactly when the family
pulled back to `U` is an fpqc covering of `U`.

## Main results

* `AlgebraicGeometry.Space.isFpqcCovering_isoComp`: the fpqc condition is unchanged by
  precomposing each member of a family with an isomorphism.

## References

* [Stacks Project, Tag 03MS](https://stacks.math.columbia.edu/tag/03MS)
* [Stacks Project, Tag 03MM](https://stacks.math.columbia.edu/tag/03MM)
* [Stacks Project, Tag 03MR](https://stacks.math.columbia.edu/tag/03MR)
* [Stacks Project, Tag 022C](https://stacks.math.columbia.edu/tag/022C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out
without this shortcut). -/
local instance (priority := high) fpqcCoveringAtlas_hasPullback
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for limits of presheaves on the big fppf site is deep
/-- Discrete limits of presheaves on the big fppf site over `S` (instance search times out
without this shortcut). -/
local instance (priority := high) fpqcCoveringAtlas_hasLimitsOfShape_discrete (J : Type) :
    HasLimitsOfShape (Discrete J) ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  inferInstance

/-- The fpqc condition of Stacks 03MQ is unchanged by precomposing every member of a family
with an isomorphism. -/
theorem isFpqcCovering_isoComp {I : Type v}
    {X Y : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (e : ∀ i, X i ⟶ Y i) [∀ i, IsIso (e i)] (g : ∀ i, Y i ⟶ Z)
    (hg : IsFpqcCovering B S hS g) :
    IsFpqcCovering B S hS fun i ↦ e i ≫ g i := by
  refine ⟨fun i ↦ (holdsOnEveryEtaleChart_iso_comp_iff B S hS _ (e i) (g i)).2 (hg.1 i),
    fun T h ↦ ?_⟩
  obtain ⟨V, hfinite, hcover, hfactor⟩ := hg.2 T h
  refine ⟨V, hfinite, hcover, fun j ↦ ?_⟩
  obtain ⟨i, b, hb⟩ := hfactor j
  refine ⟨i, b ≫ inv (e i), ?_⟩
  rwa [Category.assoc, ← Category.assoc (inv (e i)), IsIso.inv_hom_id, Category.id_comp]

end AlgebraicGeometry.Space

end
