/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas

/-!
# Composition of flat morphisms of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isFlat_comp`, `AlgebraicGeometry.Space.isFlat_isStableUnderComposition`:
  a composition of flat morphisms is flat.
* `AlgebraicGeometry.Space.isFlat_comp_of_etale_chart`: an étale chart followed by a flat morphism
  is flat.

## References

* [Stacks Project, Tag 03MN](https://stacks.math.columbia.edu/tag/03MN)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 03MN.** A composition of flat morphisms of algebraic spaces over `S` is flat. -/
@[stacks 03MN]
theorem isFlat_comp
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hH : IsAlgebraicSpace B S hS H)
    (f : F ⟶ G) (g : G ⟶ H)
    (hf : IsFlat B S hS f) (hg : IsFlat B S hS g) :
    IsFlat B S hS (f ≫ g) :=
  holdsOnEveryEtaleChart_comp B S hS (@Flat.{u} : MorphismProperty Scheme.{u})
    Flat.isEtaleLocalOnSourceAndTarget hF hG hH f g hf hg

/-- An étale chart of an algebraic space over `S` followed by a flat morphism is flat. -/
theorem isFlat_comp_of_etale_chart
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    {T : BigFppfOver B S hS} (e : yoneda.obj T ⟶ F)
    (he : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf e)
    (a : F ⟶ G) (ha : IsFlat B S hS a) : IsFlat B S hS (e ≫ a) :=
  isFlat_comp B S hS (isAlgebraicSpace_yoneda B S hS T) hF hG e a
    (isFlat_of_isEtale B S hS ((isEtale_iff_presheaf_of_yoneda B S hS e).2 he)) ha

/-- Flat morphisms of the category of algebraic spaces over `S` are stable under composition. -/
instance isFlat_isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsFlat B S hS f.hom) where
  comp_mem {X Y Z} f g hf hg :=
    isFlat_comp B S hS X.property Y.property Z.property f.hom g.hom hf hg

end AlgebraicGeometry.Space

end
