/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartBaseMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas

/-!
# The morphism from an étale chart to a representable base

Let `f : X ⟶ Y` be a morphism to a scheme and `T ⟶ X` an étale chart. A property that `f` has on all
étale charts holds for the morphism of schemes `T ⟶ Y`.

## References

* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
* [Stacks Project, Tag 03XF](https://stacks.math.columbia.edu/tag/03XF)
* [Stacks Project, Tag 03XJ](https://stacks.math.columbia.edu/tag/03XJ)
* [Stacks Project, Tag 082H](https://stacks.math.columbia.edu/tag/082H)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `f : X ⟶ Y` be a morphism to a scheme that has the property `P` on every étale chart. The
morphism of schemes `T ⟶ Y` has the property `P` for every étale chart `T ⟶ X`. -/
theorem prop_toScheme_map_of_holdsOnEveryEtaleChart
    {P : MorphismProperty Scheme.{u}}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Y₀ T : BigFppfOver B S hS}
    {f : X ⟶ yoneda.obj Y₀} (hf : HoldsOnEveryEtaleChart B S hS P f)
    (φ : yoneda.obj T ⟶ X)
    (hφ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    {t : T ⟶ Y₀} (ht : yoneda.map t = φ ≫ f) :
    P ((BigFppfOver.toScheme B S hS).map t) := by
  refine hf T Y₀ φ (yoneda.map (𝟙 Y₀)) t hφ ?_ (by simpa using ht)
  refine (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ (𝟙 Y₀)).2 ?_
  simpa using
    (inferInstance : AlgebraicGeometry.Etale (𝟙 ((BigFppfOver.toScheme B S hS).obj Y₀)))

/-- Let `f : X ⟶ Y` be a morphism to a scheme that is locally of finite type. The morphism of
schemes `T ⟶ Y` is locally of finite type for every étale chart `T ⟶ X`. -/
theorem locallyOfFiniteType_toScheme_map_of_chart
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Y₀ T : BigFppfOver B S hS}
    {f : X ⟶ yoneda.obj Y₀} (hf : IsLocallyOfFiniteType B S hS f)
    (φ : yoneda.obj T ⟶ X)
    (hφ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    {t : T ⟶ Y₀} (ht : yoneda.map t = φ ≫ f) :
    AlgebraicGeometry.LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map t) :=
  prop_toScheme_map_of_holdsOnEveryEtaleChart B S hS hf φ hφ ht

end AlgebraicGeometry.Space

end
