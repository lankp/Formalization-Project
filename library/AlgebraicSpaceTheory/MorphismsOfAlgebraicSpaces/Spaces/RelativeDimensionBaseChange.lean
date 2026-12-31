/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeDimensionBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionZeroLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic

/-!
# The relative dimension under base change

## Main results

* `AlgebraicGeometry.Space.hasRelativeDimensionAt_comp_iff`: precomposition with an étale morphism
  does not change the relative dimension.
* `AlgebraicGeometry.Space.hasRelativeDimensionAt_iff_of_isPullback'`: **Stacks 04NS, (1)**, base
  change does not change the relative dimension.

## References

* [Stacks Project, Tag 02FY](https://stacks.math.columbia.edu/tag/02FY)
* [Stacks Project, Tag 04NS](https://stacks.math.columbia.edu/tag/04NS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `g` be étale. The relative dimension of `g ≫ f` at `x` is the relative dimension of `f` at
the image of `x`. -/
theorem hasRelativeDimensionAt_comp_iff (d : ℕ∞)
    {E F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : E ⟶ F) (f : F ⟶ G)
    (hg : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g)
    (hE : IsAlgebraicSpace B S hS E) (hG : IsAlgebraicSpace B S hS G)
    (x : points B S hS E) :
    HasRelativeDimensionAt d B S hS (g ≫ f) x ↔
      HasRelativeDimensionAt d B S hS f (pointsMap B S hS E g x) := by
  have hmul := isMultiplicative_presheaf_etale B S hS
  refine ⟨fun hd ↦ ?_, hasRelativeDimensionAt_comp B S hS d g f hg x⟩
  obtain ⟨c⟩ := exists_etaleChartAtPoint B S hS hE hG (g ≫ f) x
  refine (hasRelativeDimensionAt_iff_of_chart B S hS d f _
    { U := c.U
      V := c.V
      a := c.a ≫ g
      b := c.b
      h := c.h
      a_etale := MorphismProperty.comp_mem _ c.a g c.a_etale hg
      b_etale := c.b_etale
      comm := by rw [c.comm, Category.assoc]
      representative := c.representative
      point := c.point
      maps_to := by rw [pointsMap_comp_apply, c.maps_to] }).mpr ?_
  exact (hasRelativeDimensionAt_iff_of_chart B S hS d (g ≫ f) x c).mp hd

/-- **Stacks 04NS, (1).** Let `p : W ⟶ Z` be the base change of a morphism `f : X ⟶ Y` locally of
finite type. The relative dimension of `p` at a point is the relative dimension of `f` at its image
in `X`. -/
@[stacks 04NS "part (1)"]
theorem hasRelativeDimensionAt_iff_of_isPullback' (d : ℕ∞)
    {W X Z Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : W ⟶ Z} {q : W ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y} (sq : IsPullback p q g f)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (hf : IsLocallyOfFiniteType B S hS f)
    (x' : points B S hS W) :
    HasRelativeDimensionAt d B S hS p x' ↔
      HasRelativeDimensionAt d B S hS f (pointsMap B S hS W q x') := by
  have hmul := isMultiplicative_presheaf_etale B S hS
  have hsurj : ((MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf).IsStableUnderComposition := inferInstance
  have hpres := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  obtain ⟨V, b, hbs, hbe⟩ := hY.exists_atlas
  obtain ⟨U, a, h, hU, has, hae⟩ :=
    exists_surjective_etale_presentation_lift B S hS hX hY f V b hbs hbe
  obtain ⟨D, dZ, hds, hde⟩ := hZ.exists_atlas
  obtain ⟨V', U', φ, δ, h', ψ, a', hV', hR, -, hp, hq, hQ⟩ :=
    exists_isPullback_chart B S hS sq hU.symm hbe.rep dZ
  obtain ⟨u₀, rfl⟩ := isSurjective_of_presheafSurjective B S hS a' (hQ _ hsurj has hds) x'
  obtain ⟨u, rfl⟩ := (pointsEquivScheme B S hS U').symm.surjective u₀
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map h) :=
    hf U V a b h hae hbe hU.symm
  rw [← pointsMap_comp_apply, hq, pointsMap_comp_apply, ← pointsEquivScheme_symm_map,
    hasRelativeDimensionAt_pointsMap_iff B S hS d p U' V' a' (yoneda.map δ ≫ dZ) h'
      (hQ _ hmul.toIsStableUnderComposition hae hde)
      (MorphismProperty.comp_mem _ _ _ (presheaf_of_isPullback B S hS hV' hbe) hde) hp.symm u,
    hasRelativeDimensionAt_pointsMap_iff B S hS d f U V a b h hae hbe hU.symm _,
    topologicalKrullDimAt_fiber_eq_of_isPullback
      (hR.map (BigFppfOver.toScheme B S hS)).flip u]

end AlgebraicGeometry.Space

end
