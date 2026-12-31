/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactOnPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace

/-!
# Quasi-compact morphisms on points

## Main results

* `AlgebraicGeometry.Space.isQuasiCompactMap_pointsMap`: **Stacks 0EMK**, a quasi-compact morphism
  is quasi-compact on points.

## References

* [Stacks Project, Tag 0EMK](https://stacks.math.columbia.edu/tag/0EMK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 0EMK.** For a quasi-compact morphism `f : X ⟶ Y` of algebraic spaces the preimage in
`|X|` of a quasi-compact open subset of `|Y|` is quasi-compact. -/
@[stacks 0EMK]
theorem isQuasiCompactMap_pointsMap {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) (hf : IsQuasiCompact B S hS f) :
    ∀ ⦃U : Set (points B S hS Y)⦄, IsOpen U → IsCompact U →
      IsCompact (pointsMap B S hS X f ⁻¹' U) := by
  intro U hUopen hUcompact
  obtain ⟨G, hG, rfl⟩ : ∃ G : Subfunctor Y, IsOpenSubspace B S hS G ∧
      Set.range (pointsMap B S hS G.toFunctor G.ι) = U :=
    ⟨_, isOpenSubspace_openSubspaceOfPoints B S hS hY U hUopen,
      range_pointsMap_ι_openSubspaceOfPoints B S hS U⟩
  have hGemb : Topology.IsOpenEmbedding (pointsMap B S hS G.toFunctor G.ι) :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_pointsMap B S hS G.ι) (pointsMap_injective_of_mono B S hS G.ι)
      (isOpenMap_pointsMap_of_isEtale B S hS G.ι hG.1 hY (isEtale_ι_of_isOpenSubspace hG))
  have hGcompact : CompactSpace (points B S hS G.toFunctor) := by
    rwa [← isCompact_univ_iff, hGemb.isCompact_iff, Set.image_univ]
  have : CompactSpace (points B S hS (pullback G.ι f)) :=
    (isQuasiCompactSpace_iff_compactSpace_points B S hS _
      (isAlgebraicSpace_pullback B S hS G.ι f hG.1 hX hY)).1
      (hf _ hG.1 ((isQuasiCompactSpace_iff_compactSpace_points B S hS _ hG.1).2 hGcompact) G.ι)
  rw [preimage_range_pointsMap_of_isPullback B S hS (IsPullback.of_hasPullback G.ι f)]
  exact isCompact_range (continuous_pointsMap B S hS (pullback.snd G.ι f))

end AlgebraicGeometry.Space

end
