/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatOpenOnPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopologyUnique
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Flat morphisms locally of finite presentation are open

A morphism of algebraic spaces that is flat and locally of finite presentation is open on points
(Stacks 042S).

## References

* [Stacks Project, Tag 03Z2](https://stacks.math.columbia.edu/tag/03Z2)
* [Stacks Project, Tag 042S](https://stacks.math.columbia.edu/tag/042S)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An open morphism of schemes is open on the points of the algebraic spaces. -/
theorem isOpenMap_pointsMap_yonedaMap_of_isOpenMap {U V : BigFppfOver B S hS} (h : U ⟶ V)
    (hh : IsOpenMap ((BigFppfOver.toScheme B S hS).map h).base) :
    @IsOpenMap _ _ (pointTopology B S hS (yoneda.obj U))
      (pointTopology B S hS (yoneda.obj V))
      (pointsMap B S hS (yoneda.obj U) (yoneda.map h)) := by
  intro W hW
  rw [isOpen_yoneda_iff_isSchemeOpen, isSchemeOpen_iff_exists_preimage] at hW
  obtain ⟨V₀, hV₀, rfl⟩ := hW
  rw [isOpen_yoneda_iff_isSchemeOpen, isSchemeOpen_iff_exists_preimage]
  refine ⟨(BigFppfOver.toScheme B S hS).map h '' V₀, hh V₀ hV₀, ?_⟩
  ext y
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨v, hv, hvy⟩
    obtain ⟨x, hx⟩ := surjective_pointsToScheme B S hS U v
    refine ⟨x, by rwa [hx], injective_pointsToScheme B S hS V ?_⟩
    rw [pointsToScheme_pointsMap_yoneda, hx, hvy]
  · rintro ⟨x, hx, hxy⟩
    refine ⟨pointsToScheme B S hS U x, hx, ?_⟩
    rw [← pointsToScheme_pointsMap_yoneda, hxy]

/-- A morphism of algebraic spaces that is flat and locally of finite presentation is open on
points. -/
theorem isOpenMap_pointsMap_of_isFlat_of_isLocallyOfFinitePresentation
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G)
    (hflat : IsFlat B S hS f) (hlfp : IsLocallyOfFinitePresentation B S hS f) :
    @IsOpenMap _ _ (pointTopology B S hS F) (pointTopology B S hS G)
      (pointsMap B S hS F f) := by
  obtain ⟨V, q, hqSurj, hqEtale⟩ := hG.exists_atlas
  obtain ⟨U, p, α, hcomm, hpSurj, hpEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hF hG f V q hqSurj hqEtale
  have : Flat ((BigFppfOver.toScheme B S hS).map α) :=
    hflat U V p q α hpEtale hqEtale hcomm.symm
  have : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map α) :=
    hlfp U V p q α hpEtale hqEtale hcomm.symm
  have : UniversallyOpen ((BigFppfOver.toScheme B S hS).map α) :=
    UniversallyOpen.of_flat _
  let _tU : TopologicalSpace (points B S hS (yoneda.obj U)) :=
    pointTopology B S hS (yoneda.obj U)
  let _tV : TopologicalSpace (points B S hS (yoneda.obj V)) :=
    pointTopology B S hS (yoneda.obj V)
  let _tF : TopologicalSpace (points B S hS F) := pointTopology B S hS F
  let _tG : TopologicalSpace (points B S hS G) := pointTopology B S hS G
  have hcompfun : pointsMap B S hS F f ∘ pointsMap B S hS (yoneda.obj U) p =
      pointsMap B S hS (yoneda.obj V) q ∘
        pointsMap B S hS (yoneda.obj U) (yoneda.map α) := by
    rw [← pointsMap_comp, ← pointsMap_comp, hcomm]
  refine IsOpenMap.of_comp (continuous_pointsMap B S hS p)
    ((presheafSurjective_iff_isSurjective_yoneda B S hS F hF U p).mp hpSurj) ?_
  rw [hcompfun]
  exact (AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafEtale B S hS q hqEtale).comp
    (isOpenMap_pointsMap_yonedaMap_of_isOpenMap B S hS α (Scheme.Hom.isOpenMap _))

end AlgebraicGeometry.Space

end
