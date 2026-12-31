/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/SchemeTheoreticImageDense.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImagePoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImageSiteOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDiagonalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import Preliminaries.Topology.Constructible.MeetConstructible
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.Etale.OpenImmersionCriterion
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import SchemeTheory.TopologiesOnSchemes.Size.UniversallyClosedCutoff
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic

/-!
# The support of the scheme-theoretic image

Let `f` be a morphism of algebraic spaces whose scheme-theoretic image commutes with étale base
change of the target. The points of the scheme-theoretic image form the closure of the image of `f`.

## References

* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 082X](https://stacks.math.columbia.edu/tag/082X)
* [Stacks Project, Tag 082Z](https://stacks.math.columbia.edu/tag/082Z)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] pointTopology

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `g : V ⟶ Y` be a morphism such that `X ×_Y V` has no points and the scheme-theoretic image
of `f : X ⟶ Y` commutes with base change along `g`. No point of `V` maps to a point of the
scheme-theoretic image of `f`. -/
private theorem preimage_range_pointsMap_ι_schemeTheoreticImage_eq_empty
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : V ⟶ Y)
    (hV : IsAlgebraicSpace B S hS V)
    (hempty : IsEmpty (points B S hS (pullback f g)))
    (hbc : schemeTheoreticImageSubfunctor B S hS (pullback.snd f g) =
      (schemeTheoreticImageSubfunctor B S hS f).preimage g) :
    pointsMap B S hS V g ⁻¹'
        Set.range (pointsMap B S hS (schemeTheoreticImageSubfunctor B S hS f).toFunctor
          (schemeTheoreticImageSubfunctor B S hS f).ι) = ∅ := by
  have hle : (schemeTheoreticImageSubfunctor B S hS f).preimage g ≤
      (⊥ : Subfunctor V).sheafify (BigFppfOver.topology B S hS) := by
    rw [← hbc]
    exact schemeTheoreticImageSubfunctor_le_sheafify_bot_of_isEmpty_points B S hS
      (pullback.snd f g) hV hempty
  rw [← Set.image_univ (f := pointsMap B S hS
      (schemeTheoreticImageSubfunctor B S hS f).toFunctor
      (schemeTheoreticImageSubfunctor B S hS f).ι),
    preimage_image_pointsMap_of_isPullback B S hS
      (Subfunctor.isPullback_preimage g (schemeTheoreticImageSubfunctor B S hS f)) Set.univ,
    Set.preimage_univ, Set.image_univ]
  exact range_pointsMap_ι_eq_empty_of_le_sheafify_bot B S hS hle

/-- If the scheme-theoretic image of `f` commutes with étale base change of the target, then its
points form the closure of the image of `f`. -/
theorem range_pointsMap_ι_schemeTheoreticImage_eq_closure (f : X ⟶ Y)
    (hY : IsAlgebraicSpace B S hS Y)
    (h3 : ∀ (V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (g : V ⟶ Y),
      IsAlgebraicSpace B S hS V → IsEtale B S hS g →
        schemeTheoreticImageSubfunctor B S hS (pullback.snd f g) =
          (schemeTheoreticImageSubfunctor B S hS f).preimage g) :
    Set.range (pointsMap B S hS (schemeTheoreticImageSubfunctor B S hS f).toFunctor
        (schemeTheoreticImageSubfunctor B S hS f).ι) =
      closure (Set.range (pointsMap B S hS X f)) := by
  refine Set.Subset.antisymm ?_
    (closure_range_pointsMap_subset_range_pointsMap_schemeTheoreticImage B S hS f hY)
  -- the open subspace of `Y` on the complement of the closure of the image
  set W := openSubspaceOfPoints B S hS Y (closure (Set.range (pointsMap B S hS X f)))ᶜ
  have hW : IsOpenSubspace B S hS W :=
    isOpenSubspace_openSubspaceOfPoints B S hS hY _ isClosed_closure.isOpen_compl
  have hWrange : Set.range (pointsMap B S hS W.toFunctor W.ι) =
      (closure (Set.range (pointsMap B S hS X f)))ᶜ :=
    range_pointsMap_ι_openSubspaceOfPoints B S hS _
  have hempty : IsEmpty (points B S hS (pullback f W.ι)) := by
    refine ⟨fun w ↦ ?_⟩
    have hmem := hWrange.le (Set.mem_range_self
      (pointsMap B S hS (pullback f W.ι) (pullback.snd f W.ι) w))
    rw [← pointsMap_apply_comm B S hS (pullback.condition (f := f) (g := W.ι)) w] at hmem
    exact hmem (subset_closure (Set.mem_range_self _))
  have hpre := preimage_range_pointsMap_ι_schemeTheoreticImage_eq_empty B S hS f W.ι hW.1 hempty
    (h3 W.toFunctor W.ι hW.1 (isEtale_ι_of_isOpenSubspace hW))
  rw [Set.eq_empty_iff_forall_notMem] at hpre
  intro x hx
  by_contra hxT
  obtain ⟨w, rfl⟩ := hWrange.ge hxT
  exact hpre w hx

/-- If the scheme-theoretic image of `f` commutes with étale base change of the target, then the
image of `f` is dense in it. -/
theorem denseRange_pointsMap_toSchemeTheoreticImage (f : X ⟶ Y)
    (hY : IsAlgebraicSpace B S hS Y)
    (h3 : ∀ (V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (g : V ⟶ Y),
      IsAlgebraicSpace B S hS V → IsEtale B S hS g →
        schemeTheoreticImageSubfunctor B S hS (pullback.snd f g) =
          (schemeTheoreticImageSubfunctor B S hS f).preimage g) :
    DenseRange (pointsMap B S hS X (toSchemeTheoreticImage B S hS f)) := by
  have hι : Topology.IsEmbedding (pointsMap B S hS
      (schemeTheoreticImageSubfunctor B S hS f).toFunctor
      (schemeTheoreticImageSubfunctor B S hS f).ι) :=
    isEmbedding_pointsMap_of_isImmersion B S hS hY _
      (isImmersion_of_isClosedImmersion B S hS
        (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS f hY).2)
  refine dense_iff_closure_eq.2 ?_
  rw [hι.toIsInducing.closure_eq_preimage_closure_image, ← Set.range_comp, ← pointsMap_comp,
    toSchemeTheoreticImage_ι,
    ← range_pointsMap_ι_schemeTheoreticImage_eq_closure B S hS f hY h3, Set.preimage_range]

end AlgebraicGeometry.Space

end
