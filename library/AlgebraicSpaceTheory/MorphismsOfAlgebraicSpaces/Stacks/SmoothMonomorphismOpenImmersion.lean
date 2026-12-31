/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/SmoothMonomorphismOpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothSourceLocalityTransfer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteSeparatedRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedMonoCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsInducingTransfer
public import Preliminaries.Categories.FiberedCategory.CategoryOfElements
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoids.Split

/-!
# Smooth monomorphisms are open immersions

A smooth monomorphism of algebraic spaces is an open immersion.

## References

* [Stacks Project, Tag 025G](https://stacks.math.columbia.edu/tag/025G)
* [Stacks Project, Tag 02VL](https://stacks.math.columbia.edu/tag/02VL)
* [Stacks Project, Tag 02WZ](https://stacks.math.columbia.edu/tag/02WZ)
* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 03XX](https://stacks.math.columbia.edu/tag/03XX)
* [Stacks Project, Tag 03ZC](https://stacks.math.columbia.edu/tag/03ZC)
* [Stacks Project, Tag 03ZE](https://stacks.math.columbia.edu/tag/03ZE)
* [Stacks Project, Tag 0418](https://stacks.math.columbia.edu/tag/0418)
* [Stacks Project, Tag 0429](https://stacks.math.columbia.edu/tag/0429)
* [Stacks Project, Tag 042M](https://stacks.math.columbia.edu/tag/042M)
* [Stacks Project, Tag 0463](https://stacks.math.columbia.edu/tag/0463)
* [Stacks Project, Tag 04XB](https://stacks.math.columbia.edu/tag/04XB)
* [Stacks Project, Tag 04YL](https://stacks.math.columbia.edu/tag/04YL)
* [Stacks Project, Tag 04ZW](https://stacks.math.columbia.edu/tag/04ZW)
* [Stacks Project, Tag 06FC](https://stacks.math.columbia.edu/tag/06FC)
* [Stacks Project, Tag 06FM](https://stacks.math.columbia.edu/tag/06FM)
* [Stacks Project, Tag 06MH](https://stacks.math.columbia.edu/tag/06MH)
* [Stacks Project, Tag 075U](https://stacks.math.columbia.edu/tag/075U)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u w

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A monomorphism of algebraic spaces that is locally of finite type is representable by schemes.
-/
theorem relativelyRepresentable_of_mono_of_isLocallyOfFiniteType (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hft : IsLocallyOfFiniteType B S hS f) (hmono : Mono f) :
    yoneda.relativelyRepresentable f :=
  have h := isSeparated_isLocallyQuasiFinite_of_isLocallyOfFiniteType_mono B S hS f ⟨hft, hmono⟩
  relativelyRepresentable_of_isLocallyQuasiFinite_isSeparated B S hS f hX hY h.2 h.1

/-- Let `f` be a smooth morphism of algebraic spaces that is representable by schemes. Then each
base change of `f` to a scheme is a smooth morphism of schemes. -/
private theorem presheaf_smooth_of_isSmooth (f : X ⟶ Y) (hY : IsAlgebraicSpace B S hS Y)
    (hrep : yoneda.relativelyRepresentable f) (hsm : IsSmooth B S hS f) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Smooth.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) f := by
  have : MorphismProperty.IsLocalAtTarget
      (@Smooth.{u} : MorphismProperty Scheme.{u}) Scheme.fppfPrecoverage :=
    MorphismProperty.IsLocalAtTarget.of_le Scheme.fppfPrecoverage_le_fpqcPrecoverage
  have := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))
  obtain ⟨U, q, hqS, hqE⟩ := hY.exists_atlas
  rw [presheaf_inverseImage_iff_atlas_snd B S hS
    (@Smooth.{u} : MorphismProperty Scheme.{u}) f hrep U q hqS hqE]
  exact hsm _ _ (hrep.fst q) q (hrep.snd q)
    (MorphismProperty.IsStableUnderBaseChange.of_isPullback (hrep.isPullback q).flip hqE) hqE
    (hrep.isPullback q).w.symm

/-- A smooth monomorphism of algebraic spaces is an open immersion. -/
theorem isOpenImmersion_of_isSmooth_of_mono (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hsm : IsSmooth B S hS f) (hmono : Mono f) :
    IsOpenImmersion B S hS f := by
  have hrep := relativelyRepresentable_of_mono_of_isLocallyOfFiniteType B S hS f hX hY
    (isLocallyOfFiniteType_of_isSmooth B S hS hsm) hmono
  refine ⟨hrep, fun a b g fst snd sq ↦ ?_⟩
  have : Smooth ((BigFppfOver.toScheme B S hS).map snd) :=
    (presheaf_smooth_of_isSmooth B S hS f hY hrep hsm).property g fst snd sq
  have := hmono
  have : Mono (yoneda.map snd) := sq.mono_snd_of_mono
  have : Mono snd := Functor.mono_of_mono_map yoneda inferInstance
  have : Mono ((BigFppfOver.toScheme B S hS).map snd) := (BigFppfOver.toScheme B S hS).map_mono snd
  exact IsOpenImmersion.of_flat_of_mono ((BigFppfOver.toScheme B S hS).map snd)

/-- An étale monomorphism of algebraic spaces is an open immersion. -/
theorem isOpenImmersion_of_isEtale_of_mono (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (het : IsEtale B S hS f) (hmono : Mono f) :
    IsOpenImmersion B S hS f :=
  isOpenImmersion_of_isSmooth_of_mono B S hS f hX hY (isSmooth_of_isEtale B S hS hY het) hmono

end Space

end AlgebraicGeometry

end
