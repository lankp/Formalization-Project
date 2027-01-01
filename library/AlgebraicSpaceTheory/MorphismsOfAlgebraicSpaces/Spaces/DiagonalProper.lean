/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DiagonalProper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Separated morphisms have a proper diagonal

## Main results

* `AlgebraicGeometry.Space.isProper_diagonal_of_isSeparated`: the diagonal of a separated morphism
  is proper ([Stacks, Tag 04Y0], (1) ⟹ (3)).
* `AlgebraicGeometry.Space.isClosedImmersion_of_mono_of_charts`: a universally closed monomorphism
  locally of finite type is a closed immersion.
* `AlgebraicGeometry.Space.isSeparated_of_diagonal_charts`: `f` is separated if its diagonal is
  universally closed and locally of finite type.

## References

* [Stacks Project, Tag 04XV](https://stacks.math.columbia.edu/tag/04XV)
* [Stacks Project, Tag 04XZ](https://stacks.math.columbia.edu/tag/04XZ)
* [Stacks Project, Tag 04Y0](https://stacks.math.columbia.edu/tag/04Y0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 04XV, (6) ⟹ (1)**, for algebraic spaces. A monomorphism whose represented base changes
are universally closed and locally of finite type is a closed immersion. -/
theorem isClosedImmersion_of_mono_of_charts (g : X ⟶ Y) (hmono : Mono g)
    (hLFT : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g)
    (hUC : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.UniversallyClosed.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g) :
    IsClosedImmersion B S hS g := by
  refine ⟨hLFT.1, ?_⟩
  intro A C c fst snd sq
  have : AlgebraicGeometry.LocallyOfFiniteType
      ((BigFppfOver.toScheme B S hS).map snd) := hLFT.2 c fst snd sq
  have : AlgebraicGeometry.UniversallyClosed
      ((BigFppfOver.toScheme B S hS).map snd) := hUC.2 c fst snd sq
  have : Mono snd := yoneda.mono_of_mono_map
    (MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := MorphismProperty.monomorphisms _) sq hmono)
  exact (AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono
    ((BigFppfOver.toScheme B S hS).map snd)).2 ⟨⟨⟩, inferInstance⟩

/-- A morphism is separated if the represented base changes of its diagonal are universally closed
and locally of finite type. -/
theorem isSeparated_of_diagonal_charts (f : X ⟶ Y)
    (hLFT : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.diagonal f))
    (hUC : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.UniversallyClosed.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.diagonal f)) :
    IsSeparated B S hS f :=
  isClosedImmersion_of_mono_of_charts B S hS (pullback.diagonal f) inferInstance hLFT hUC

/-- **Stacks 04Y0, (1) ⟹ (3).** The diagonal of a separated morphism of algebraic spaces is proper.
-/
theorem isProper_diagonal_of_isSeparated (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsSeparated B S hS f) :
    IsProper B S hS (pullback.diagonal f) :=
  isProper_of_isClosedImmersion B S hS hX
    (isAlgebraicSpace_pullback B S hS f f hX hX hY) (pullback.diagonal f) hf

end AlgebraicGeometry.Space

end
