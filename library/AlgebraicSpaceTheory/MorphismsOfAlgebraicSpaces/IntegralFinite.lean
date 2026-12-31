/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/IntegralFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteCoproduct
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteCoproduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.SheafCoproduct
public import Preliminaries.Categories.Limits.VanKampenCoproducts
public import Preliminaries.SitesAndSheaves.FiniteLimits
public import Preliminaries.SitesAndSheaves.UliftYonedaCoproduct
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria

/-!
# Finite morphisms of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isFinite_of_isPullback`: **Stacks 03ZS**, base change of finite
  morphisms.
* `AlgebraicGeometry.Space.isFinite_of_comp_of_isSeparated`: **Stacks 081Z, (1)**, if `f ≫ g` is
  finite and `g` is separated, then `f` is finite.
* `AlgebraicGeometry.Space.isQuasiFinite_of_isFinite`: **Stacks 04NY**, finite morphisms are
  quasi-finite.

## References

* [Stacks Project, Tag 03ZS](https://stacks.math.columbia.edu/tag/03ZS)
* [Stacks Project, Tag 04NY](https://stacks.math.columbia.edu/tag/04NY)
* [Stacks Project, Tag 081Z](https://stacks.math.columbia.edu/tag/081Z)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03ZS**, finite case. A base change of a finite morphism is finite. -/
@[stacks 03ZS "finite"]
theorem isFinite_of_isPullback {X' Y' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {g : Y' ⟶ Y} {k : X' ⟶ X} {f' : X' ⟶ Y'} (sq : IsPullback k f' f g)
    (hf : IsFinite B S hS f) : IsFinite B S hS f' :=
  (isFinite_iff_holdsOnAffineBaseChange f').2
    (HoldsOnAffineBaseChange.of_isPullback sq ((isFinite_iff_holdsOnAffineBaseChange f).1 hf))

/-- The base change `pullback.snd f g` of a finite morphism `f` is finite. -/
theorem isFinite_pullback_snd (f : X ⟶ Z) (g : Y ⟶ Z) (hf : IsFinite B S hS f) :
    IsFinite B S hS (pullback.snd f g) :=
  isFinite_of_isPullback B S hS (IsPullback.of_hasPullback f g) hf

/-- **Stacks 081Z, (1)**, finite case. If `f ≫ g` is finite and `g` is separated, then `f` is
finite. -/
@[stacks 081Z "part (1): finite", ega "II 6.1.5" "(v) finite"]
theorem isFinite_of_comp_of_isSeparated (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : IsFinite B S hS (f ≫ g)) (hg : IsSeparated B S hS g) :
    IsFinite B S hS f := by
  simpa using isFinite_comp B S hS
    (isFinite_of_isClosedImmersion B S hS _
      (isClosedImmersion_graph_of_isSeparated B S hS f g hg))
    (isFinite_pullback_snd B S hS (f ≫ g) g hfg)

/-- **Stacks 04NY.** A finite morphism of algebraic spaces is quasi-finite. -/
@[stacks 04NY]
theorem isQuasiFinite_of_isFinite (f : X ⟶ Y) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hf : IsFinite B S hS f) :
    IsQuasiFinite B S hS f := by
  have hrel := ((isFinite_iff_representable B S hS f hX hY).1 hf).2
  have hqf : MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS) ≤
      MorphismProperty.inverseImage
        ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
          (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u}))
        (BigFppfOver.toScheme B S hS) := by
    intro _ _ p hp
    have : _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map p) := hp
    exact ⟨inferInstance, inferInstance⟩
  have hqc : MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS) ≤
      MorphismProperty.inverseImage
        (@AlgebraicGeometry.QuasiCompact.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS) := by
    intro _ _ p hp
    have : _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map p) := hp
    exact (inferInstance : AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B S hS).map p))
  exact ⟨presheafImpliesHoldsOnEveryEtaleChart_locallyQuasiFinite B S hS f
      (MorphismProperty.relative_monotone hqf _ hrel),
    isQuasiCompact_of_presheaf_quasiCompact B S hS
      (MorphismProperty.relative_monotone hqc _ hrel)⟩

end AlgebraicGeometry.Space

end
