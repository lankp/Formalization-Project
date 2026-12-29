/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/IntegralFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteCoproductSpace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import SchemeTheory.MorphismsOfSchemes.FiniteCoproduct
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Permanence properties of integral and finite morphisms of algebraic spaces

A morphism of algebraic spaces over a scheme `S` is integral, respectively finite, when its
base change along every morphism out of an affine object of the big fppf site of `S` is
represented by an affine object whose projection to the test object is an integral,
respectively finite, morphism of schemes. This file proves that both properties are stable
under base change, that each descends from a composite along a separated second leg, that a
finite morphism is quasi-finite, and that a morphism out of a finite coproduct of algebraic
spaces is finite as soon as its restriction to every summand is.

## Main results

* `AlgebraicGeometry.Space.isIntegralHom_of_isPullback` and
  `AlgebraicGeometry.Space.isFinite_of_isPullback`: a base change of an integral, respectively
  finite, morphism is integral, respectively finite.
  `AlgebraicGeometry.Space.isIntegralHom_pullback_snd` and
  `AlgebraicGeometry.Space.isFinite_pullback_snd` are the same for the chosen fibre product.
* `AlgebraicGeometry.Space.isIntegralHom_of_comp_of_isSeparated` and
  `AlgebraicGeometry.Space.isFinite_of_comp_of_isSeparated`: if a composite is integral,
  respectively finite, and its second leg is separated, then its first leg is integral,
  respectively finite.
* `AlgebraicGeometry.Space.isQuasiFinite_of_isFinite`: a finite morphism is quasi-finite.

## References

* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
* [Stacks Project, Tag 03ZS](https://stacks.math.columbia.edu/tag/03ZS)
* [Stacks Project, Tag 04NY](https://stacks.math.columbia.edu/tag/04NY)
* [Stacks Project, Tag 081Y](https://stacks.math.columbia.edu/tag/081Y)
* [Stacks Project, Tag 081Z](https://stacks.math.columbia.edu/tag/081Z)
* [Stacks Project, Tag 0CYI](https://stacks.math.columbia.edu/tag/0CYI)
* [Stacks Project, Tag 0CZ2](https://stacks.math.columbia.edu/tag/0CZ2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Base change -/

/-- A base change of a finite morphism of algebraic spaces over `S` is finite. -/
@[stacks 03ZS "finite"]
theorem isFinite_of_isPullback {X' Y' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {g : Y' ⟶ Y} {k : X' ⟶ X} {f' : X' ⟶ Y'} (sq : IsPullback k f' f g)
    (hf : IsFinite B S hS f) : IsFinite B S hS f' :=
  (isFinite_iff_holdsOnAffineBaseChange f').2
    (HoldsOnAffineBaseChange.of_isPullback sq ((isFinite_iff_holdsOnAffineBaseChange f).1 hf))

/-- The second projection of the chosen fibre product of a finite morphism of algebraic
spaces along an arbitrary morphism is finite. -/
theorem isFinite_pullback_snd (f : X ⟶ Z) (g : Y ⟶ Z) (hf : IsFinite B S hS f) :
    IsFinite B S hS (pullback.snd f g) :=
  isFinite_of_isPullback B S hS (IsPullback.of_hasPullback f g) hf

/-! ### Permanence along a separated morphism -/

/-- If a composite of morphisms of algebraic spaces over `S` is finite and its second leg is
separated, then its first leg is finite. -/
@[stacks 081Z "part (1): finite", ega "II 6.1.5" "(v) finite"]
theorem isFinite_of_comp_of_isSeparated (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : IsFinite B S hS (f ≫ g)) (hg : IsSeparated B S hS g) :
    IsFinite B S hS f := by
  simpa using isFinite_comp B S hS
    (isFinite_of_isClosedImmersion B S hS _
      (isClosedImmersion_graph_of_isSeparated B S hS f g hg))
    (isFinite_pullback_snd B S hS (f ≫ g) g hfg)

/-! ### Quasi-finiteness -/

/-- A finite morphism of algebraic spaces over `S` is quasi-finite. -/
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
