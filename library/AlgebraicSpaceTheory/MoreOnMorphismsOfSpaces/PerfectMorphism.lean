/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/Perfect.lean,
FinitePresentation.lean, PerfectComposition.lean, PerfectFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleChartFlatBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.MoreOnAlgebra.PerfectPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.SingleOfCanonical
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.FiniteTorDimension
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.FlatBaseChange
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.FppfDescent
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.EtaleLocalAtSource

/-!
# Perfect morphisms of algebraic spaces

## Main definitions

* `IsPerfect`: perfect morphisms of algebraic spaces.

## Main results

* `isFlat_and_isPerfect_iff_isFlat_and_isLocallyOfFinitePresentation`: a flat morphism is perfect
  if and only if it is locally of finite presentation.
* `isPerfect_comp`: composition.
* `isPerfect_of_isPullback_of_isFlat`: flat base change.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 06BZ, 06C0, 06C1, 06C2
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Perfectness of morphisms of schemes is étale local on source and target. -/
theorem Perfect.isEtaleLocalOnSourceAndTarget : IsEtaleLocalOnSourceAndTarget (@Perfect.{u}) :=
  have := Perfect.respectsRight_etale.{u}
  isEtaleLocalOnSourceAndTarget_of_flat _ fun f g _ hf ↦
    let : Perfect f := hf
    perfect_pullback_snd f g

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism of algebraic spaces over `S` is *perfect* if the morphism of schemes that it induces
on étale charts is always perfect. -/
@[stacks 06BZ "part (1): perfect morphism"]
abbrev IsPerfect (f : X ⟶ Y) : Prop :=
  HoldsOnEveryEtaleChart B S hS
    (@AlgebraicGeometry.Perfect.{u} : MorphismProperty Scheme.{u}) f

/-- A morphism of algebraic spaces is flat and perfect if and only if it is flat and locally of
finite presentation. -/
@[stacks 06C2]
theorem isFlat_and_isPerfect_iff_isFlat_and_isLocallyOfFinitePresentation (f : X ⟶ Y) :
    (IsFlat B S hS f ∧ IsPerfect B S hS f) ↔
      (IsFlat B S hS f ∧ IsLocallyOfFinitePresentation B S hS f) := by
  refine and_congr_right fun hf ↦ ?_
  have key {U V : BigFppfOver B S hS} {a : yoneda.obj U ⟶ X} {b : yoneda.obj V ⟶ Y} {h : U ⟶ V}
      (ha) (hb) (hc) := and_congr_right_iff.mp
    (flat_and_perfect_iff_flat_and_locallyOfFinitePresentation
      ((BigFppfOver.toScheme B S hS).map h)) (hf U V a b h ha hb hc)
  exact ⟨fun H U V a b h ha hb hc ↦ (key ha hb hc).mp (H U V a b h ha hb hc),
    fun H U V a b h ha hb hc ↦ (key ha hb hc).mpr (H U V a b h ha hb hc)⟩

/-- The composite of two perfect morphisms of algebraic spaces is perfect. -/
@[stacks 06C1]
theorem isPerfect_comp {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsPerfect B S hS f) (hg : IsPerfect B S hS g) : IsPerfect B S hS (f ≫ g) :=
  holdsOnEveryEtaleChart_comp B S hS _ Perfect.isEtaleLocalOnSourceAndTarget hX hY hZ f g hf hg

/-- The base change of a perfect morphism of algebraic spaces along a flat morphism is perfect. -/
@[stacks 06C0]
theorem isPerfect_of_isPullback_of_isFlat {X Y Y' Z : AlgebraicSpaces B S hS} {f : X ⟶ Z}
    {g : Y ⟶ Z} {f' : Y' ⟶ Y} {g' : Y' ⟶ X} (sq : IsPullback f' g' g f)
    (hf : IsFlat B S hS f.hom) (hg : IsPerfect B S hS g.hom) : IsPerfect B S hS g'.hom :=
  holdsOnEveryEtaleChart_of_isPullback_of_isFlat B S hS Perfect.isEtaleLocalOnSourceAndTarget
    (fun f g _ hf ↦
      let : Perfect f := hf
      perfect_pullback_snd f g) sq hf hg

end Space

end AlgebraicGeometry
