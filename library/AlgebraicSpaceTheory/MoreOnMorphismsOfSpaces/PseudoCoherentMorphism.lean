/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/Basic.lean,
Noetherian.lean, FlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleChartFlatBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.EtaleLocalAtSource
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.FlatBaseChange
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.Noetherian

/-!
# Pseudo-coherent morphisms of algebraic spaces

## Main definitions

* `IsPseudoCoherent`: pseudo-coherent morphisms of algebraic spaces.

## Main results

* `isPseudoCoherent_iff_isLocallyOfFiniteType`: over a locally Noetherian algebraic space, a
  morphism is pseudo-coherent if and only if it is locally of finite type.
* `isPseudoCoherent_of_isPullback_of_isFlat`: flat base change.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 06BR, 06BS, 06BX
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The composite of a pseudo-coherent morphism of schemes with an étale morphism is
pseudo-coherent. -/
theorem PseudoCoherent.respectsRight_etale :
    MorphismProperty.RespectsRight (@PseudoCoherent.{u}) (@Etale.{u}) where
  postcomp i hi f hf := by
    let : Etale i := hi
    let : PseudoCoherent f := hf
    infer_instance

/-- Pseudo-coherence of morphisms of schemes is étale local on source and target. -/
theorem PseudoCoherent.isEtaleLocalOnSourceAndTarget :
    IsEtaleLocalOnSourceAndTarget (@PseudoCoherent.{u}) :=
  have := PseudoCoherent.respectsRight_etale.{u}
  isEtaleLocalOnSourceAndTarget_of_flat _ fun f g _ hf ↦
    let : PseudoCoherent f := hf
    pseudoCoherent_pullback_snd f g

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism of algebraic spaces over `S` is *pseudo-coherent* if the morphism of schemes that it
induces on étale charts is always pseudo-coherent. -/
@[stacks 06BR "part (1): pseudo-coherent morphism"]
abbrev IsPseudoCoherent (f : X ⟶ Y) : Prop :=
  HoldsOnEveryEtaleChart B S hS
    (@AlgebraicGeometry.PseudoCoherent.{u} : MorphismProperty Scheme.{u}) f

/-- A morphism to a locally Noetherian algebraic space is pseudo-coherent if and only if it is
locally of finite type. -/
@[stacks 06BX]
theorem isPseudoCoherent_iff_isLocallyOfFiniteType (hY : IsAlgebraicSpace B S hS Y)
    (hYN : HasEtaleLocalProperty B S hS Y fun T : Scheme.{u} ↦ IsLocallyNoetherian T)
    (f : X ⟶ Y) : IsPseudoCoherent B S hS f ↔ IsLocallyOfFiniteType B S hS f := by
  constructor <;> intro H U V a b h ha hb hc <;>
    have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj V) :=
      (exists_atlas_iff_forall_etale B S hS Y _ hY).mp hYN V b hb
  all_goals
    simpa only [_root_.AlgebraicGeometry.pseudoCoherent_iff_locallyOfFiniteType] using
      H U V a b h ha hb hc

/-- The base change of a pseudo-coherent morphism of algebraic spaces along a flat morphism is
pseudo-coherent. -/
@[stacks 06BS]
theorem isPseudoCoherent_of_isPullback_of_isFlat {X Y Y' Z : AlgebraicSpaces B S hS} {f : X ⟶ Z}
    {g : Y ⟶ Z} {f' : Y' ⟶ Y} {g' : Y' ⟶ X} (sq : IsPullback f' g' g f)
    (hf : IsFlat B S hS f.hom) (hg : IsPseudoCoherent B S hS g.hom) :
    IsPseudoCoherent B S hS g'.hom :=
  holdsOnEveryEtaleChart_of_isPullback_of_isFlat B S hS
    PseudoCoherent.isEtaleLocalOnSourceAndTarget (fun f g _ hf ↦
      let : PseudoCoherent f := hf
      pseudoCoherent_pullback_snd f g) sq hf hg

end Space

end AlgebraicGeometry
