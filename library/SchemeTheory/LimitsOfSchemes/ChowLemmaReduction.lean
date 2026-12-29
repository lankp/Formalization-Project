/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/ChowLemmaReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.ChowLemma
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Diagonal
public import SchemeTheory.LimitsOfSchemes.LimitDescentGlueing.Glueing
public import SchemeTheory.LimitsOfSchemes.NoetherianApproximation.Absolute
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic

/-!
# Chow's lemma over a quasi-compact quasi-separated base, reduced to the Noetherian case

**Chow's lemma** (Stacks 0202) says that a separated morphism of finite type `f : X ⟶ S` over a
quasi-compact, quasi-separated base admits a Chow modification in the sense of
`AlgebraicGeometry.HasChowModification`. The Stacks proof deduces it from Chow's lemma over a
*Noetherian* base (Stacks 0200) by absolute Noetherian approximation, in two reductions:

1. replace `X` by a scheme `Y` that is separated and of finite **presentation** over `S` and into
   which `X` closed-immerses (Stacks 01ZJ);
2. write `S = lim Sᵢ` as a limit of Noetherian schemes with affine transition morphisms (Stacks
   01ZA), descend `Y` to a scheme `Yᵢ` of finite presentation over some `Sᵢ` (Stacks 01ZM part
   (1)), arrange that `Yᵢ ⟶ Sᵢ` is separated by passing to a later stage (Stacks 01ZQ), and apply
   Chow's lemma over the Noetherian base `Sᵢ`.

This file carries out reduction 2 in full, as `hasChowModification_of_finitePresentation`: Chow's
lemma for a separated morphism of finite presentation over a quasi-compact, quasi-separated base
is a consequence of Chow's lemma over a Noetherian base and nothing else. Reduction 1 is then a
single application of `AlgebraicGeometry.HasChowModification.of_isClosedImmersion`, recorded as
`hasChowModification_of_isClosedImmersion_of_finitePresentation`, which takes the embedding of
Stacks 01ZJ as data.

Chow's lemma over a Noetherian base is not proved here; it is carried as the hypothesis
`AlgebraicGeometry.ChowOverNoetherianBase`, which states exactly Stacks 0200 (without its
supplementary assertion that the modification can be taken to be an isomorphism over a dense
open, which `AlgebraicGeometry.HasChowModification` does not record).

## Implementation notes

The three inputs used here are stated in three different idioms, and the proof spends most of its
length translating between them. Stacks 01ZA
(`AlgebraicGeometry.exists_isLimit_finiteType`) produces a diagram indexed by the opposite of a
directed preorder; Stacks 01ZM part (1)
(`AlgebraicGeometry.LimitDescent.exists_isPullback_of_finitePresentation_of_essentiallySmall`)
is phrased with `CategoryTheory.IsPullback`; and Stacks 01ZQ
(`AlgebraicGeometry.exists_isSeparated_baseChange_of_isLimit`) is phrased with
`CategoryTheory.Over.pullback`. The bridge between the last two idioms is
`AlgebraicGeometry.isSeparated_overPullback_map_left_iff`: a morphism of schemes over `T`, viewed
as a morphism to the terminal object `CategoryTheory.Over.mk (𝟙 T)` of the over category, has the
projection `pullback.snd` of its base change for underlying morphism, up to the canonical
isomorphism `pullback (𝟙 T) g ≅ T'`.

Finite type is expressed, as elsewhere in this development, by `LocallyOfFiniteType` together
with `QuasiCompact`, and "quasi-compact and quasi-separated scheme" by `CompactSpace` together
with `QuasiSeparatedSpace`.

## References

* [Stacks Project, Tag 0202](https://stacks.math.columbia.edu/tag/0202)
* [Stacks Project, Tag 0200](https://stacks.math.columbia.edu/tag/0200)
* [Stacks Project, Tag 01ZJ](https://stacks.math.columbia.edu/tag/01ZJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.Over

/-- The underlying morphism of the base change of a morphism in an over category commutes with
the projections to the new base: this is `CategoryTheory.Over.w` for `Over.pullback g`, with the
structure morphisms of the base-changed objects unfolded to projections. -/
theorem pullback_map_left_comp_snd {C : Type u} [Category.{v} C] {T T' : C} (g : T' ⟶ T)
    [HasPullbacksAlong g] {X Y : Over T} (f : X ⟶ Y) :
    ((Over.pullback g).map f).left ≫ pullback.snd Y.hom g = pullback.snd X.hom g := by
  simp

end CategoryTheory.Over

namespace AlgebraicGeometry

/-- Separatedness of the base change of a morphism of schemes over `T`, as `Over.pullback`
produces it from a morphism to the terminal object `Over.mk (𝟙 T)` of the over category, is
separatedness of the projection `pullback.snd`. The two differ by the canonical isomorphism
`pullback (𝟙 T) g ≅ T'`. -/
theorem isSeparated_overPullback_map_left_iff {T T' : Scheme.{u}} (g : T' ⟶ T) {Y : Scheme.{u}}
    (p : Y ⟶ T) (f : Over.mk p ⟶ Over.mk (𝟙 T)) :
    IsSeparated ((Over.pullback g).map f).left ↔ IsSeparated (pullback.snd p g) := by
  have hw : ((Over.pullback g).map f).left ≫ pullback.snd (𝟙 T) g = pullback.snd p g :=
    Over.pullback_map_left_comp_snd g f
  constructor
  · intro _
    rw [← hw]
    infer_instance
  · intro h
    have h' : IsSeparated (pullback.snd p g ≫ inv (pullback.snd (𝟙 T) g)) := inferInstance
    rwa [← hw, Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h'

end AlgebraicGeometry

end
