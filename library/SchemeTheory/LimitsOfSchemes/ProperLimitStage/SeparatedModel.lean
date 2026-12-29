/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperLimitStage/SeparatedModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.LimitDescentGlueing.Glueing
public import SchemeTheory.LimitsOfSchemes.AffineNoetherianApproximation
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import SchemeTheory.LimitsOfSchemes.ProperImageSystemModels
public import SchemeTheory.LimitsOfSchemes.ProperLimitStage.AffineModel
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A separated model of a morphism over the Noetherian approximation of an affine base

`StacksFrontier/AlgebraicGeometry/AffineStageDescent/Basic.lean` writes a scheme of finite
presentation over `Spec R` as the base change of a scheme of finite presentation over `Spec ℤ[i]`
for some finite subset `i` of `R`, by [Stacks, Tag 01ZM] part (1).
`library/SchemeTheory/LimitsOfSchemes/ProperLimitStage/AffineModel.lean` turns such a model into a
*proper* model over a later stage, by [Stacks, Tag 081F] with Chow's lemma discharged over the
Noetherian stage, but it asks for the model to be **separated** and does not produce one.

This file produces one. [Stacks, Tag 01ZQ] says that a morphism over a stage which is separated
after base change to the limit is separated after base change to some later stage, so it suffices
to replace the model of Tag 01ZM part (1) by its base change to the stage that Tag 01ZQ supplies:
the base change is again of finite presentation, and the limit is unchanged.

The two descents are stated at different spellings — Tag 01ZQ speaks of a *morphism* of schemes
over a stage and asks for properties of its left component, while Tag 01ZM part (1) delivers an
*object* of a category of schemes over a stage — and the translation between them is the one
already recorded for the image system of a good diagram
(`AlgebraicGeometry.overPullback_map_terminal_iff`,
`AlgebraicGeometry.prop_of_overIso`, `AlgebraicGeometry.overPullbackObj_shiftIso`), applied here
at the morphism `Xᵢ ⟶ Over.mk (𝟙 (Spec ℤ[i]))` to the terminal object. Nothing new is needed for
it.

## Main results

* `AlgebraicGeometry.finitePresentation_overPullbackObj`: the structure morphism of a base change
  of an object of finite presentation over the base is of finite presentation.
* `AlgebraicGeometry.exists_isSeparated_overPullback_of_isLimit`: Tag 01ZQ for the structure
  morphism of an object over a stage, rather than for a morphism of such objects.

## Implementation notes

No Stacks attribute is attached to any of these. Tag 01ZQ is already carried by
`AlgebraicGeometry.exists_isSeparated_baseChange_of_isLimit`, whose statement is the tag's own; the
first two results below are that theorem at a different spelling and at one particular system, and
a second attribute would put one tag on two unidentified constants. Tag 081F is withheld for the
reason `library/SchemeTheory/CohomologyOfSchemes/ProperLimitStage/NoetherianChow.lean` records:
Chow's
lemma is available only over a Noetherian base, [Stacks, Tag 0200], and not over the
quasi-compact quasi-separated base of [Stacks, Tag 0202].

**A model theorem that drops the isomorphism cannot be used, and this file used to drop it.**
`AlgebraicGeometry.exists_isProper_model_of_finitePresentation_specAdjoinFinsetDiagram` takes the
isomorphism `X ≅ Xᵢ ×_{Spec ℤ[i]} Spec R` of Tag 01ZM part (1) as a hypothesis, consumes it to
move properness, and does not return it; the earlier form of
`AlgebraicGeometry.exists_isProper_model_baseChange_specAdjoinFinsetDiagram` inherited that and so
produced a proper scheme over a stage with nothing relating it to `X`. Every consumer of the
limit-descent argument computes on `X` *through* the model, so the isomorphism is the part that
makes the statement usable, and it is now in the conclusion of all three model theorems. The
weaker statement is recoverable from the stronger one at the identity transition, so nothing was
lost by the change.

**No system of base changes has to be constructed.** Separatedness at a finite stage is an
eventual statement, and the absolute form of that statement, [Stacks, Tag 086Q], would need the
base changes of the model along the transitions to be exhibited as an inverse system with limit
the source over `Spec R`. Tag 01ZQ is that statement for a morphism over a varying stage and
needs none of it; it is applied here to the morphism from the model to the terminal object, whose
left component is the model's own structure morphism.

`AlgebraicGeometry.exists_isSeparated_overPullback_of_isLimit` places no smallness hypothesis on
the index category, because its morphisms are required to live in the universe of its objects and
`CategoryTheory.EssentiallySmall` is then found by instance search. That is the shape in which Tag
01ZQ is stated, and it is the shape the system of the finitely generated subalgebras of a ring
has.

The separatedness hypothesis of the last two results is the one place where a morphism property of
the *limit* is used, and it is free in the application: a proper morphism is separated, so the
composite below asks only that the morphism over `Spec R` be proper and of finite presentation —
which is exactly what [Stacks, Tag 09ZR] delivers.

## References

* [Stacks Project, Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)
* [Stacks Project, Tag 01ZQ](https://stacks.math.columbia.edu/tag/01ZQ)
* [Stacks Project, Tag 01TS](https://stacks.math.columbia.edu/tag/01TS)
* [Stacks Project, Tag 081F](https://stacks.math.columbia.edu/tag/081F)
* [Stacks Project, Tag 0E7D](https://stacks.math.columbia.edu/tag/0E7D)
* [Stacks Project, Tag 0EX4](https://stacks.math.columbia.edu/tag/0EX4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

universe v u

/-- **Finite presentation of a base change, in the object spelling.** If the structure morphism of
`Z : CategoryTheory.Over S` is of finite presentation, so is the structure morphism of its base
change along `b : T ⟶ S`. -/
lemma finitePresentation_overPullbackObj {S T : Scheme.{u}} (b : T ⟶ S) (Z : Over S)
    (hZ : FinitePresentation Z.hom) : FinitePresentation ((Over.pullback b).obj Z).hom :=
  FinitePresentation.of_isPullback (IsPullback.of_hasPullback Z.hom b) hZ

/-- **Separatedness descends to a finite stage, for the structure morphism of an object over a
stage.** Let `D` be a cofiltered inverse system of quasi-compact quasi-separated schemes with
affine transition morphisms and limit cone `c`, and let `Z` be a quasi-compact quasi-separated
scheme over the stage `D.obj i₀`. If the base change of `Z` to the limit is separated over the
limit, then the base change of `Z` to `D.obj i` is separated over `D.obj i` for some later stage
`i`.

This is [Stacks, Tag 01ZQ], `AlgebraicGeometry.exists_isSeparated_baseChange_of_isLimit`, applied
to the morphism from `Z` to the terminal object `Over.mk (𝟙 (D.obj i₀))`, whose left component is
the structure morphism of `Z`. -/
theorem exists_isSeparated_overPullback_of_isLimit
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c) (i₀ : I)
    (Z : Over (D.obj i₀))
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)]
    [CompactSpace Z.left] [QuasiSeparatedSpace Z.left]
    [IsSeparated ((Over.pullback (c.π.app i₀)).obj Z).hom] :
    ∃ (i : I) (g : i ⟶ i₀), IsSeparated ((Over.pullback (D.map g)).obj Z).hom := by
  let t : Z ⟶ Over.mk (𝟙 (D.obj i₀)) := Over.homMk Z.hom
  let _ : CompactSpace (Over.mk (𝟙 (D.obj i₀))).left :=
    inferInstanceAs (CompactSpace (D.obj i₀))
  let _ : QuasiSeparatedSpace (Over.mk (𝟙 (D.obj i₀))).left :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj i₀))
  let _ : IsSeparated ((Over.pullback (c.π.app i₀)).map t).left :=
    (overPullback_map_terminal_iff (@IsSeparated) _ Z).mpr ‹_›
  obtain ⟨i, g, hsep⟩ :=
    exists_isSeparated_baseChange_of_isLimit D c i₀ Z (Over.mk (𝟙 (D.obj i₀))) t hc
  exact ⟨i, g, (overPullback_map_terminal_iff (@IsSeparated) _ Z).mp hsep⟩

end AlgebraicGeometry

end
