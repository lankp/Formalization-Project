/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallBaseChangeOverMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageChartProjectionRepresentable

/-!
# The base change of a morphism over an algebraic space to an étale chart

`AlgebraicGeometry.Space.smallBaseChange` is Stacks 03G2, part (4): base change of étale scheme
charts along a representable morphism of algebraic spaces.  It is a functor of the **chart** — for
a fixed morphism `Y ⟶ X` it sends a chart `V` of `X` to the chart `Y ×_X V` of `Y` — and it is
*not* a functor of the morphism, because `smallBaseChange` has a different target category for
each source space.  So for `Y`, `Z` two algebraic spaces over `X` with representable structure
morphisms and `f : Y ⟶ Z` a morphism over `X`, the base-changed morphism of schemes

`Y ×_X V ⟶ Z ×_X V`

is not the value of any functor already in this development, and had no name at all.  This file
names it.

It is needed to *state* the faithfulness clause of Stacks 081V in the chart presentation.  What
`AlgebraicGeometry.Space.pushforwardAlgebraSectionsIso` gives is that the sections of
`Y.hom_* 𝒪_Y` over `V` are the regular functions on `Y ×_X V`; the chart value of the
direct-image map `AlgebraicGeometry.Space.pushforwardRingMap f` is therefore a ring map
`Γ(Z ×_X V) ⟶ Γ(Y ×_X V)`, and the assertion that identifies it — the assertion whose injectivity
in `f` is faithfulness — is that it is pullback of regular functions **along the base-changed
morphism**.  Until that morphism has a name the assertion cannot be written down.

## Main definitions

* `AlgebraicGeometry.Space.smallBaseChangeOverMap` is the morphism itself, as a morphism of the
  big fppf site: for `f : Y ⟶ Z` over `X` and `V` an étale scheme chart of `X`, the morphism
  `Y ×_X V ⟶ Z ×_X V` over `V` which covers `f`.

## Main results

* `AlgebraicGeometry.Space.smallBaseChangeOverMap_snd` and
  `AlgebraicGeometry.Space.yoneda_map_smallBaseChangeOverMap_fst` are the two characterising
  identities: the base-changed morphism is a morphism over the chart `V`, and after `yoneda` it
  carries the cartesian projection to `Z` to the cartesian projection to `Y` followed by `f`.
* `AlgebraicGeometry.Space.eq_smallBaseChangeOverMap`: those two identities determine it.  This is
  what makes "the" base-changed morphism a definite description rather than a choice.
* `AlgebraicGeometry.Space.smallBaseChange_map_fst`: the companion of
  `AlgebraicGeometry.Space.smallBaseChange_map_snd` for the other cartesian projection, which is
  what supplies that universal property for the values of
  `AlgebraicGeometry.Space.smallBaseChange` on a morphism of charts.

## Implementation notes

**The shape.**  The morphism is defined in `AlgebraicGeometry.BigFppfOver`, not in `Scheme` and
not in a category of charts.  Three considerations fix that choice.

* It cannot be a morphism of étale charts: `Y ×_X V` is a chart of `Y` and `Z ×_X V` is a chart of
  `Z`, and those live in the *different* categories `SmallEtale … Y.left.1` and
  `SmallEtale … Z.left.1`.  There is no category of charts containing both.
* The universal property that pins it down —
  `CategoryTheory.Functor.relativelyRepresentable.lift`, through which it is defined — is a
  universal property in `AlgebraicGeometry.BigFppfOver`, since that is where the representing
  objects of `CategoryTheory.Functor.relativelyRepresentable.pullback` live.  Defining it in
  `Scheme` would mean its characterisation could only be stated after applying
  `AlgebraicGeometry.BigFppfOver.toScheme`, which is not full, so the uniqueness clause would be
  lost.
* The scheme-level reading, which is what the sections statements need, is
  `(AlgebraicGeometry.BigFppfOver.toScheme B S hS).map` of it; that is a functor application and
  needs no declaration of its own.

The source and target are written as `hY.pullback V.obj.hom` and `hZ.pullback V.obj.hom`, not as
`((smallBaseChange B S hS Y.hom hY).obj V).obj.left` and its counterpart.  The two are equal by
`rfl`, but only after unfolding `AlgebraicGeometry.Space.smallBaseChange`, which is semireducible;
a goal mentioning both spellings is therefore not type-correct at the transparency `rw` builds its
motive at, and the rewriting steps below fail on a visibly present pattern.  With the representing
objects named directly, the universal property and the morphism are in one spelling throughout.
The defeq is discharged exactly where the chart spelling is genuinely wanted: in the statements of
the last two results, which name `AlgebraicGeometry.Space.pushforwardAlgebraSectionsIso`, whose
target is stated at `AlgebraicGeometry.Space.chartScheme` of the base-changed chart — and those are
proved by terms, not by `rw`.

**What the two last results are, and where the identification itself is.**  The identification
`AlgebraicGeometry.Space.cartesianProjectionAppTop_comp_pushforwardRingMap_app_eq` is the
composite of the two candidate maps with pullback along the cartesian projection `Z ×_X V ⟶ V`,
not the two maps themselves, and that is weaker: it says the two agree on the regular functions
coming from the chart.  Where those are all of them the triangle does give the square, which is
`AlgebraicGeometry.Space.pushforwardRingMap_app_eq_of_surjective`.  The equality of the two maps
with no hypothesis on `Z` is `AlgebraicGeometry.Space.pushforwardRingMap_app_eq` of
`AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallBaseChangeOverMapPushforward`, which is
not proved
here because it needs the composition law of chart base change, read on sections by
`AlgebraicGeometry.Space.smallBaseChangeComp_smallEtaleRingedToposHom_compRingIso`, and the
factorisation of `AlgebraicGeometry.Space.smallBaseChangeOverMap` through the component of
`AlgebraicGeometry.Space.smallBaseChangeComp`, neither of which is available at this import.

**No `@[stacks]` attribute is placed.**  A base change of a morphism of schemes is not a statement
of the Stacks project, and the identification that Stacks 081V's faithfulness clause needs is not
proved here.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2), part (4), base change of
  étale scheme charts.
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8), the structure map and the
  sections of a direct image over a chart.
* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : AlgebraicSpaces B S hS}

/-! ### The cartesian projection to the source space -/

/-- Base change of a morphism of étale charts is compatible with the projections to the
base-changed charts.  This is the companion of
`AlgebraicGeometry.Space.smallBaseChange_map_snd` for the other projection. -/
theorem smallBaseChange_map_fst {Xx Yy : AlgebraicSpaces B S hS} (f : Xx ⟶ Yy)
    (hf : yoneda.relativelyRepresentable f.hom) {V W : SmallEtale B S hS Yy.1} (k : V ⟶ W) :
    yoneda.map ((smallBaseChange B S hS f hf).map k).hom.left ≫ hf.fst W.obj.hom =
      hf.fst V.obj.hom :=
  hf.lift_fst _ _ _

/-! ### The base-changed morphism -/

variable {Y Z : Over X}

/-- The compatibility that defines `AlgebraicGeometry.Space.smallBaseChangeOverMap`: the cartesian
projection `Y ×_X V ⟶ Y` followed by `f` and the structure morphism of `Z` is the cartesian
projection `Y ×_X V ⟶ V` followed by the chart. -/
theorem smallBaseChangeOverMap_cond (f : Y ⟶ Z)
    (hY : yoneda.relativelyRepresentable Y.hom.hom) (V : SmallEtale B S hS X.1) :
    (hY.fst V.obj.hom ≫ f.left.hom) ≫ Z.hom.hom =
      yoneda.map (hY.snd V.obj.hom) ≫ V.obj.hom := by
  have hw : f.left.hom ≫ Z.hom.hom = Y.hom.hom :=
    congrArg (fun k : Y.left ⟶ X => k.hom) (Over.w f)
  rw [Category.assoc, hw]
  exact hY.w V.obj.hom

/-- **The base change of a morphism over `X` to an étale chart of `X`.**  For `f : Y ⟶ Z` a
morphism of algebraic spaces over `X` whose two structure morphisms are representable and `V` an
étale scheme chart of `X`, this is the morphism

`Y ×_X V ⟶ Z ×_X V`

over `V` whose composite with the cartesian projection to `Z` is the cartesian projection to `Y`
followed by `f`.  It exists because `Z ×_X V` is a fibre product: it is
`CategoryTheory.Functor.relativelyRepresentable.lift` of that pair of morphisms, and
`AlgebraicGeometry.Space.eq_smallBaseChangeOverMap` says the pair determines it.

This is the morphism of which the chart value of
`AlgebraicGeometry.Space.pushforwardRingMap f` is the pullback of regular functions, by
`AlgebraicGeometry.Space.pushforwardRingMap_app_eq` of
`AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallBaseChangeOverMapPushforward`. -/
def smallBaseChangeOverMap (f : Y ⟶ Z)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.hom.hom) (V : SmallEtale B S hS X.1) :
    hY.pullback V.obj.hom ⟶ hZ.pullback V.obj.hom :=
  hZ.lift (hY.fst V.obj.hom ≫ f.left.hom) (hY.snd V.obj.hom)
    (smallBaseChangeOverMap_cond B S hS f hY V)

/-- **The base-changed morphism is a morphism over the chart.** -/
@[simp]
theorem smallBaseChangeOverMap_snd (f : Y ⟶ Z)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.hom.hom) (V : SmallEtale B S hS X.1) :
    smallBaseChangeOverMap B S hS f hY hZ V ≫ hZ.snd V.obj.hom = hY.snd V.obj.hom :=
  hZ.lift_snd _ _ _

/-- **The base-changed morphism covers `f`.** -/
@[simp]
theorem yoneda_map_smallBaseChangeOverMap_fst (f : Y ⟶ Z)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.hom.hom) (V : SmallEtale B S hS X.1) :
    yoneda.map (smallBaseChangeOverMap B S hS f hY hZ V) ≫ hZ.fst V.obj.hom =
      hY.fst V.obj.hom ≫ f.left.hom :=
  hZ.lift_fst _ _ _

/-- **The two identities determine the base-changed morphism.**  Being over the chart and
covering `f` is a definite description: `Z ×_X V` is a fibre product, so a morphism into it is
determined by its two projections. -/
theorem eq_smallBaseChangeOverMap (f : Y ⟶ Z)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.hom.hom) (V : SmallEtale B S hS X.1)
    (g : hY.pullback V.obj.hom ⟶ hZ.pullback V.obj.hom)
    (hfst : yoneda.map g ≫ hZ.fst V.obj.hom = hY.fst V.obj.hom ≫ f.left.hom)
    (hsnd : g ≫ hZ.snd V.obj.hom = hY.snd V.obj.hom) :
    g = smallBaseChangeOverMap B S hS f hY hZ V :=
  hZ.hom_ext (hfst.trans (yoneda_map_smallBaseChangeOverMap_fst B S hS f hY hZ V).symm)
    (hsnd.trans (smallBaseChangeOverMap_snd B S hS f hY hZ V).symm)

end AlgebraicGeometry.Space

end
