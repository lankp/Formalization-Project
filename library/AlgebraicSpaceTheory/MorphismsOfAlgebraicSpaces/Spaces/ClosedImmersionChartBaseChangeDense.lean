/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionChartBaseChangeDense.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.Syntomic.Morphisms
public import Preliminaries.CommutativeAlgebra.Etale.Lifting
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Extension.Presentation.Core
public import Preliminaries.CommutativeAlgebra.Syntomic.RelativeGlobalCompleteIntersection
public import Preliminaries.SetTheory.Cutoff
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionStructureMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartCoverDensity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionChartLocalFullness
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallEtalePushforwardFullyFaithful
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Base change of small étale charts along a closed immersion of algebraic spaces

Let `f : X ⟶ Y` be a representable morphism of algebraic spaces over a scheme `S`. Base change
of étale scheme charts along `f` is the functor `AlgebraicGeometry.Space.smallBaseChange` of
Stacks 03G2, part (4). This file proves Stacks 04E3 with lifts of bounded size, the transitivity
of chart base change, and that the graph of a morphism of base-changed charts is an étale
section, and deduces the full-faithfulness assertions of Stacks 04E5 for a closed immersion `f`.

## Main definitions

* `AlgebraicGeometry.Space.chartBaseChangeCompIso` is the transitivity isomorphism of chart base
  change.

## Main results

* `AlgebraicGeometry.Space.isPullback_yoneda_pullback_chart`: the fibre product presenting the
  transitivity isomorphism is a base change of `f`.
* `AlgebraicGeometry.Space.chartBaseChangeCompIso_hom_snd` and
  `AlgebraicGeometry.Space.yoneda_chartBaseChangeCompIso_hom_fst`: the transitivity isomorphism
  is compatible with the projection to the factoring chart and with the structure morphism to
  `X`.
* `AlgebraicGeometry.Space.fullyFaithfulSmallEtalePushforwardOfIsClosedImmersion` and
  `AlgebraicGeometry.Space.smallEtalePullbackPushforwardCounitIso` are **Stacks 04E5, part (1)**:
  the direct image of sheaves of sets along a closed immersion is fully faithful, with the
  inverse image a left inverse of it.

## References

* [Stacks Project, Tag 04E3](https://stacks.math.columbia.edu/tag/04E3)
* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits

universe w u

namespace AlgebraicGeometry

/-! ### Transitivity of chart base change -/

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- For a representable morphism `f : X ⟶ Y` of algebraic spaces, an étale scheme chart `V` of
`Y` and a morphism `v : V' ⟶ V` of the big fppf site of `S`, the fibre product of `v` with the
cartesian projection `X ×_Y V ⟶ V` of Stacks 03G2, part (4) is a base change of `f` along the
chart `V' ⟶ V ⟶ Y`. -/
theorem isPullback_yoneda_pullback_chart (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1)
    {V' : BigFppfOver B S hS} (v : V' ⟶ V.1.left) :
    IsPullback (yoneda.map (pullback.snd v (hf.snd V.1.hom)) ≫ hf.fst V.1.hom)
      (yoneda.map (pullback.fst v (hf.snd V.1.hom))) f.hom (yoneda.map v ≫ V.1.hom) :=
  ((IsPullback.of_hasPullback v (hf.snd V.1.hom)).flip.map yoneda).paste_horiz
    (hf.isPullback V.1.hom)

/-- **Transitivity of chart base change.** For a representable morphism `f : X ⟶ Y` of algebraic
spaces, an étale scheme chart `V` of `Y` and a morphism `v : V' ⟶ V` of the big fppf site of `S`,
the base change along `f` of the chart `V' ⟶ V ⟶ Y` is the fibre product of `v` with the
cartesian projection `X ×_Y V ⟶ V`. -/
noncomputable def chartBaseChangeCompIso (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1)
    {V' : BigFppfOver B S hS} (v : V' ⟶ V.1.left) :
    pullback v (hf.snd V.1.hom) ≅ hf.pullback (yoneda.map v ≫ V.1.hom) :=
  yoneda.preimageIso ((isPullback_yoneda_pullback_chart B S hS f hf V v).isoIsPullback _ _
    (hf.isPullback (yoneda.map v ≫ V.1.hom)))

/-- `AlgebraicGeometry.Space.chartBaseChangeCompIso` is compatible with the projections to the
factoring object `V'`. -/
theorem chartBaseChangeCompIso_hom_snd (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1)
    {V' : BigFppfOver B S hS} (v : V' ⟶ V.1.left) :
    (chartBaseChangeCompIso B S hS f hf V v).hom ≫ hf.snd (yoneda.map v ≫ V.1.hom) =
      pullback.fst v (hf.snd V.1.hom) :=
  yoneda.map_injective (by
    rw [Functor.map_comp, chartBaseChangeCompIso, Functor.preimageIso_hom, Functor.map_preimage]
    exact (isPullback_yoneda_pullback_chart B S hS f hf V v).isoIsPullback_hom_snd _ _
      (hf.isPullback (yoneda.map v ≫ V.1.hom)))

/-! ### The full-faithfulness assertions of Stacks 04E5 -/

/-- **Stacks 04E5, part (1).** For a closed immersion `f : X ⟶ Y` of algebraic spaces over `S`,
the direct image of sheaves of sets along the morphism of small étale topoi of Stacks 03G2,
part (3) is fully faithful. -/
@[stacks 04E5 "part (1): full faithfulness on sheaves of sets", sga "4 VIII 6.3" "fully faithful"]
noncomputable def fullyFaithfulSmallEtalePushforwardOfIsClosedImmersion (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) :
    (smallToposMorphismTypeU B S hS f).pushforward.FullyFaithful :=
  fullyFaithfulSmallEtalePushforward B S hS f hf.rep
    (smallBaseChange_isCoverDense_of_isClosedImmersion B S hS f hf)
    (smallBaseChange_isLocallyFull_of_isClosedImmersion B S hS f hf)

end Space

end AlgebraicGeometry

end
