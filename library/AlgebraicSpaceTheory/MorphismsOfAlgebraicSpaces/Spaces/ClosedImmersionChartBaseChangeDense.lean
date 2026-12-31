/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionChartBaseChangeDense.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartCoverDensity
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallEtalePushforwardFullyFaithful
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionChartLocalFullness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionStructureMap
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Base change of étale charts along a closed immersion

Let `f : X ⟶ Y` be a representable morphism of algebraic spaces. The base change of étale charts
along `f` is transitive. If `f` is a closed immersion, then the direct image of sheaves of sets on
the small étale sites is fully faithful.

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

/-- Let `V` be an étale chart of `Y` and `V' ⟶ V` a morphism of schemes. The fibre product `V' ×_V
(X ×_Y V)` is the base change of `X` along `V' ⟶ V ⟶ Y`. -/
theorem isPullback_yoneda_pullback_chart (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1)
    {V' : BigFppfOver B S hS} (v : V' ⟶ V.1.left) :
    IsPullback (yoneda.map (pullback.snd v (hf.snd V.1.hom)) ≫ hf.fst V.1.hom)
      (yoneda.map (pullback.fst v (hf.snd V.1.hom))) f.hom (yoneda.map v ≫ V.1.hom) :=
  ((IsPullback.of_hasPullback v (hf.snd V.1.hom)).flip.map yoneda).paste_horiz
    (hf.isPullback V.1.hom)

/-- The base change of `X` along `V' ⟶ V ⟶ Y` is the fibre product of `V'` with the base change of
`X` along the chart `V ⟶ Y`. -/
noncomputable def chartBaseChangeCompIso (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1)
    {V' : BigFppfOver B S hS} (v : V' ⟶ V.1.left) :
    pullback v (hf.snd V.1.hom) ≅ hf.pullback (yoneda.map v ≫ V.1.hom) :=
  yoneda.preimageIso ((isPullback_yoneda_pullback_chart B S hS f hf V v).isoIsPullback _ _
    (hf.isPullback (yoneda.map v ≫ V.1.hom)))

/-- The isomorphism `chartBaseChangeCompIso` is compatible with the projections to `V'`. -/
theorem chartBaseChangeCompIso_hom_snd (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1)
    {V' : BigFppfOver B S hS} (v : V' ⟶ V.1.left) :
    (chartBaseChangeCompIso B S hS f hf V v).hom ≫ hf.snd (yoneda.map v ≫ V.1.hom) =
      pullback.fst v (hf.snd V.1.hom) :=
  yoneda.map_injective (by
    rw [Functor.map_comp, chartBaseChangeCompIso, Functor.preimageIso_hom, Functor.map_preimage]
    exact (isPullback_yoneda_pullback_chart B S hS f hf V v).isoIsPullback_hom_snd _ _
      (hf.isPullback (yoneda.map v ≫ V.1.hom)))

/-! ### The direct image along a closed immersion -/

/-- The direct image of sheaves of sets on the small étale sites along a closed immersion of
algebraic spaces is fully faithful. -/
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
