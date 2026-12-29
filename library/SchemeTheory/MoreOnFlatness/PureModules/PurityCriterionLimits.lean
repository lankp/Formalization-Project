/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/PureModules/PurityCriterionLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.RelativeAssassinTwo.BaseChange
public import SchemeTheory.EtaleMorphismsOfSchemes.ElementaryNeighborhood.ProjectiveSectionsAlongFibre
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.LocallyProjectivePurity
public import SchemeTheory.MoreOnFlatness.PureModules.PurityCriterion
public import SchemeTheory.MoreOnFlatness.RelativelyPure.ProperSupport
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.ContainmentConstructible
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import Mathlib.AlgebraicGeometry.Pullbacks
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Constructible
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.LocallyProjectiveCover

/-!
# Openness of the purity locus

Let `f : X ⟶ S` be a morphism of finite presentation and let `ℱ` be a quasi-coherent
`𝒪_X`-module of finite presentation which is flat over `S`. The set of points `s ∈ S` at which
`ℱ` is pure along the fibre `X_s` is open.

## Implementation notes

The local constructibility of the fibrewise containment locus, Tag 05KR, is supplied by
`DCAG.RelativeAssassin.isLocallyConstructible_fibrewiseContainment`, which this library proves
outright; it is instantiated at the base change of `f` along the elementary étale
neighbourhood, at the pullback of `ℱ`, and at the quasi-compact open subscheme that is the image
of the pointed projective cover.

The argument of the source applies the purity criterion of Tag 05L4 twice: once over `S` at the
given point, through the elementary étale neighbourhood of Tag 05KW, and once over the
neighbourhood `S'` at each nearby point of `S'`. The second application uses the trivial
elementary étale neighbourhood of `(S', t)`, whose base change is compared with `X ×_S S'`
through the isomorphism `X ×_S S' ×_{S'} S' ≅ X ×_S S'`; purity is then carried back from `S'`
to `S` by the flat descent of Tag 05J9, and the image in `S` of an open subset of `S'` is open
because `S' ⟶ S` is étale.

## References

* [Stacks Project, Tag 05MC](https://stacks.math.columbia.edu/tag/05MC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The morphism to `X ×_S B` induced by a commutative square whose horizontal arrows `X' ⟶ X`
and `B ⟶ S` are étale is itself étale. -/
public theorem etale_pullback_lift_of_etale {X S X' B : Scheme.{u}} (f : X ⟶ S) (pi : B ⟶ S)
    [Etale pi] (g : X' ⟶ X) [Etale g] (p : X' ⟶ B) (hsq : g ≫ f = p ≫ pi) :
    Etale (pullback.lift g p hsq) := by
  have hc2 : 𝟙 X' ≫ g = pullback.lift g p hsq ≫ pullback.fst f pi := by
    rw [Category.id_comp, pullback.lift_fst]
  have hfst : pullback.lift (𝟙 X') (pullback.lift g p hsq) hc2 ≫
      pullback.fst g (pullback.fst f pi) = 𝟙 X' := pullback.lift_fst _ _ _
  have hsnd : pullback.lift (𝟙 X') (pullback.lift g p hsq) hc2 ≫
      pullback.snd g (pullback.fst f pi) = pullback.lift g p hsq := pullback.lift_snd _ _ _
  have hoi : IsOpenImmersion (pullback.lift (𝟙 X') (pullback.lift g p hsq) hc2) := by
    have he : Etale (pullback.lift (𝟙 X') (pullback.lift g p hsq) hc2 ≫
        pullback.fst g (pullback.fst f pi)) := by
      rw [hfst]
      infer_instance
    have : Etale (pullback.lift (𝟙 X') (pullback.lift g p hsq) hc2) :=
      Etale.of_comp _ (pullback.fst g (pullback.fst f pi))
    have : Mono (pullback.lift (𝟙 X') (pullback.lift g p hsq) hc2) := mono_of_mono_fac hfst
    exact IsOpenImmersion.of_flat_of_mono _
  rw [← hsnd]
  infer_instance

end AlgebraicGeometry

end
