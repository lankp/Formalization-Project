/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationGeneration/GeometryLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteLocallyFreeChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFinitenessEtaleChart
public import Preliminaries.ModulesOnSites.Stacks.ChartLocalRestrictionIdentification
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationSiteEquivalence

/-!
# Finite presentation on a slice under étale restriction

Let `f : Y ⟶ X` be an étale morphism of algebraic spaces and `V` an étale chart of `Y`. The slices
of the small étale sites at `V` and at its composite with `f` are equivalent (Stacks 04M0), and the
restrictions of a module on `X` to them correspond. Finite presentation is invariant under such an
equivalence (Stacks 03DM).

## Main results

* `AlgebraicGeometry.Space.isFinitePresentation_over_etaleModulePullback_iff`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- Let `f : Y ⟶ X` be étale, `G` a module on `X` and `V` an étale chart of `Y`. The restriction of
`G` to the slice at the composite chart is of finite presentation if and only if the restriction of
`f^*G` to the slice at `V` is. -/
theorem isFinitePresentation_over_etaleModulePullback_iff (f : Y ⟶ X)
    (hf : IsEtale B S hS f.hom) (G : Modules.{u, u} B S hS X.1 X.2)
    (V : (smallEtaleRingedSite B S hS Y.1 Y.2).C) :
    (G.over ((smallEtaleRingedSitePostcomp B S hS f hf).obj V)).IsFinitePresentation ↔
      (((etaleModulePullback B S hS f hf).obj G).over V).IsFinitePresentation := by
  let (U : Over ((smallEtaleRingedSitePostcomp B S hS f hf).obj V)) :
      HasSheafify (((smallEtaleRingedSite B S hS X.1 X.2).J.over
        ((smallEtaleRingedSitePostcomp B S hS f hf).obj V)).over U) AddCommGrpCat.{u} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let (U : Over V) :
      HasSheafify (((smallEtaleRingedSite B S hS Y.1 Y.2).J.over V).over U) AddCommGrpCat.{u} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have hF := smallEtaleRingedSite_isContinuous_postcompOverEquivalence_functor B S hS f hf V
  have hG := smallEtaleRingedSite_isContinuous_postcompOverEquivalence_inverse B S hS f hf V
  have := isDenseSubsite_inverse_of_isContinuous _ _
    (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V) hF hG
  have := isDenseSubsite_inverse_of_isContinuous _ _
    (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V).symm hG hF
  exact DCAG.SheafOfModules.isFinitePresentation_reindex_iff
    (J' := (smallEtaleRingedSite B S hS Y.1 Y.2).J.over V)
    (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V)
    (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).over
      ((smallEtaleRingedSitePostcomp B S hS f hf).obj V))
    (G.over ((smallEtaleRingedSitePostcomp B S hS f hf).obj V))

end AlgebraicGeometry.Space
