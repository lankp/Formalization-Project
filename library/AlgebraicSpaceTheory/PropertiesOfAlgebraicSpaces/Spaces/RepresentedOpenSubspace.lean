/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedOpenSubspaceAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceOfRepresentable
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# Open subspaces of a representable algebraic space

## Main results

* `AlgebraicGeometry.Space.coe_opensOfOpenSubspace`: the points of the open of a scheme $U$ defined
  by an open subspace of $h_U$.
* `AlgebraicGeometry.Space.isCompact_opensOfOpenSubspace`: it is quasi-compact if the inclusion of
  the subspace is.
* `AlgebraicGeometry.Space.isClosed_image_and_isRetrocompact_compl`: the case of a complement on an
  affine scheme.

## References

* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The open of $U$ defined by an open subspace $G$ of $h_U$ has the points of $G$, under $|h_U|
\cong U$. -/
theorem coe_opensOfOpenSubspace (U : BigFppfOver B S hS) (G : Subfunctor (yoneda.obj U))
    (hG : IsOpenSubspace B S hS G) :
    (opensOfOpenSubspace B S hS U G hG : Set ((BigFppfOver.toScheme B S hS).obj U)) =
      schemePointsHomeomorph B S hS U '' Set.range (pointsMap B S hS G.toFunctor G.ι) :=
  rfl

/-- Let $U$ be quasi-compact and $G$ an open subspace of $h_U$ with quasi-compact inclusion. The
open of $U$ defined by $G$ is quasi-compact. -/
theorem isCompact_opensOfOpenSubspace (U : BigFppfOver B S hS)
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj U)]
    (G : Subfunctor (yoneda.obj U)) (hG : IsOpenSubspace B S hS G)
    (hqc : IsQuasiCompact B S hS G.ι) :
    IsCompact (opensOfOpenSubspace B S hS U G hG : Set ((BigFppfOver.toScheme B S hS).obj U)) := by
  have hGqc : IsQuasiCompactSpace B S hS G.toFunctor :=
    (hqc _ (isAlgebraicSpace_yoneda B S hS U)
      (isQuasiCompact_yoneda_of_compact B S hS U inferInstance) (𝟙 _)).of_iso B S hS
      (asIso (pullback.snd (𝟙 _) G.ι))
  have := compactSpace_points_of_isQuasiCompactSpace B S hS hG.1 hGqc
  exact (isCompact_range (continuous_pointsMap B S hS G.ι)).image
    (schemePointsHomeomorph B S hS U).continuous

/-- Let $U$ be affine and $Z \subseteq |h_U|$ closed such that the inclusion of the complementary
open subspace is quasi-compact. The image of $Z$ in $U$ is closed, with retrocompact complement. -/
theorem isClosed_image_and_isRetrocompact_compl (U : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (hF : IsAlgebraicSpace B S hS (yoneda.obj U))
    (Z : Set (points B S hS (yoneda.obj U))) (hZ : IsClosed Z)
    (hqc : IsQuasiCompact B S hS
      ((openSubspacesOrderIso B S hS (yoneda.obj U) hF).symm ⟨Zᶜ, hZ.isOpen_compl⟩).1.ι) :
    IsClosed (schemePointsHomeomorph B S hS U '' Z) ∧
      IsRetrocompact (schemePointsHomeomorph B S hS U '' Z)ᶜ := by
  set G := (openSubspacesOrderIso B S hS (yoneda.obj U) hF).symm ⟨Zᶜ, hZ.isOpen_compl⟩ with hGdef
  have hrange : Set.range (pointsMap B S hS G.1.toFunctor G.1.ι) = Zᶜ := by
    rw [← openSubspacesOrderIso_apply B S hS _ hF, hGdef, OrderIso.apply_symm_apply]
  have hcompl : (schemePointsHomeomorph B S hS U '' Z)ᶜ =
      (opensOfOpenSubspace B S hS U G.1 G.2 : Set ((BigFppfOver.toScheme B S hS).obj U)) := by
    rw [coe_opensOfOpenSubspace, hrange,
      Set.image_compl_eq (schemePointsHomeomorph B S hS U).bijective]
  exact ⟨(schemePointsHomeomorph B S hS U).isClosed_image.2 hZ,
    hcompl ▸ (isCompact_opensOfOpenSubspace B S hS U G.1 G.2 hqc).isRetrocompact
      (opensOfOpenSubspace B S hS U G.1 G.2).isOpen⟩

end AlgebraicGeometry.Space
