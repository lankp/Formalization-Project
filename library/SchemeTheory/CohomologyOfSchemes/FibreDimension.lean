/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.Tags.Attribute
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionRelativeLeray.Basic
public import SchemeTheory.MoreOnMorphisms.Morphisms.FibreDimension.UpperSemicontinuity
public import SchemeTheory.Schemes.ModuleGlobalSections
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Lichtenbaum.ProperComponent
import Preliminaries.Categories.FiberedCategory.OfPresheaf
import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
import Preliminaries.ModulesOnSites.Sheaf.SliceScalarRestriction
import Preliminaries.ModulesOnSites.Sheaf.TensorFiniteness
import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.Cokernel
import SchemeTheory.ChowHomologyAndChernClasses.Modules.FiniteLocallyFree
import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.Coherent
import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
import SchemeTheory.Descent.FiniteLocallyFree.FpqcLocalAtTarget
import SchemeTheory.Divisors.InvertiblePullbackFlat.Stalks
import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
import SchemeTheory.MoreOnFlatness.EssentialFinitePresentation
import SchemeTheory.MoreOnFlatness.Etale.LiftAcrossClosedImmersion
import SchemeTheory.MoreOnMorphisms.Flatness.ThickeningBaseChange
import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Filtration
import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Stability
import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Affine.Basic
import SchemeTheory.MorphismsOfSchemes.Unramified.FiberCriterion
import SchemeTheory.PropertiesOfSchemes.NoetherianClosedPoints
import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.LocalSections
import SchemeTheory.Schemes.ResidueField
import SchemeTheory.Varieties.ClosurePointDimension

/-!
# The dimension of the fibres and the vanishing of higher direct images

Let $g \colon V \to S$ be a proper morphism to a locally Noetherian scheme.  If $R^ig_*$ vanishes on
coherent modules for $i > d$, then the fibres of $g$ have dimension at most $d$.

## Main results

* `AlgebraicGeometry.exists_isCoherent_not_isZero_rightDerived`: a nonempty proper scheme of
  dimension $e$ over a field carries a coherent module with nonzero $H^e$.
* `AlgebraicGeometry.fiberDimension_le_of_isZero_rightDerived_pushforward`: the bound on the fibres.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark A.8.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 02IL, 0D4I, 0G5F.

## Tags

fibre dimension, higher direct image, proper morphism
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A proper scheme $X$ of dimension $e$ over a field carries a coherent module $\mathcal{G}$ with
$H^e(X, \mathcal{G}) \neq 0$: an irreducible component of dimension $e$ is proper, so this is
AxiomMath's `DCAG.Duality.not_isProper_irreducibleComponent_of_forall_isZero_rightDerived`
(Stacks 0G5F). -/
theorem exists_isCoherent_not_isZero_rightDerived (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] {e : ℕ} (he : topologicalKrullDim X = e) :
    ∃ G : X.Modules, G.IsCoherent ∧ ¬ IsZero (((moduleGlobalSections X).rightDerived e).obj G) := by
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType p
  by_contra h
  push Not at h
  have : Nonempty X := by
    by_contra hX
    rw [(topologicalKrullDim_eq_bot_iff_isEmpty X).2 (not_nonempty_iff.1 hX)] at he
    exact WithBot.bot_ne_coe he
  obtain ⟨Z, hZ, hmax⟩ := Set.exists_max_image (irreducibleComponents X)
    (fun W : Set X ↦ topologicalKrullDim W) NoetherianSpace.finite_irreducibleComponents
    ⟨_, irreducibleComponent_mem_irreducibleComponents (Classical.arbitrary X)⟩
  have hZe : topologicalKrullDim Z = e := by
    rw [← he, topologicalKrullDim_eq_iSup_irreducibleComponents X]
    exact le_antisymm (le_iSup₂_of_le Z hZ le_rfl) (iSup₂_le hmax)
  refine DCAG.Duality.not_isProper_irreducibleComponent_of_forall_isZero_rightDerived k p e
    (fun G hG ↦ h G hG) ⟨Z, hZ⟩ ?_ inferInstance
  let I := Scheme.IdealSheafData.vanishingIdeal (X := X)
    ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩
  have hI : Set.range I.subschemeι = Z :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have hdim := I.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph
  rw [← hZe, hdim.topologicalKrullDim_eq, hI]

/-- Let $p \colon X \to \operatorname{Spec}(k)$ be proper over a field and
$j \colon \operatorname{Spec}(k) \to S$ a closed immersion.  If
$R^n(j \circ p)_*\mathcal{G} \cong j_*R^np_*\mathcal{G}$ vanishes, then so does
$H^n(X, \mathcal{G})$, its module of global sections. -/
theorem isZero_rightDerived_moduleGlobalSections_of_comp {k : CommRingCat.{u}} {X S : Scheme.{u}}
    (p : X ⟶ Spec k) [IsProper p] (j : Spec k ⟶ S) [IsClosedImmersion j] (G : X.Modules)
    [G.IsQuasicoherent] {n : ℕ}
    (h : IsZero (((Scheme.Modules.pushforward (p ≫ j)).rightDerived n).obj G)) :
    IsZero (((moduleGlobalSections X).rightDerived n).obj G) := by
  have h₁ : IsZero ((Scheme.Modules.pushforward j).obj
      (((Scheme.Modules.pushforward p).rightDerived n).obj G)) :=
    h.of_iso (((Scheme.Modules.pushforward p).rightDerivedCompIso
      (Scheme.Modules.pushforward j) n).symm.app G)
  have h₂ : IsZero ((DCAG.Cohomology.sectionsFunctor (Spec k) ⊤).obj
      (((Scheme.Modules.pushforward p).rightDerived n).obj G)) := by
    have := (DCAG.Cohomology.sectionsFunctor S ⊤).map_isZero h₁
    rw [ModuleCat.isZero_iff_subsingleton] at this ⊢
    exact this
  have h₃ := h₂.of_iso ((DCAG.Cohomology.AffineBase.sectionsRightDerivedPushforwardIso p n).app
    ⟨G, inferInstance⟩)
  rw [ModuleCat.isZero_iff_subsingleton] at h₃ ⊢
  exact h₃

/-- **Remark A.8** (`rem:cd2-shen-sun`), the converse for a proper morphism: let
$g \colon V \to S$ be a proper morphism to a locally Noetherian scheme and $d$ an integer such that
$R^ig_*\mathcal{G} = 0$ for every coherent module $\mathcal{G}$ on $V$ and every $i > d$.  Then the
fibres of $g$ have dimension at most $d$.

Source statement: "Conversely, let $g\colon V \to S$ be a proper morphism of Noetherian schemes such
that $\mathbf{R}^ig_\ast\mathcal{G} = 0$ for every coherent $\mathcal{O}_V$-module $\mathcal{G}$ and
every $i > 2$.  Then $\dim (V \times_S \operatorname{Spec}(\kappa(s))) \leq 2$ for every $s \in S$."

This is the case $d = 2$.  The empty fibre has dimension `⊥`. -/
@[paper Lan26m "rem:cd2-shen-sun" "(converse)"]
theorem fiberDimension_le_of_isZero_rightDerived_pushforward {V S : Scheme.{u}} (g : V ⟶ S)
    [IsProper g] [IsLocallyNoetherian S] {d : ℕ}
    (h : ∀ (G : V.Modules), G.IsCoherent → ∀ i : ℕ, d < i →
      IsZero (((Scheme.Modules.pushforward g).rightDerived i).obj G)) (s : S) :
    g.fiberDimension s ≤ d := by
  by_contra hs
  -- the points over which the fibre has dimension greater than `d` form a closed set
  have hc : IsClosed {t : S | ¬ g.fiberDimension t ≤ d} := by
    convert (upperSemicontinuous_fiberDimension g).isClosed_preimage (d + 1) using 1
    ext t
    simp [ENat.WithBot.add_one_le_iff]
  obtain ⟨t, ht, htc⟩ := nonempty_inter_closedPoints_of_isClosed S ⟨s, hs⟩ hc
  rw [mem_closedPoints_iff] at htc
  have := Scheme.isClosedImmersion_fromSpecResidueField htc
  let p : g.fiber t ⟶ Spec (.of (S.residueField t)) := g.fiberToSpecResidueField t
  have : IsProper p :=
    inferInstanceAs (IsProper (pullback.snd g (S.fromSpecResidueField t)))
  have hne : Nonempty (g.fiber t) := by
    by_contra hE
    exact ht (((g.fiberDimension_eq_bot_iff_isEmpty t).2 (not_nonempty_iff.1 hE)).trans_le bot_le)
  obtain ⟨e, he⟩ := exists_topologicalKrullDim_eq_natCast_of_isProper (S.residueField t) p hne
  have hde : d < e := by
    by_contra hed
    exact ht (he.trans_le (by exact_mod_cast not_lt.1 hed))
  obtain ⟨G, hG, hGe⟩ := exists_isCoherent_not_isZero_rightDerived (S.residueField t) p he
  have hι : IsClosedImmersion (g.fiberι t) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst g (S.fromSpecResidueField t)))
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsLocallyNoetherian (g.fiber t) := LocallyOfFiniteType.isLocallyNoetherian p
  have : G.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent G
  refine hGe (isZero_rightDerived_moduleGlobalSections_of_comp p (S.fromSpecResidueField t) G ?_)
  have hsq : g.fiberι t ≫ g = p ≫ S.fromSpecResidueField t := pullback.condition
  rw [← hsq,
    ← DCAG.AlgebraicGeometry.ClosedImmersionRelativeLeray.isZero_rightDerived_pushforward_iff]
  exact h _ (AlgebraicGeometry.isCoherent_pushforward_of_isClosedImmersion (g.fiberι t) G) e hde

end AlgebraicGeometry
