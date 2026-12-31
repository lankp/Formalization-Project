/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/RelativelyPerfectBaseChangeStableProof.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalPullback
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import SchemeTheory.GroupoidSchemes.IdealSheafComap

/-!
# Étale charts over a covering of the target

## Main results

* `generate_mem_topology_chartsOver_of_cover`: for a morphism of algebraic spaces, the étale charts
  of the source that map to a given covering of the target form a covering.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- Let `g : X' ⟶ X` be a morphism of algebraic spaces and `P` a property of the étale charts of `X`
that is inherited along morphisms and holds on a covering of each chart.  Each étale chart `U'` of
`X'` is covered by the charts that map over `g` to a chart of `X` with the property `P`. -/
theorem generate_mem_topology_chartsOver_of_cover {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {X' X : AlgebraicSpaces B S hS} (g : X' ⟶ X)
    (P : SmallEtale B S hS X.1 → Prop)
    (hP : ∀ U : SmallEtale B S hS X.1, ∃ R : Presieve U,
      Sieve.generate R ∈ SmallEtale.topology B S hS X.1 U ∧ ∀ ⦃V⦄ (k : V ⟶ U), R k → P V)
    (hmono : ∀ {W W' : SmallEtale B S hS X.1} (_ : W' ⟶ W), P W → P W')
    (U' : SmallEtale B S hS X'.1) :
    Sieve.generate (fun (V' : SmallEtale B S hS X'.1) (_ : V' ⟶ U') ↦
        ∃ (W : SmallEtale B S hS X.1) (q : V'.1.left ⟶ W.1.left),
          yoneda.map q ≫ W.1.hom = V'.1.hom ≫ g.hom ∧ P W) ∈
      SmallEtale.topology B S hS X'.1 U' := by
  rw [SmallEtale.mem_topology_iff_exists_mem_range]
  intro z
  obtain ⟨A, a, haS, haE⟩ := X.2.exists_atlas
  let W₀ : SmallEtale B S hS X.1 := ⟨CostructuredArrow.mk a, haE⟩
  obtain ⟨V₁, π₁, q₁, hq₁, z₁, hz₁⟩ := exists_chart_over B S hS g U' W₀ haS z
  obtain ⟨R, hR, hRP⟩ := hP W₀
  obtain ⟨W', _, ⟨W'', m', m'', hm'', rfl⟩, w, hw⟩ :=
    (SmallEtale.mem_topology_iff_exists_mem_range B S hS X.1 _).1 hR
      (((BigFppfOver.toScheme B S hS).map q₁) z₁)
  obtain ⟨T, π, p, hp, -, w', hw', -⟩ :=
    exists_chart_pullback B S hS g V₁ q₁ hq₁ (m' ≫ m'') z₁ w hw.symm
  refine ⟨T, π ≫ π₁, Sieve.le_generate _ _ _ ⟨W', p, hp, hmono m' (hRP m'' hm'')⟩, w', ?_⟩
  rw [Functor.map_comp, Functor.map_comp, Scheme.Hom.comp_apply, hw', hz₁]

end AlgebraicGeometry.Space
