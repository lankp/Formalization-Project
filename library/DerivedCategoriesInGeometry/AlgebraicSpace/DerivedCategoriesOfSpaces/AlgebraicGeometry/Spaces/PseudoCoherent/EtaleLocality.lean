/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PseudoCoherent/EtaleLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSectionsComparison
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteLocallyFreeChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAffineComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalenceClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSharpBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Tor.IndependenceFlatModule
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherenceAlongAnExactFunctor
public import Preliminaries.CohomologyOnSites.PseudoCoherent.SiteEquivalence
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.Topology.Bases.QuasiCompactOpens
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange

/-!
# Pseudo-coherence on an algebraic space is étale local

For an étale morphism `f : Y ⟶ X` and an étale chart `W` of `Y`, the slices of the small étale sites
of `Y` and `X` at `W` are equivalent. So strictly perfect approximations over `W` of a complex on
`X` and of its restriction to `Y` correspond.

## Main results

* `AlgebraicGeometry.Space.isPseudoCoherentComplexFrom_etaleModulePullback`: the restriction along
  an étale morphism preserves `m`-pseudo-coherent complexes.
* `AlgebraicGeometry.Space.isPseudoCoherentComplexFrom_of_charts`: a complex is `m`-pseudo-coherent
  if its restrictions to the charts of coverings are.

## References

* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

open DCAG.SheafOfModules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] etaleModulePullback_additive

/-! ### Étale restriction -/

/-- The restriction `f^* K` has a strictly perfect approximation over an étale chart `W` of `Y` if
and only if `K` has one over the chart `W ⟶ Y ⟶ X`. -/
private theorem hasStrictlyPerfectApproximation_pullback_iff {X Y : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) (m : ℤ)
    (W : (smallEtaleRingedSite B S hS Y.1 Y.2).C) :
    (smallEtaleRingedSite B S hS Y.1 Y.2).HasStrictlyPerfectApproximation
        (((etaleModulePullback B S hS f hf).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) m
        W ↔
      (smallEtaleRingedSite B S hS X.1 X.2).HasStrictlyPerfectApproximation K m
        ((smallEtaleRingedSitePostcomp B S hS f hf).obj W) :=
  _root_.SheafOfModules.hasStrictlyPerfectApproximation_reindex_iff
    (J' := (smallEtaleRingedSite B S hS Y.1 Y.2).J.over W)
    (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf W)
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over
      ((smallEtaleRingedSitePostcomp B S hS f hf).obj W))
    ((smallEtaleRingedSite B S hS X.1 X.2).restrictComplex K
      ((smallEtaleRingedSitePostcomp B S hS f hf).obj W)) m

section Etale

variable {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)

/-- Let `K` be an `m`-pseudo-coherent complex of modules on `X` and `f : Y ⟶ X` étale. Then `f^* K`
is `m`-pseudo-coherent. -/
theorem isPseudoCoherentComplexFrom_etaleModulePullback
    (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) (m : ℤ)
    (hK : RingedSite.IsPseudoCoherentComplexFrom.{u + 1, u, u, u}
      (smallEtaleRingedSite B S hS X.1 X.2) K m) :
    RingedSite.IsPseudoCoherentComplexFrom.{u + 1, u, u, u}
      (smallEtaleRingedSite B S hS Y.1 Y.2)
      (((etaleModulePullback B S hS f hf).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) m := by
  let ψ := smallEtaleRingedSitePostcomp B S hS f hf
  refine (RingedSite.isPseudoCoherentComplexFrom_iff _ _ m).2
    fun U => ?_
  obtain ⟨T, hT, hdata⟩ :=
    (RingedSite.isPseudoCoherentComplexFrom_iff _ K m).1 hK
      (ψ.obj U)
  refine ⟨((Sieve.generate T).functorPullback ψ).arrows, ?_, ?_⟩
  · rw [Sieve.generate_sieve]
    exact SmallEtale.smallEtalePostcomp_cover_lift B S hS f hf U _ hT
  · rintro W g ⟨W₀, a, g₀, hg₀, -⟩
    exact (hasStrictlyPerfectApproximation_pullback_iff B S hS f hf K m W).2
      (RingedSite.HasStrictlyPerfectApproximation.of_hom _ (hdata g₀ hg₀) a)

end Etale

/-! ### Checking pseudo-coherence on charts -/

section Charts

variable {X : AlgebraicSpaces B S hS}

/-- The identity chart of the algebraic space of a chart `V` of `X`, composed with `V ⟶ X`, is `V`.
-/
def postcompIdEtaleChartIso (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    (smallEtaleRingedSitePostcomp B S hS (chartToSpace B S hS X V)
        (isEtale_chartToSpace B S hS X V)).obj
        (idEtaleChart B S hS ((SmallEtale.toOver B S hS X.1).obj V)) ≅ V :=
  ObjectProperty.isoMk _ (CostructuredArrow.isoMk (Iso.refl _) (by
    simp only [Iso.refl_hom]
    exact (Category.id_comp _).symm))

/-- The sieve on `U` of the morphisms from objects over which `K` has a strictly perfect
approximation in degrees `≥ m`. -/
def approximationSieve (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) (m : ℤ)
    (U : (smallEtaleRingedSite B S hS X.1 X.2).C) : Sieve U where
  arrows Z _ := (smallEtaleRingedSite B S hS X.1 X.2).HasStrictlyPerfectApproximation K m Z
  downward_closed hZ g := RingedSite.HasStrictlyPerfectApproximation.of_hom _ hZ g

/-- The pullback of `approximationSieve K m U` along `V ⟶ U` is `approximationSieve K m V`. -/
theorem approximationSieve_pullback (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (m : ℤ) {U V : (smallEtaleRingedSite B S hS X.1 X.2).C} (f : V ⟶ U) :
    (approximationSieve B S hS K m U).pullback f = approximationSieve B S hS K m V :=
  rfl

/-- If the restriction of `K` to a chart `V` is `m`-pseudo-coherent, then the objects over which `K`
has a strictly perfect approximation cover `V`. -/
theorem approximationSieve_mem_of_chart (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (m : ℤ) (V : (smallEtaleRingedSite B S hS X.1 X.2).C)
    (hV : RingedSite.IsPseudoCoherentComplexFrom.{u + 1, u, u, u}
      (smallEtaleRingedSite B S hS (chartSpace B S hS X V).1 (chartSpace B S hS X V).2)
      (((etaleModulePullback B S hS (chartToSpace B S hS X V)
        (isEtale_chartToSpace B S hS X V)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) m) :
    approximationSieve B S hS K m V ∈ (smallEtaleRingedSite B S hS X.1 X.2).J V := by
  let φ := chartToSpace B S hS X V
  let hφ := isEtale_chartToSpace B S hS X V
  let ψ := smallEtaleRingedSitePostcomp B S hS φ hφ
  obtain ⟨T, hT, hdata⟩ :=
    (RingedSite.isPseudoCoherentComplexFrom_iff _ _ m).1 hV
      (idEtaleChart B S hS ((SmallEtale.toOver B S hS X.1).obj V))
  have hcov : ((Sieve.generate T).functorPushforward ψ).pullback
      (postcompIdEtaleChartIso B S hS V).inv ∈ (smallEtaleRingedSite B S hS X.1 X.2).J V :=
    (smallEtaleRingedSite B S hS X.1 X.2).J.pullback_stable _
      ((SmallEtale.coverPreserving_smallEtalePostcomp B S hS φ hφ).cover_preserve hT)
  refine (smallEtaleRingedSite B S hS X.1 X.2).J.superset_covering ?_ hcov
  rintro Z k ⟨W, g, h, ⟨W₀, c, g₀, hg₀, rfl⟩, -⟩
  have h₀ := (hasStrictlyPerfectApproximation_pullback_iff B S hS φ hφ K m W₀).1
    (hdata g₀ hg₀)
  exact RingedSite.HasStrictlyPerfectApproximation.of_hom _ h₀ (h ≫ ψ.map c)

/-- Let every chart `U` of `X` have a covering by charts `V` such that the restriction of `K` to `V`
is `m`-pseudo-coherent. Then `K` is `m`-pseudo-coherent. -/
theorem isPseudoCoherentComplexFrom_of_charts
    (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) (m : ℤ)
    (h : ∀ U : (smallEtaleRingedSite B S hS X.1 X.2).C, ∃ T : Presieve U,
      Sieve.generate T ∈ (smallEtaleRingedSite B S hS X.1 X.2).J U ∧
        ∀ ⦃V : (smallEtaleRingedSite B S hS X.1 X.2).C⦄ (f : V ⟶ U), T f →
          RingedSite.IsPseudoCoherentComplexFrom.{u + 1, u, u, u}
            (smallEtaleRingedSite B S hS (chartSpace B S hS X V).1 (chartSpace B S hS X V).2)
            (((etaleModulePullback B S hS (chartToSpace B S hS X V)
              (isEtale_chartToSpace B S hS X V)).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj K) m) :
    RingedSite.IsPseudoCoherentComplexFrom.{u + 1, u, u, u}
      (smallEtaleRingedSite B S hS X.1 X.2) K m := by
  refine (RingedSite.isPseudoCoherentComplexFrom_iff _ _ m).2
    fun U => ?_
  obtain ⟨T, hT, hdata⟩ := h U
  refine ⟨(approximationSieve B S hS K m U).arrows, ?_, fun _ _ hZ => hZ⟩
  rw [Sieve.generate_sieve]
  refine (smallEtaleRingedSite B S hS X.1 X.2).J.transitive hT _ ?_
  rintro V f ⟨V₀, b, f₀, hf₀, rfl⟩
  rw [approximationSieve_pullback, ← approximationSieve_pullback B S hS K m b]
  exact (smallEtaleRingedSite B S hS X.1 X.2).J.pullback_stable b
    (approximationSieve_mem_of_chart B S hS K m V₀ (hdata f₀ hf₀))

end Charts

end AlgebraicGeometry.Space
