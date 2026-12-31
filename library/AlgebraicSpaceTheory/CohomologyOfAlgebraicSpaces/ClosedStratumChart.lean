/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/ClosedStratumChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.MinimalDegreeFibreBound
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BoundedChartTopStratum
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.Schemes.IdealSheafAffine

/-!
# The chart of a closed subspace and the degrees of its fibres

## Main results

* `AlgebraicGeometry.Space.exists_chart_of_isClosedSubspace`: an affine étale atlas of `X` restricts
  to one of a closed subspace.
* `AlgebraicGeometry.Space.exists_lt_of_chart_of_isClosedSubspace`: over a closed subspace off the
  locus of largest degree, the fibres have smaller degree.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Morphisms

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A finite locally free morphism of rank `r` between schemes of the site is one relatively, as a
morphism of presheaves. -/
theorem presheaf_isFiniteLocallyFreeOfRank_yoneda_map {A T : BigFppfOver B S hS} (q : A ⟶ T)
    {r : ℕ} (hq : IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map q) r) :
    (MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map q) :=
  have _ := inverseImage_isStableUnderBaseChange B S hS
    (inferInstance : (IsFiniteLocallyFreeOfRank.property.{u} r).IsStableUnderBaseChange)
  MorphismProperty.relative_map hq

/-! ### The chart of a closed subspace -/

/-- Let `c : W ⟶ X` be a surjective étale chart by an affine scheme and `G` a closed subspace of
`X`. The base change of `c` to `G` is a surjective étale chart by an affine scheme. -/
theorem exists_chart_of_isClosedSubspace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (G : Subfunctor X) (hGι : IsClosedImmersion B S hS G.ι)
    (Wch : BigFppfOver B S hS) (c : yoneda.obj Wch ⟶ X) (hc : IsEtale B S hS c)
    (hcs : IsSurjective B S hS c)
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj Wch)) :
    ∃ (WT : BigFppfOver B S hS) (cT : yoneda.obj WT ⟶ G.toFunctor) (pW : WT ⟶ Wch),
      IsAffine ((BigFppfOver.toScheme B S hS).obj WT) ∧ IsEtale B S hS cT ∧
        IsSurjective B S hS cT ∧ IsPullback cT (yoneda.map pW) G.ι c := by
  have hsq : IsPullback (hGι.rep.fst c) (yoneda.map (hGι.rep.snd c)) G.ι c :=
    hGι.rep.isPullback c
  refine ⟨hGι.rep.pullback c, hGι.rep.fst c, hGι.rep.snd c, ?_, ?_, ?_, hsq⟩
  · have hci : _root_.AlgebraicGeometry.IsClosedImmersion
        ((BigFppfOver.toScheme B S hS).map (hGι.rep.snd c)) :=
      hGι.property c (hGι.rep.fst c) (hGι.rep.snd c) hsq
    exact isAffine_of_isAffineHom ((BigFppfOver.toScheme B S hS).map (hGι.rep.snd c))
  · have _ := MorphismProperty.relative_isStableUnderBaseChange
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)) (F := yoneda)
    exact (isEtale_iff_presheaf_of_yoneda B S hS (hGι.rep.fst c)).2
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip
        ((isEtale_iff_presheaf_of_yoneda B S hS c).1 hc))
  · have _ := MorphismProperty.relative_isStableUnderBaseChange
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)) (F := yoneda)
    exact isSurjective_of_presheafSurjective B S hS (hGι.rep.fst c)
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip
        ((presheafSurjective_iff_isSurjective_yoneda B S hS X hX Wch c).2 hcs))

/-! ### The degrees of its fibres -/

/-- Let the fibres of the chart `c` of `X` have degree at most `d`, and less than `d` outside `U`.
If the points of the closed subspace `G` lie outside `U`, then the fibres of the chart of `G` over
field-valued points have degree less than `d`. -/
theorem exists_lt_of_chart_of_isClosedSubspace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (G : Subfunctor X)
    (Wch : BigFppfOver B S hS) (c : yoneda.obj Wch ⟶ X)
    (WT : BigFppfOver B S hS) (cT : yoneda.obj WT ⟶ G.toFunctor) (pW : WT ⟶ Wch)
    (hsq : IsPullback cT (yoneda.map pW) G.ι c)
    (U : Set (points B S hS X)) (d : ℕ)
    (hU2 : ∀ (T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hm : T ⟶ X)
      (Pp : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (pr₁ : Pp ⟶ yoneda.obj Wch) (pr₂ : Pp ⟶ T),
        IsPullback pr₁ pr₂ c hm → points B S hS T →
          Set.range (pointsMap B S hS T hm) ⊆ Uᶜ →
            ∀ r : ℕ,
              (MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
                (BigFppfOver.toScheme B S hS)).presheaf pr₂ → r < d)
    (hU3 : ∀ (K : Type u) (_ : Field K) (T : BigFppfOver B S hS)
      (_ : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (CommRingCat.of K))
      (ξ : yoneda.obj T ⟶ X) (Vf : BigFppfOver B S hS) (q : Vf ⟶ T)
      (i : yoneda.obj Vf ⟶ yoneda.obj Wch),
      IsPullback i (yoneda.map q) c ξ →
        ∃ r : ℕ, r ≤ d ∧
          IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map q) r)
    (hGrange : Set.range (pointsMap B S hS G.toFunctor G.ι) ⊆ Uᶜ) :
    ∀ (K : Type u) (_ : Field K) (T : BigFppfOver B S hS)
      (_ : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (CommRingCat.of K))
      (ξ : yoneda.obj T ⟶ G.toFunctor) (Vf : BigFppfOver B S hS) (q : Vf ⟶ T)
      (i : yoneda.obj Vf ⟶ yoneda.obj WT),
      IsPullback i (yoneda.map q) cT ξ →
        ∃ r : ℕ, r < d ∧
          IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map q) r := by
  intro K hK T eT ξ Vf q i hsqi
  have hpaste : IsPullback (i ≫ yoneda.map pW) (yoneda.map q) c (ξ ≫ G.ι) :=
    hsqi.paste_horiz hsq.flip
  obtain ⟨r, -, hrank⟩ := hU3 K hK T eT (ξ ≫ G.ι) Vf q (i ≫ yoneda.map pW) hpaste
  obtain ⟨t⟩ := nonempty_points_yoneda_of_isoSpec_toScheme B S hS T eT
  refine ⟨r, ?_, hrank⟩
  refine hU2 (yoneda.obj T) (ξ ≫ G.ι) (yoneda.obj Vf) (i ≫ yoneda.map pW) (yoneda.map q)
    hpaste t ?_ r (presheaf_isFiniteLocallyFreeOfRank_yoneda_map B S hS q hrank)
  rintro y ⟨z, rfl⟩
  refine hGrange ⟨pointsMap B S hS (yoneda.obj T) ξ z, ?_⟩
  rw [← Function.comp_apply (f := pointsMap B S hS G.toFunctor G.ι),
    ← pointsMap_comp B S hS (yoneda.obj T) ξ G.ι]

end AlgebraicGeometry.Space

end
