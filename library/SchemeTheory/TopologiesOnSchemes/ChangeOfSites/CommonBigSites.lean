/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/ChangeOfSites/CommonBigSites.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules, docstrings and proofs. It was changed by Pat
Lank in 2026.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.CutoffLimits
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import SchemeTheory.TopologiesOnSchemes.Zariski.BigSite

/-!
# The étale and the fppf coverings of the schemes below a cardinal form a site

## Main results

* `isSite_covBounded`: the coverings of a site whose index sets are bounded by an infinite cardinal
  form a site.
* `AlgebraicGeometry.isSite_etaleCutoff`, `AlgebraicGeometry.isSite_fppfCutoff`: the étale and the
  fppf coverings of the schemes of size below `κ` form a site.

## References

* [Stacks Project, Tag 022J](https://stacks.math.columbia.edu/tag/022J)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits

universe u v w

/-- The coverings of a site whose index sets are bounded by an infinite cardinal form a site. -/
theorem isSite_covBounded {C : Type u} [Category.{v} C] {IsCov : Covering.{u, v, w} C → Prop}
    (h : IsSite IsCov) {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) : IsSite (CovBounded IsCov κ) := by
  obtain ⟨hIso, hComp, hBC⟩ := h
  refine ⟨fun f _ ↦ ⟨hIso f, (mk_punit.trans_le one_le_aleph0).trans hκ⟩,
    fun 𝒰 h𝒰 𝒱 h𝒱 ht ↦ ⟨hComp 𝒰 h𝒰.1 𝒱 (fun i ↦ (h𝒱 i).1) ht, ?_⟩, fun 𝒰 h𝒰 V g ↦ ?_⟩
  · calc
      #(Σ i, (𝒱 i).2.I₀) = sum fun i ↦ #(𝒱 i).2.I₀ := mk_sigma _
      _ ≤ #𝒰.2.I₀ * κ := (sum_le_sum _ _ fun i ↦ (h𝒱 i).2).trans (by simp)
      _ ≤ κ * κ := mul_le_mul' h𝒰.2 le_rfl
      _ = κ := mul_eq_self hκ
  · obtain ⟨P, p₁, p₂, hp, hcov⟩ := hBC 𝒰 h𝒰.1 V g
    exact ⟨P, p₁, p₂, hp, hcov, h𝒰.2⟩

namespace AlgebraicGeometry

private lemma isSite_true {C : Type u} [Category.{v} C] [HasPullbacks C] :
    IsSite (fun _ : Covering.{u, v, max u v} C ↦ True) :=
  ⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial, fun 𝒰 _ _ g ↦
    ⟨fun i ↦ pullback (𝒰.2.f i) g, fun i ↦ pullback.fst (𝒰.2.f i) g,
      fun i ↦ pullback.snd (𝒰.2.f i) g, fun i ↦ .of_hasPullback (𝒰.2.f i) g, trivial⟩⟩

/-- The coverings of the schemes of size below `κ` by morphisms with `P` form a site. -/
private lemma isSite_cutoff (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative]
    [P.IsStableUnderBaseChange] (κ : Cardinal.{u}) :
    IsSite (fun E : Covering.{u + 1, u, u + 1} (SchemeBelow κ) ↦
      (E.2.map (schemeBelowInclusion κ)).presieve₀ ∈
        Scheme.precoverage P ((schemeBelowInclusion κ).obj E.1)) := by
  have := schemePrecoverage_stableUnderComposition P
  have := schemePrecoverage_stableUnderBaseChange P
  simpa using isSite_and_precoverage (schemeBelowInclusion κ) (fun _ : Covering _ ↦ True)
    (Scheme.precoverage P) isSite_true

/-- The étale coverings of the schemes of size below `κ` form a site. -/
theorem isSite_etaleCutoff (κ : Cardinal.{u}) : IsSite (IsEtaleCovering (κ := κ)) :=
  isSite_cutoff @Etale κ

/-- The fppf coverings of the schemes of size below `κ` form a site. -/
theorem isSite_fppfCutoff (κ : Cardinal.{u}) : IsSite (IsFppfCovering (κ := κ)) := by
  have : (@Flat ⊓ @LocallyOfFinitePresentation :
      MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
    .inf (P := @Flat) (Q := @LocallyOfFinitePresentation)
  have : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsMultiplicative :=
    { id_mem := fun _ ↦ ⟨inferInstance, inferInstance⟩
      comp_mem := fun f g hf hg ↦ ⟨MorphismProperty.comp_mem @Flat f g hf.1 hg.1,
        MorphismProperty.comp_mem @LocallyOfFinitePresentation f g hf.2 hg.2⟩ }
  convert isSite_cutoff (@Flat ⊓ @LocallyOfFinitePresentation) κ using 2 with E
  simp only [IsFppfCovering, Precoverage.mem_comap_iff, Scheme.fppfPrecoverage,
    PreZeroHypercover.presieve₀, PreZeroHypercover.map, Presieve.map_ofArrows]

end AlgebraicGeometry
