/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/ChangeOfSites/CommonBigSites.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: corrected; reduced to the declarations that this library needs; names of modules.
It was changed by Pat Lank in 2026; results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import Preliminaries.SetTheory.CutoffLimits
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.Zariski.BigSite

/-!
# A set-sized family of big sites has a common enlargement

A big Zariski, étale or fppf site is cut out of schemes by a size cutoff, and its covering
families are cut out by a further cardinal bound on their index types. Given a set-sized family
of such sites, both bounds can be enlarged simultaneously: there is a single big site of the
same kind whose cutoff and covering bound dominate those of every member of the family.

In particular that one site contains every object of every member, and every bounded covering
family of a member remains a bounded covering family in it.

## Main results

* `AlgebraicGeometry.isSite_etaleCutoff` — the étale covering families of the schemes below a
  size cutoff satisfy the site axioms.

## Implementation notes

The cutoff is a cardinal satisfying the conditions of Stacks 000J
(`AlgebraicGeometry.exists_isBigSchemeCutoff_gt`) above a cardinal dominating all the given
cutoffs; since the indexing type of the family is set-sized at the universe of the
schemes, that dominating cardinal can be taken to be a sum over a small model of the index
type, which is what `smallSumCardinal` is for. The covering bound is then the maximum of the
bound supplied by the set-sized-covering construction and the analogous sum of the given
bounds, and `covBounded_isSite_of_isSite` says that imposing a bound at least `ℵ₀` on a class
of covering families satisfying the site axioms leaves them satisfied.

The three site axioms for the covering families of a cutoff category are proved once, in
`isSite_of_cutoff_precoverage`, for the families whose image in schemes lies in a precoverage
with isomorphisms that is stable under composition and base change;
`AlgebraicGeometry.isSite_and_precoverage` is the general step, taken from
`library/SchemeTheory/TopologiesOnSchemes/ChangeOfSites/ChosenEtaleSite.lean`, and the three
topology-specific lemmas only supply those stability properties for the Zariski, étale and fppf
precoverages. The fibre products the base-change axiom needs come from the cutoff being closed
under them.

## References

* [Stacks Project, Tag 022J](https://stacks.math.columbia.edu/tag/022J)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace AlgebraicGeometry

private lemma trivial_isSite {C : Type u} [Category.{v} C] [HasPullbacks C] :
    IsSite (fun _ : Covering.{u, v, max u v} C => True) := by
  refine ⟨fun _ => trivial, fun _ _ _ _ _ => trivial, ?_⟩
  intro 𝒰 _ V g
  refine ⟨fun i => pullback (𝒰.2.f i) g,
    (fun i => pullback.fst (𝒰.2.f i) g),
    (fun i => pullback.snd (𝒰.2.f i) g),
    (fun i => IsPullback.of_hasPullback (𝒰.2.f i) g), trivial⟩

/-- The families of a size-bounded category of schemes whose image lies in a precoverage with
isomorphisms, stable under composition and base change, satisfy the site axioms. -/
private lemma isSite_of_cutoff_precoverage {Q : Precoverage Scheme.{u}}
    [Precoverage.HasIsos Q] [Q.IsStableUnderComposition] [Q.IsStableUnderBaseChange]
    (κ : Cardinal.{u}) :
    IsSite (fun E : Covering.{u + 1, u, u + 1}
      (AlgebraicGeometry.SchemeBelow κ) =>
        (E.2.map (AlgebraicGeometry.schemeBelowInclusion κ)).presieve₀ ∈
          Q ((AlgebraicGeometry.schemeBelowInclusion κ).obj E.1)) := by
  have h := isSite_and_precoverage
    (AlgebraicGeometry.schemeBelowInclusion κ) (fun _ : Covering _ => True) Q
    trivial_isSite
  simpa using h

/-- The étale covering families of the schemes of size below `κ` satisfy the site axioms. -/
public theorem isSite_etaleCutoff (κ : Cardinal.{u}) :
    IsSite (AlgebraicGeometry.IsEtaleCovering (κ := κ)) := by
  let P : MorphismProperty Scheme.{u} := @Etale
  have : MorphismProperty.IsStableUnderComposition P :=
    (inferInstance : MorphismProperty.IsMultiplicative P).toIsStableUnderComposition
  have : Scheme.etalePrecoverage.IsStableUnderComposition :=
    schemePrecoverage_stableUnderComposition P
  have : Scheme.etalePrecoverage.IsStableUnderBaseChange :=
    schemePrecoverage_stableUnderBaseChange P
  have : Precoverage.HasIsos Scheme.etalePrecoverage :=
    ⟨fun f _ ↦ Scheme.etalePretopology.has_isos f⟩
  have h := isSite_of_cutoff_precoverage (Q := Scheme.etalePrecoverage) κ
  change IsSite (fun E : Covering (AlgebraicGeometry.SchemeBelow κ) =>
    (E.2.map (AlgebraicGeometry.schemeBelowInclusion κ)).presieve₀ ∈
      Scheme.etalePrecoverage
        ((AlgebraicGeometry.schemeBelowInclusion κ).obj E.1))
  simpa [AlgebraicGeometry.IsEtaleCovering] using h

/-- The fppf covering families of `Sch_κ` satisfy the site axioms of Stacks 000X: the fppf
precoverage of schemes has isomorphisms, is stable under composition and under base change, so
its comap along the inclusion of `Sch_κ` — which is `AlgebraicGeometry.IsFppfCovering` — does
too.

Public because it is the input to every construction of a big fppf site with a prescribed
cutoff, not only to `AlgebraicGeometry.exists_common_bigFppfSite` below; see
`AlgebraicGeometry.BigFppfSite.exists_containing`. -/
public lemma isSite_fppfCutoff (κ : Cardinal.{u}) :
    IsSite (AlgebraicGeometry.IsFppfCovering (κ := κ)) := by
  let P : MorphismProperty Scheme.{u} :=
    @Flat ⊓ @LocallyOfFinitePresentation
  have : MorphismProperty.IsStableUnderBaseChange (@Flat) := inferInstance
  have : MorphismProperty.IsStableUnderBaseChange
      (@LocallyOfFinitePresentation) := inferInstance
  have : MorphismProperty.IsStableUnderBaseChange P := ⟨by
    intro X Y Y' S f g f' g' sq hg
    exact ⟨(inferInstance : MorphismProperty.IsStableUnderBaseChange
      (@Flat)).of_isPullback sq hg.1,
      (inferInstance : MorphismProperty.IsStableUnderBaseChange
      (@LocallyOfFinitePresentation)).of_isPullback sq hg.2⟩⟩
  have : MorphismProperty.IsStableUnderComposition P := ⟨fun f g hf hg =>
    ⟨MorphismProperty.comp_mem @Flat f g hf.1 hg.1,
      MorphismProperty.comp_mem @LocallyOfFinitePresentation f g hf.2 hg.2⟩⟩
  have : MorphismProperty.ContainsIdentities P := ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩⟩
  have : Precoverage.HasIsos Scheme.fppfPrecoverage := by
    unfold Scheme.fppfPrecoverage
    infer_instance
  have : Scheme.fppfPrecoverage.IsStableUnderComposition :=
    schemePrecoverage_stableUnderComposition P
  have : Scheme.fppfPrecoverage.IsStableUnderBaseChange :=
    schemePrecoverage_stableUnderBaseChange P
  have h := isSite_of_cutoff_precoverage (Q := Scheme.fppfPrecoverage) κ
  change IsSite (fun E : Covering (AlgebraicGeometry.SchemeBelow κ) =>
    E.2.presieve₀ ∈ Scheme.fppfPrecoverage.comap
      (AlgebraicGeometry.schemeBelowInclusion κ) E.1)
  simpa [AlgebraicGeometry.IsFppfCovering, Precoverage.mem_comap_iff,
    PreZeroHypercover.presieve₀, PreZeroHypercover.map] using h

end AlgebraicGeometry
