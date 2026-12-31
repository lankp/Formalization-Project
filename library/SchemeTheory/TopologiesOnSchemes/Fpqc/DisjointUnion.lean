/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fpqc/DisjointUnion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.Topology.Sets.CompactOpenCovered
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Characterization

/-!
# Fpqc coverings and disjoint unions

## Main results

* `AlgebraicGeometry.ofArrows_mem_fpqcPrecoverage_iff_singleton_sigmaDesc_mem`: a family of
  morphisms of schemes is an fpqc covering if and only if the morphism from the disjoint union of
  its sources is one.

## References

* [Stacks Project, Tag 040I](https://stacks.math.columbia.edu/tag/040I)
-/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace

namespace AlgebraicGeometry

/-- A subset of `T` is covered by compact opens of the `T' i` if and only if it is covered by one of
their disjoint union. -/
private lemma isCompactOpenCovered_iff_sigmaDesc
    {ι : Type v} [Small.{u} ι] {T : Scheme.{u}} (T' : ι → Scheme.{u})
    (f : ∀ i, T' i ⟶ T) (U : T.Opens) :
    IsCompactOpenCovered (fun i ↦ (f i).base) (U : Set T) ↔
      IsCompactOpenCovered (fun _ : PUnit.{u + 1} ↦ (Sigma.desc f).base) (U : Set T) := by
  refine ⟨fun h ↦ .of_comp (g := fun i ↦ (f i).base) (a := fun _ ↦ PUnit.unit)
    (fun i ↦ (Sigma.ι T' i).base) (fun i ↦ (Sigma.ι T' i).continuous) (fun i ↦ ?_)
    (fun _ ↦ (Sigma.desc f).continuous) U.2 h, fun h ↦ ?_⟩
  · funext x
    simp [← Scheme.Hom.comp_apply]
  · obtain ⟨V, hV, hU⟩ := IsCompactOpenCovered.iff_of_unique.mp h
    obtain ⟨s, hs, W, hW, hc⟩ := IsCompactOpenCovered.of_isOpenMap
      (f := fun i ↦ (Sigma.ι T' i).base)
      (fun i ↦ (Sigma.ι T' i).continuous) (fun i ↦ (Sigma.ι T' i).isOpenEmbedding.isOpenMap)
      (fun x _ ↦ (sigmaOpenCover T').exists_eq x) V.2 hV
    refine ⟨s, hs, W, hW, ?_⟩
    rw [← hU, ← hc]
    simp [Set.image_iUnion, Set.image_image, ← Scheme.Hom.comp_apply]

private lemma flat_sigmaDesc_iff
    {ι : Type v} [Small.{u} ι] {T : Scheme.{u}} (T' : ι → Scheme.{u})
    (f : ∀ i, T' i ⟶ T) : (∀ i, Flat (f i)) ↔ Flat (Sigma.desc f) := by
  refine ⟨fun _ ↦ inferInstance, fun h i ↦ ?_⟩
  simpa only [Sigma.ι_comp_desc] using
    MorphismProperty.comp_mem _ _ _ (inferInstance : Flat (Sigma.ι T' i)) h

/-- A family of morphisms of schemes is an fpqc covering if and only if the induced morphism from
the disjoint union of the sources is one. -/
@[stacks 040I]
lemma ofArrows_mem_fpqcPrecoverage_iff_singleton_sigmaDesc_mem
    {ι : Type v} [Small.{u} ι] {T : Scheme.{u}} (T' : ι → Scheme.{u})
    (f : ∀ i, T' i ⟶ T) :
    Presieve.ofArrows T' f ∈ Scheme.fpqcPrecoverage T ↔
      Presieve.singleton (Sigma.desc f) ∈ Scheme.fpqcPrecoverage T := by
  rw [← Presieve.ofArrows_pUnit.{u} (Sigma.desc f),
    mem_fpqcPrecoverage_iff_isCompactOpenCovered (T := T) (X := T') f,
    mem_fpqcPrecoverage_iff_isCompactOpenCovered (T := T)
      (X := fun _ : PUnit ↦ (∐ T' : Scheme.{u})) (fun _ ↦ Sigma.desc f)]
  exact and_congr ((flat_sigmaDesc_iff T' f).trans ⟨fun h _ ↦ h, fun h ↦ h PUnit.unit⟩)
    (forall₂_congr fun U _ ↦ isCompactOpenCovered_iff_sigmaDesc T' f U)

end AlgebraicGeometry
