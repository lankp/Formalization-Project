/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Syntomic/Stability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Pullbacks
public import SchemeTheory.MorphismsOfSchemes.Syntomic.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings

/-!
# Syntomic coverings form a site

## Main results

* `AlgebraicGeometry.isSyntomicCovering_singleton_of_isIso`: an isomorphism is a covering.
* `AlgebraicGeometry.IsSyntomicCovering.comp`: coverings of the members of a covering compose.
* `AlgebraicGeometry.isSyntomicCovering_pullback`: a base change of a covering is a covering.

## References

* [Stacks Project, Tag 0227](https://stacks.math.columbia.edu/tag/0227)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry

/-- An isomorphism is a syntomic covering. -/
@[stacks 0227 "part (1)"]
lemma isSyntomicCovering_singleton_of_isIso {T' T : Scheme.{u}}
    (f : T' ⟶ T) [IsIso f] :
    IsSyntomicCovering (fun _ : Unit ↦ T') (fun _ ↦ f) := by
  exact ⟨fun _ ↦ syntomic_of_isOpenImmersion f,
    (Set.iUnion_const _).trans f.surjective.range_eq⟩

/-- A syntomic covering of every member of a syntomic covering of `T` gives a syntomic covering of
`T`. -/
@[stacks 0227 "part (2)"]
lemma IsSyntomicCovering.comp {T : Scheme.{u}} {I : Type v}
    (X : I → Scheme.{u}) (f : ∀ i, X i ⟶ T)
    (hf : IsSyntomicCovering X f) {J : I → Type w}
    (Y : ∀ i, J i → Scheme.{u}) (g : ∀ i j, Y i j ⟶ X i)
    (hg : ∀ i, IsSyntomicCovering (Y i) (g i)) :
    IsSyntomicCovering
      (fun ij : Σ i, J i ↦ Y ij.1 ij.2)
      (fun ij ↦ g ij.1 ij.2 ≫ f ij.1) := by
  refine ⟨fun ij ↦ MorphismProperty.comp_mem _ _ _ ((hg ij.1).1 ij.2) (hf.1 ij.1),
    Set.eq_univ_iff_forall.mpr fun t ↦ ?_⟩
  obtain ⟨i, x, hx⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hf.2 t)
  obtain ⟨j, y, hy⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp (hg i).2 x)
  exact Set.mem_iUnion.mpr ⟨⟨i, j⟩, Set.mem_range.mpr ⟨y, by simp [hy, hx]⟩⟩

/-- The base change of a syntomic covering is a syntomic covering. -/
@[stacks 0227 "part (3)"]
lemma isSyntomicCovering_pullback {T : Scheme.{u}} {I : Type v}
    (X : I → Scheme.{u}) (f : ∀ i, X i ⟶ T) {T' : Scheme.{u}}
    (g : T' ⟶ T) (hf : IsSyntomicCovering X f) :
    IsSyntomicCovering
      (fun i ↦ pullback (f i) g)
      (fun i ↦ pullback.snd (f i) g) := by
  refine ⟨fun i ↦ syntomic_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback (f i) g) (hf.1 i), Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hf.2 (g x))
  obtain ⟨z, _, hzsnd⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := f i) (g := g) y x hy
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_range.mpr ⟨z, hzsnd⟩⟩

end AlgebraicGeometry
