/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/More/RelativeDimensionLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings,
proofs.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.MoreOnGroupoidSchemes.GroupoidSituation
public import SchemeTheory.MoreOnGroupoidSchemes.MaximalLocus
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic

/-!
# The relative dimension of `U' ×_U R ⟶ U`

Let `(U, R, s, t, c)` be a groupoid scheme and `g : U' ⟶ U`, with `s`, `t` and `g` locally of finite
type.

## Main results

* `AlgebraicGeometry.exists_open_with_preimage_maximal_relativeDimensionLE`: the greatest open on
  which `h : U' ×_{g, U, t} R ⟶ U` has relative dimension at most `d` is the inverse image of an
  open of `U'`.

## References

* [Stacks Project, Tag 047W](https://stacks.math.columbia.edu/tag/047W)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- If `f` has relative dimension at most `d` on `W`, then its fibres have local dimension at most
`d` at the points of `W`. -/
private lemma topologicalKrullDimAt_fiber_le_of_relativeDimensionLE
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] {d : ℕ} {W : X.Opens}
    (hW : RelativeDimensionLE (W.ι ≫ f) d) {x : X} (hx : x ∈ W) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) ≤ (d : WithBot ℕ∞) := by
  have h := hW ⟨x, hx⟩
  unfold RelativeDimensionLEAt at h
  rwa [fiberDimensionAt_comp_openImmersion W.ι f ⟨x, hx⟩] at h

/-- On the open where its fibres have local dimension at most `d`, `f` has relative dimension at
most `d`. -/
private lemma relativeDimensionLE_fiberDimensionAt_le_opens
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (d : ℕ) :
    RelativeDimensionLE
      (Scheme.Opens.ι (⟨_, isOpen_setOf_fiberDimensionAt_le f d⟩ : X.Opens) ≫ f) d := by
  intro x
  rw [relativeDimensionLEAt_iff, fiberDimensionAt_comp_openImmersion _ f x]
  exact x.property

/-- A morphism locally of finite type has a greatest open on which its relative dimension is at most
`d`. -/
private lemma exists_greatest_relativeDimensionLE_locus
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (d : ℕ) :
    ∃ V : X.Opens, IsGreatest {W : X.Opens | RelativeDimensionLE (W.ι ≫ f) d} V :=
  ⟨_, relativeDimensionLE_fiberDimensionAt_le_opens f d, fun _ hW _ hx ↦
    topologicalKrullDimAt_fiber_le_of_relativeDimensionLE f hW hx⟩

/-- The greatest open on which `f` has relative dimension at most `d` consists of the points at
which the fibre has local dimension at most `d`. -/
private lemma greatest_relativeDimensionLE_locus_mem_iff
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (d : ℕ) (V : X.Opens)
    (hV : IsGreatest {W : X.Opens | RelativeDimensionLE (W.ι ≫ f) d} V) (x : X) :
    x ∈ V ↔ topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) ≤ (d : WithBot ℕ∞) :=
  ⟨topologicalKrullDimAt_fiber_le_of_relativeDimensionLE f hV.1,
    fun hx ↦ hV.2 (relativeDimensionLE_fiberDimensionAt_le_opens f d) hx⟩

/-- The greatest open on which a morphism has relative dimension at most `d` is compatible with base
change. -/
private lemma isGreatest_relativeDimensionLE_of_isPullback {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {p : X' ⟶ X} {q : Y' ⟶ Y} [LocallyOfFiniteType f] [LocallyOfFiniteType f']
    (hp : IsPullback p f' f q) (d : ℕ) {V : X.Opens}
    (hV : IsGreatest {W : X.Opens | RelativeDimensionLE (W.ι ≫ f) d} V) :
    IsGreatest {W : X'.Opens | RelativeDimensionLE (W.ι ≫ f') d} (p ⁻¹ᵁ V) := by
  refine ⟨fun x ↦ ?_, fun W hW x hx ↦ ?_⟩
  · rw [relativeDimensionLEAt_iff, fiberDimensionAt_comp_openImmersion (p ⁻¹ᵁ V).ι f' x]
    change topologicalKrullDimAt (f'.fiber (f' x.1)) (f'.asFiber x.1) ≤ (d : WithBot ℕ∞)
    rw [topologicalKrullDimAt_fiber_eq_of_isPullback hp x.1]
    exact (greatest_relativeDimensionLE_locus_mem_iff f d V hV (p x.1)).mp x.property
  · refine (greatest_relativeDimensionLE_locus_mem_iff f d V hV (p x)).mpr ?_
    rw [← topologicalKrullDimAt_fiber_eq_of_isPullback hp x]
    exact topologicalKrullDimAt_fiber_le_of_relativeDimensionLE f' hW hx

/-- The greatest open on which `h : U' ×_{g, U, t} R ⟶ U` has relative dimension at most `d` is the
inverse image of an open of `U'`. -/
@[stacks 047W "relative dimension at most d"]
theorem exists_open_with_preimage_maximal_relativeDimensionLE
    (D : LocallyOfFiniteTypeGroupoidSituation) (d : ℕ) :
    let _ : LocallyOfFiniteType
        (pullback.snd D.g D.groupoid.target.left ≫ D.groupoid.source.left) := inferInstance
    ∃ W : D.U'.Opens,
      IsGreatest
        {V : (pullback D.g D.groupoid.target.left).Opens |
          RelativeDimensionLE
            (V.ι ≫ pullback.snd D.g D.groupoid.target.left ≫ D.groupoid.source.left) d}
        ((pullback.fst D.g D.groupoid.target.left) ⁻¹ᵁ W) := by
  let P : MorphismProperty Scheme := fun _ _ f ↦
    ∃ (_ : LocallyOfFiniteType f), RelativeDimensionLE f d
  let Q : MorphismProperty Scheme := @LocallyOfFiniteType
  have hPQ {X Y : Scheme} (f : X ⟶ Y) [LocallyOfFiniteType f] :
      P f ↔ RelativeDimensionLE f d := ⟨fun ⟨_, hd⟩ ↦ hd, fun hd ↦ ⟨inferInstance, hd⟩⟩
  have h := exists_open_with_preimage_maximal_locus P Q Q (fun {_ _} _ h ↦ h)
    (fun f hf ↦ by
      have : LocallyOfFiniteType f := hf
      simpa only [hPQ] using exists_greatest_relativeDimensionLE_locus f d)
    (fun {_ _ _ _ f f' _ _} hf hq hp V hV ↦ by
      have : LocallyOfFiniteType f := hf
      have : LocallyOfFiniteType f' := MorphismProperty.of_isPullback hp (P := Q) hf
      simp only [hPQ] at hV ⊢
      exact isGreatest_relativeDimensionLE_of_isPullback hp d hV)
    D.groupoid D.g inferInstance inferInstance inferInstance
  simpa only [hPQ] using h

end AlgebraicGeometry
