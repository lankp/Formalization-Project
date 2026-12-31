/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/SpreadOutPreliminaries.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.MoreOnMorphisms.Locus
public import SchemeTheory.MoreOnMorphisms.LocusOpen

/-!
# Open subschemes of the fibres of a morphism of finite presentation

## Main results

* `AlgebraicGeometry.ConnectedComponentSection.geometricallyReduced_comp_opens`: an open subscheme
  of a geometrically reduced scheme over a base is geometrically reduced.
* `AlgebraicGeometry.ConnectedComponentSection.exists_closed_cohenMacaulay_point_mem_opens`: a
  nonempty open of a fibre of a flat morphism locally of finite presentation contains a closed point
  of the fibre at which the morphism is Cohen–Macaulay.
* `AlgebraicGeometry.ConnectedComponentSection.exists_isCompact_opens_preimage_fiber_eq`: an open of
  a fibre is the trace of a quasi-compact open of the source.

## References

* [Stacks Project, Lemma 37.46.2 (Tag 055W)](https://stacks.math.columbia.edu/tag/055W)
* [Stacks Project, Lemma 37.22.7 (Tag 045U)](https://stacks.math.columbia.edu/tag/045U)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology

universe u

namespace AlgebraicGeometry.ConnectedComponentSection

/-- An open subscheme of a geometrically reduced family is geometrically reduced. -/
theorem geometricallyReduced_comp_opens {X Y : Scheme.{u}} (f : X ⟶ Y) (U : X.Opens)
    [GeometricallyReduced f] : GeometricallyReduced (U.ι ≫ f) := by
  constructor
  intro K _ y Z fst snd h
  have hP : IsReduced (pullback f y) :=
    GeometricallyReduced.geometrically_isReduced (f := f) (K := K) y
      (pullback.fst f y) (pullback.snd f y) (IsPullback.of_hasPullback f y)
  let k : Z ⟶ pullback f y := h.isoPullback.hom ≫ (pullbackRightPullbackFstIso f y U.ι).inv ≫
    pullback.snd U.ι (pullback.fst f y)
  have hk : IsOpenImmersion k := by
    dsimp [k]
    infer_instance
  exact isReduced_of_isOpenImmersion k

/-- A nonempty open of a fibre of a flat family locally of finite presentation contains a point
which is closed in the fibre and at which the family is Cohen–Macaulay. -/
@[sga "3 VIA 1.1.2" "special case"]
theorem exists_closed_cohenMacaulay_point_mem_opens {X S : Scheme.{u}} (f : X ⟶ S) (s : S)
    (T : (f.fiber s).Opens) [LocallyOfFinitePresentation f] [Flat f]
    (hT : (T : Set (f.fiber s)).Nonempty) :
    ∃ y : f.fiber s, y ∈ T ∧ y ∈ closedPoints (f.fiber s) ∧
      Scheme.Hom.IsCohenMacaulayAt f
        (fun y : S ↦ isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f y)
        (f.fiberι s y) := by
  let hf : ∀ y : S, IsLocallyNoetherian (f.fiber y) := fun y ↦
    isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f y
  let C : Set (f.fiber s) := (f.fiberι s) ⁻¹' {x : X | Scheme.Hom.IsCohenMacaulayAt f hf x}
  have hC : IsOpen C := (isOpen_setOf_isCohenMacaulayAt f).preimage (f.fiberι s).continuous
  have hInt : ((T : Set (f.fiber s)) ∩ C).Nonempty :=
    (dense_cohenMacaulayAt_fiber f s : Dense C).inter_open_nonempty _ T.2 hT
  obtain ⟨y, hy⟩ := nonempty_inter_closedPoints hInt (T.2.inter hC).isLocallyClosed
  exact ⟨y, hy.1.1, hy.2, hy.1.2⟩

/-- An open of a fibre of a quasi-compact family locally of finite presentation is the trace on that
fibre of a quasi-compact open of the total space, which may moreover be taken inside the preimage of
any prescribed open neighbourhood of the base point. -/
theorem exists_isCompact_opens_preimage_fiber_eq {X S : Scheme.{u}} (f : X ⟶ S) (s : S)
    [LocallyOfFinitePresentation f] [QuasiCompact f] (T : (f.fiber s).Opens) (S₀ : S.Opens)
    (hs₀ : s ∈ S₀) :
    ∃ W : X.Opens, IsCompact (W : Set X) ∧ (f.fiberι s) ⁻¹ᵁ W = T ∧ W ≤ f ⁻¹ᵁ S₀ := by
  have : IsLocallyNoetherian (f.fiber s) :=
    isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f s
  have : IsNoetherian (f.fiber s) := ⟨⟩
  obtain ⟨O, hO, hpre⟩ := (f.fiberι s).isEmbedding.isInducing.isOpen_iff.mp T.2
  have hmem {x} (hx : x ∈ T) : f.fiberι s x ∈ O ∩ f ⁻¹' S₀ :=
    ⟨hpre.ge hx, (congrArg (· ∈ S₀) (f.apply_fiberι s x)).mpr hs₀⟩
  obtain ⟨W, hW, hWo, hTW, hWO⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    ((TopologicalSpace.NoetherianSpace.isCompact (T : Set (f.fiber s))).image
      (f.fiberι s).continuous)
    (hO.inter (S₀.2.preimage f.continuous)) (Set.image_subset_iff.2 fun _ ↦ hmem)
  exact ⟨⟨W, hWo⟩, hW, TopologicalSpace.Opens.ext <|
    Set.Subset.antisymm (fun _ hx ↦ hpre.le (hWO hx).1)
    (fun _ hx ↦ hTW ⟨_, hx, rfl⟩), fun _ hx ↦ (hWO hx).2⟩

end AlgebraicGeometry.ConnectedComponentSection
