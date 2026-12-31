/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/
SectionedLocusBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.OpenLocus

/-!
# Connected components of fibres met by the section of a base change

Let `f : X ⟶ Y` and `g : Z ⟶ Y` be morphisms with a lift `σ : Z ⟶ X` of `g`. Then `X ×_Y Z ⟶ Z` has
a section, and this file studies the union of the connected components of its fibres that meet the
section.

## Main definitions

* `AlgebraicGeometry.ConnectedComponentSection.ofSection`: a morphism with a section as an object of
  `AlgebraicGeometry.ConnectedAlongSection`.
* `AlgebraicGeometry.ConnectedComponentSection.sectionedPullback`: the morphism `X ×_Y Z ⟶ Z` with
  the section given by `σ`.

## Main results

* `AlgebraicGeometry.ConnectedComponentSection.mem_locus_of_geometricallyConnected_fiber`: the locus
  contains every geometrically connected fibre.
* `AlgebraicGeometry.ConnectedComponentSection.sectionedPullback_locus_eq_preimage`: its formation
  commutes with base change.
* `AlgebraicGeometry.ConnectedComponentSection.locus_congr_of_cross_component`: the loci of two
  sections agree where the sections lie in the same connected components.
* `AlgebraicGeometry.ConnectedComponentSection.exists_nhd_cross_section`: near a geometrically
  connected fibre, the two sections over `Z ×_Y Z` lie in the same connected components.

## References

* [Stacks Project, Lemma 37.29.2 (Tag 055M)](https://stacks.math.columbia.edu/tag/055M)
* [Stacks Project, Lemma 37.29.4 (Tag 055P)](https://stacks.math.columbia.edu/tag/055P)
* [Stacks Project, Lemma 37.29.6 (Tag 055R)](https://stacks.math.columbia.edu/tag/055R)
* [Stacks Project, Lemma 37.46.1 (Tag 057I)](https://stacks.math.columbia.edu/tag/057I)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Morphisms Topology

universe u

namespace AlgebraicGeometry.ConnectedComponentSection

/-- A morphism together with a section, as a `AlgebraicGeometry.ConnectedAlongSection`. -/
abbrev ofSection {X Y : Scheme.{u}} (F : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ F = 𝟙 Y) :
    ConnectedAlongSection.{u} := ⟨X, Y, F, s, hs⟩

/-- The base change of `f : X ⟶ Y` along `k : P ⟶ Y`, sectioned by a factorization `t` of `k`
through `f`. -/
noncomputable abbrev sectionedPullback {X Y P : Scheme.{u}} (f : X ⟶ Y) (k : P ⟶ Y)
    (t : P ⟶ X) (ht : t ≫ f = k) : ConnectedAlongSection.{u} :=
  ofSection (pullback.snd f k)
    (pullback.lift t (𝟙 P) (ht.trans (Category.id_comp k).symm)) (pullback.lift_snd _ _ _)

/-- The fibrewise connected component selected by the section is the connected component of the
point the section selects. -/
theorem fiberComponent_eq_connectedComponent (D : ConnectedAlongSection.{u}) (z : D.Y) :
    D.fiberComponent z = connectedComponent (D.sectionPoint z) := rfl

/-- The locus of a sectioned base change of a flat, finitely presented morphism
with geometrically reduced fibres is open. -/
theorem sectionedPullback_locus_isOpen {X Y P : Scheme.{u}} (f : X ⟶ Y) (k : P ⟶ Y)
    (t : P ⟶ X) (ht : t ≫ f = k)
    (hfp : FinitePresentation f) (hflat : Flat f)
    (hreduced : ∀ y : Y, GeometricallyReduced (f.fiberToSpecResidueField y)) :
    IsOpen (sectionedPullback f k t ht).locus := by
  have : LocallyOfFinitePresentation f := hfp.locallyOfFinitePresentation
  have : QuasiCompact f := hfp.quasiCompact
  have : QuasiSeparated f := hfp.quasiSeparated
  have : Flat f := hflat
  have : GeometricallyReduced f := geometricallyReduced_of_fibers f hreduced
  exact ConnectedAlongSection.isOpen_locus _
    (FinitePresentation.mk inferInstance inferInstance inferInstance)

/-- A point in the image of the fibre inclusion over `y` lies over `y`. -/
private theorem apply_eq_of_fiberι_eq {X Y : Scheme.{u}} (F : X ⟶ Y) {y : Y} {x : F.fiber y}
    {a : X} (h : F.fiberι y x = a) : F a = y := by
  have : a ∈ Set.range (F.fiberι y) := ⟨x, h⟩
  rw [F.range_fiberι] at this
  simpa using this

/-- A section of `F` sends each point of the base to a point lying over it. -/
private theorem apply_section {X Y : Scheme.{u}} {F : X ⟶ Y} {s : Y ⟶ X} (hs : s ≫ F = 𝟙 Y)
    (y : Y) : F (s y) = y := by
  simpa using congrArg (fun m : Y ⟶ Y ↦ m y) hs

/-- The two projections of a pullback agree on points after composing with the structure maps. -/
private theorem pullback_condition_apply {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (e : ↥(pullback f g)) : f (pullback.fst f g e) = g (pullback.snd f g e) := by
  simpa using congrArg (fun φ : pullback f g ⟶ Z ↦ φ e) (pullback.condition (f := f) (g := g))

/-- A point whose fibre is geometrically connected lies in the sectioned locus `X⁰`. -/
theorem mem_locus_of_geometricallyConnected_fiber (D : ConnectedAlongSection.{u}) (z : D.Y)
    (hconn : GeometricallyConnected (D.f.fiberToSpecResidueField z)) (e : D.X)
    (he : D.f e = z) : e ∈ D.locus := by
  subst he
  have : GeometricallyConnected (D.f.fiberToSpecResidueField (D.f e)) := hconn
  have : ConnectedSpace (D.f.fiber (D.f e)) :=
    GeometricallyConnected.connectedSpace_of_subsingleton
      (f := D.f.fiberToSpecResidueField (D.f e))
  refine (D.mem_locus e).mpr ⟨D.f e, D.f.asFiber e, ?_, D.f.fiberι_asFiber e⟩
  rw [fiberComponent_eq_connectedComponent, PreconnectedSpace.connectedComponent_eq_univ]
  trivial

/-- Every point of a geometrically connected fibre of `f` lies in the locus of the sectioned base
change of `f` along a map through which the section factors. -/
theorem mem_sectionedPullback_locus_of_fiber {X Y P : Scheme.{u}} (f : X ⟶ Y) (k : P ⟶ Y)
    (t : P ⟶ X) (ht : t ≫ f = k) (y : Y)
    (hconn : GeometricallyConnected (f.fiberToSpecResidueField y))
    (e : ↥(pullback f k)) (he : (pullback.fst f k ≫ f) e = y) :
    e ∈ (sectionedPullback f k t ht).locus := by
  have hy : k ((pullback.snd f k) e) = y := (pullback_condition_apply f k e).symm.trans he
  refine mem_locus_of_geometricallyConnected_fiber (sectionedPullback f k t ht)
    ((pullback.snd f k) e) ?_ e rfl
  exact pullback_fiber_geometricallyConnected f k ((pullback.snd f k) e) (by rw [hy]; exact hconn)

/-- For a sectioned base change: the locus of the base change of `f` along `k` is the preimage,
under a cartesian comparison map over `π`, of the locus of the base change along `g`. -/
@[sga "3 VIB 4.2" "more general"]
theorem sectionedPullback_locus_eq_preimage {X Y Z P : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y)
    (σ : Z ⟶ X) (hσ : σ ≫ f = g) (π : P ⟶ Z) (k : P ⟶ Y)
    (ht : (π ≫ σ) ≫ f = k) (m : pullback f k ⟶ pullback f g)
    (hm : IsPullback m (pullback.snd f k) (pullback.snd f g) π)
    (hmfst : m ≫ pullback.fst f g = pullback.fst f k) :
    (sectionedPullback f k (π ≫ σ) ht).locus =
      m ⁻¹' (sectionedPullback f g σ hσ).locus := by
  refine ConnectedAlongSection.locus_eq_preimage_of_isPullback (sectionedPullback f g σ hσ)
    (sectionedPullback f k (π ≫ σ) ht) m π hm ?_
  have e₁ : (sectionedPullback f k (π ≫ σ) ht).s ≫ pullback.fst f k = π ≫ σ :=
    pullback.lift_fst _ _ _
  have e₂ : (sectionedPullback f k (π ≫ σ) ht).s ≫ pullback.snd f k = 𝟙 P :=
    pullback.lift_snd _ _ _
  have e₃ : (sectionedPullback f g σ hσ).s ≫ pullback.fst f g = σ := pullback.lift_fst _ _ _
  have e₄ : (sectionedPullback f g σ hσ).s ≫ pullback.snd f g = 𝟙 Z := pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, hmfst, e₁, Category.assoc, e₃]
  · rw [Category.assoc, hm.w, ← Category.assoc, e₂, Category.id_comp, Category.assoc, e₄,
      Category.comp_id]

/-- The loci attached to two sections of one morphism agree over any set of base points at which the
two sections select the same fibrewise connected component. -/
theorem locus_congr_of_cross_component {X Y : Scheme.{u}} (F : X ⟶ Y) (s₀ s₁ : Y ⟶ X)
    (hs₀ : s₀ ≫ F = 𝟙 Y) (hs₁ : s₁ ≫ F = 𝟙 Y) (S : Set Y)
    (hcross₀₁ : ∀ y ∈ S, (ofSection F s₀ hs₀).sectionPoint y ∈
      connectedComponent ((ofSection F s₁ hs₁).sectionPoint y))
    (hcross₁₀ : ∀ y ∈ S, (ofSection F s₁ hs₁).sectionPoint y ∈
      connectedComponent ((ofSection F s₀ hs₀).sectionPoint y))
    (a : X) (ha : F a ∈ S) :
    a ∈ (ofSection F s₀ hs₀).locus ↔ a ∈ (ofSection F s₁ hs₁).locus := by
  have key : ∀ (t₀ t₁ : Y ⟶ X) (ht₀ : t₀ ≫ F = 𝟙 Y) (ht₁ : t₁ ≫ F = 𝟙 Y),
      (∀ y ∈ S, (ofSection F t₀ ht₀).sectionPoint y ∈
        connectedComponent ((ofSection F t₁ ht₁).sectionPoint y)) →
      a ∈ (ofSection F t₀ ht₀).locus → a ∈ (ofSection F t₁ ht₁).locus := by
    intro t₀ t₁ ht₀ ht₁ hcross hmem
    obtain ⟨y, x, hxcomp, hxa⟩ := ((ofSection F t₀ ht₀).mem_locus a).mp hmem
    have hy : y ∈ S := apply_eq_of_fiberι_eq F hxa ▸ ha
    refine ((ofSection F t₁ ht₁).mem_locus a).mpr ⟨y, x, ?_, hxa⟩
    rw [fiberComponent_eq_connectedComponent] at hxcomp ⊢
    rw [← connectedComponent_eq_iff_mem.mpr (hcross y hy)]
    exact hxcomp
  exact ⟨key s₀ s₁ hs₀ hs₁ hcross₀₁, key s₁ s₀ hs₁ hs₀ hcross₁₀⟩

/-- If the value of one section lies in the locus attached to another section, then the two sections
select the same fibrewise connected component there. -/
theorem sectionPoint_mem_connectedComponent_of_mem_locus {X Y : Scheme.{u}} (F : X ⟶ Y)
    (s₀ s₁ : Y ⟶ X) (hs₀ : s₀ ≫ F = 𝟙 Y) (hs₁ : s₁ ≫ F = 𝟙 Y) (y : Y)
    (h : s₀ y ∈ (ofSection F s₁ hs₁).locus) :
    (ofSection F s₀ hs₀).sectionPoint y ∈
      connectedComponent ((ofSection F s₁ hs₁).sectionPoint y) := by
  obtain ⟨y', x, hxcomp, hx⟩ := ((ofSection F s₁ hs₁).mem_locus (s₀ y)).mp h
  have hy' : y' = y := (apply_eq_of_fiberι_eq F hx).symm.trans (apply_section hs₀ y)
  subst y'
  have hfi : F.fiberι y ((ofSection F s₀ hs₀).sectionPoint y) = s₀ y :=
    (ofSection F s₀ hs₀).fiberι_sectionPoint y
  have hxpoint : x = (ofSection F s₀ hs₀).sectionPoint y :=
    (F.fiberι y).isEmbedding.injective (by rw [hfi, ← hx])
  rw [← hxpoint]
  rw [fiberComponent_eq_connectedComponent] at hxcomp
  exact hxcomp

/-- The two tautological sections of the base change of `f` along `Z ×_Y Z ⟶ Y`
select the same fibrewise connected component over a neighbourhood of `y`. -/
theorem exists_nhd_cross_section {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y) (y : Y)
    (hfp : FinitePresentation f) (hflat : Flat f) [IsFiniteLocallyFree g]
    (hreduced : ∀ y' : Y, GeometricallyReduced (f.fiberToSpecResidueField y'))
    (hconnected : GeometricallyConnected (f.fiberToSpecResidueField y))
    {σ : Z ⟶ X} (hk₀ : (pullback.fst g g ≫ σ) ≫ f = pullback.fst g g ≫ g)
    (hk₁ : (pullback.snd g g ≫ σ) ≫ f = pullback.fst g g ≫ g) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ ∀ w : ↥(pullback g g),
      (pullback.fst g g ≫ g) w ∈ V →
        (sectionedPullback f (pullback.fst g g ≫ g) (pullback.fst g g ≫ σ) hk₀).sectionPoint w ∈
            connectedComponent ((sectionedPullback f (pullback.fst g g ≫ g)
              (pullback.snd g g ≫ σ) hk₁).sectionPoint w) ∧
          (sectionedPullback f (pullback.fst g g ≫ g)
              (pullback.snd g g ≫ σ) hk₁).sectionPoint w ∈
            connectedComponent ((sectionedPullback f (pullback.fst g g ≫ g)
              (pullback.fst g g ≫ σ) hk₀).sectionPoint w) := by
  have : IsFinite g :=
    ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation g).mp inferInstance).1
  have : IsFinite (pullback.fst g g ≫ g) := inferInstance
  have hO : IsOpen ((sectionedPullback f (pullback.fst g g ≫ g)
      (pullback.fst g g ≫ σ) hk₀).s ⁻¹'
      (sectionedPullback f (pullback.fst g g ≫ g) (pullback.snd g g ≫ σ) hk₁).locus) :=
    (sectionedPullback_locus_isOpen f (pullback.fst g g ≫ g) (pullback.snd g g ≫ σ)
      hk₁ hfp hflat hreduced).preimage
      (sectionedPullback f (pullback.fst g g ≫ g) (pullback.fst g g ≫ σ) hk₀).s.continuous
  have hfiber : ∀ w : ↥(pullback g g), (pullback.fst g g ≫ g) w = y →
      w ∈ (sectionedPullback f (pullback.fst g g ≫ g) (pullback.fst g g ≫ σ) hk₀).s ⁻¹'
        (sectionedPullback f (pullback.fst g g ≫ g) (pullback.snd g g ≫ σ) hk₁).locus := by
    intro w hwy
    refine mem_sectionedPullback_locus_of_fiber f (pullback.fst g g ≫ g)
      (pullback.snd g g ≫ σ) hk₁ y hconnected _ ?_
    have hsnd := apply_section (F := pullback.snd f (pullback.fst g g ≫ g))
      (s := (sectionedPullback f (pullback.fst g g ≫ g) (pullback.fst g g ≫ σ) hk₀).s)
      (pullback.lift_snd _ _ _) w
    exact (pullback_condition_apply f _ _).trans ((congrArg _ hsnd).trans hwy)
  obtain ⟨V, hVopen, hyV, hVk⟩ := exists_open_neighborhood_preimage_subset
    (pullback.fst g g ≫ g) (pullback.fst g g ≫ g).isClosedMap y _ hO hfiber
  refine ⟨V, hVopen, hyV, fun w hw ↦ ?_⟩
  have hcross := sectionPoint_mem_connectedComponent_of_mem_locus
    (pullback.snd f (pullback.fst g g ≫ g))
    (sectionedPullback f (pullback.fst g g ≫ g) (pullback.fst g g ≫ σ) hk₀).s
    (sectionedPullback f (pullback.fst g g ≫ g) (pullback.snd g g ≫ σ) hk₁).s
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) w (hVk hw)
  refine ⟨hcross, ?_⟩
  rw [connectedComponent_eq_iff_mem.mpr hcross]
  exact mem_connectedComponent

end AlgebraicGeometry.ConnectedComponentSection
