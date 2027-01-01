/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/
ConnectedFibreNeighbourhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.MultisectionDescent
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.BaseChange

/-!
# Neighbourhoods of geometrically connected fibres

Let `f : X ⟶ Y` be flat and of finite presentation with geometrically reduced fibres, let `g : Z ⟶
Y` be finite locally free with a lift `σ : Z ⟶ X`, and let `y : Y` be a point with nonempty fibre in
`Z` and geometrically connected fibre in `X`. Then the fibre of `X` over `y` has a quasi-compact
open neighbourhood in `X` whose nonempty fibres over `Y` are geometrically connected.

The union `X⁰` of the connected components of the fibres of `X ×_Y Z ⟶ Z` that meet the section
given by `σ` is open and locally constructible. Over a neighbourhood of `y` it is invariant under
the equivalence relation of `X ×_Y Z ⟶ X`, hence descends to `X`.

## Main results

* `ConnectedComponentSection.exists_isCompact_opens_geometricallyConnected_fibers`: a geometrically
  connected fibre has a quasi-compact open neighbourhood whose nonempty fibres are geometrically
  connected ([Stacks, Tag 057I]).

## References

* [Stacks Project, Lemma 37.46.1 (Tag 057I)](https://stacks.math.columbia.edu/tag/057I)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Morphisms Topology

universe u

namespace AlgebraicGeometry.ConnectedComponentSection

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y) (σ : Z ⟶ X) (hσ : σ ≫ f = g)

/-- Over a neighbourhood of a point `y` with geometrically connected fibre, the locus of the
sectioned morphism `X ×_Y Z ⟶ Z` is invariant under the equivalence relation of `X ×_Y Z ⟶ X`. -/
private theorem exists_nhd_locus_invariant (y : Y) (hfp : FinitePresentation f) (hflat : Flat f)
    [IsFiniteLocallyFree g] (hreduced : ∀ y, GeometricallyReduced (f.fiberToSpecResidueField y))
    (hconnected : GeometricallyConnected (f.fiberToSpecResidueField y)) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ ∀ r : ↥(pullback (pullback.fst f g) (pullback.fst f g)),
      (pullback.fst f g ≫ f) (pullback.fst (pullback.fst f g) (pullback.fst f g) r) ∈ V →
        (pullback.fst (pullback.fst f g) (pullback.fst f g) r ∈ (sectionedPullback f g σ hσ).locus ↔
          pullback.snd (pullback.fst f g) (pullback.fst f g) r ∈
            (sectionedPullback f g σ hσ).locus) := by
  have hk₀ : (pullback.fst g g ≫ σ) ≫ f = pullback.fst g g ≫ g := by rw [Category.assoc, hσ]
  have hk₁ : (pullback.snd g g ≫ σ) ≫ f = pullback.fst g g ≫ g := by
    rw [Category.assoc, hσ, pullback.condition]
  obtain ⟨V, hV, hyV, hcross⟩ :=
    exists_nhd_cross_section f g y hfp hflat hreduced hconnected hk₀ hk₁
  refine ⟨V, hV, hyV, fun r hr ↦
    locus_compat_of_cross_agree f g σ hσ hk₀ hk₁ V (fun a ha ↦ ?_) r hr⟩
  exact locus_congr_of_cross_component (pullback.snd f (pullback.fst g g ≫ g))
    (sectionedPullback f (pullback.fst g g ≫ g) (pullback.fst g g ≫ σ) hk₀).s
    (sectionedPullback f (pullback.fst g g ≫ g) (pullback.snd g g ≫ σ) hk₁).s
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
    ((pullback.fst g g ≫ g) ⁻¹' V) (fun w hw ↦ (hcross w hw).1)
    (fun w hw ↦ (hcross w hw).2) a ha

/-- An open `U` of `X` whose inverse image in `X ×_Y Z` has the same trace on the fibre over `z` as
the locus of the sectioned morphism `X ×_Y Z ⟶ Z` has geometrically connected fibre over `g z`. -/
private theorem geometricallyConnected_fiber_of_preimage_eq_locus (U : X.Opens) (z : Z)
    (hU : ∀ w : ↥(pullback f g), pullback.snd f g w = z →
      (pullback.fst f g w ∈ U ↔ w ∈ (sectionedPullback f g σ hσ).locus)) :
    GeometricallyConnected ((U.ι ≫ f).fiberToSpecResidueField (g z)) := by
  let D := sectionedPullback f g σ hσ
  have hs : D.s z ∈ D.locus := (D.mem_locus _).mpr
    ⟨z, D.sectionPoint z, D.sectionPoint_mem_fiberComponent z, D.fiberι_sectionPoint z⟩
  have hsz : pullback.snd f g (D.s z) = z := congrArg (fun m : Z ⟶ Z ↦ m z) D.section_fac
  exact geometricallyConnected_of_pullback_fiber (isPullback_preimage_ι_comp_snd f g U) z
    (sectioned_open_fiber_geometricallyConnected D (pullback.fst f g ⁻¹ᵁ U) z
      (Set.ext fun w ↦ hU _ (Scheme.Hom.apply_fiberι (pullback.snd f g) z w)) ((hU _ hsz).2 hs))

/-- Over an affine open of `Y`, the locus of the sectioned morphism `X ×_Y Z ⟶ Z` is
quasi-compact. -/
private theorem isCompact_locus_inter_preimage [LocallyOfFinitePresentation f] [QuasiCompact f]
    [QuasiSeparated f] [IsFinite g] (V : Y.Opens) (hV : IsAffineOpen V) :
    IsCompact ((sectionedPullback f g σ hσ).locus ∩ (pullback.fst f g ≫ f) ⁻¹' (V : Set Y)) :=
  isCompact_inter_compact_open_of_isLocallyConstructible _ _
    (ConnectedAlongSection.isLocallyConstructible_locus _)
    (V.2.preimage (pullback.fst f g ≫ f).continuous)
    (QuasiCompact.isCompact_preimage _ V.2 hV.isCompact)
    ((isQuasiSeparated_iff_quasiSeparatedSpace _
      (V.2.preimage (pullback.fst f g ≫ f).continuous)).mp
        ((pullback.fst f g ≫ f).isQuasiSeparated_preimage hV.isQuasiSeparated))

/-- The locus of the sectioned morphism `X ×_Y Z ⟶ Z` over an open `V` is the inverse image of its
image in `X`, which is a quasi-compact open, provided that `V` is affine and that over `V` the locus
is invariant under the equivalence relation of `X ×_Y Z ⟶ X`. -/
private theorem exists_isCompact_opens_preimage_eq_locus (hfp : FinitePresentation f)
    (hflat : Flat f) (hflf : IsFiniteLocallyFree g)
    (hreduced : ∀ y' : Y, GeometricallyReduced (f.fiberToSpecResidueField y')) {V : Y.Opens}
    (hV : IsAffineOpen V)
    (hinv : ∀ r : ↥(pullback (pullback.fst f g) (pullback.fst f g)),
      (pullback.fst f g ≫ f) (pullback.fst (pullback.fst f g) (pullback.fst f g) r) ∈ V →
        (pullback.fst (pullback.fst f g) (pullback.fst f g) r ∈ (sectionedPullback f g σ hσ).locus ↔
          pullback.snd (pullback.fst f g) (pullback.fst f g) r ∈
            (sectionedPullback f g σ hσ).locus)) :
    ∃ U : X.Opens, IsCompact (U : Set X) ∧
      (∀ x ∈ U, ∃ w, (pullback.fst f g ≫ f) w ∈ V ∧ pullback.fst f g w = x) ∧
      ∀ w, pullback.fst f g w ∈ U ↔
        w ∈ (sectionedPullback f g σ hσ).locus ∧ (pullback.fst f g ≫ f) w ∈ V := by
  have := hfp.locallyOfFinitePresentation
  have := hfp.quasiCompact
  have := hfp.quasiSeparated
  have := ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation g).mp hflf).1
  let p := pullback.fst f g
  let A : Set ↥(pullback f g) := (sectionedPullback f g σ hσ).locus ∩ (p ≫ f) ⁻¹' (V : Set Y)
  have : IsFiniteLocallyFree p := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (@IsFiniteLocallyFree : MorphismProperty Scheme.{u})) (IsPullback.of_hasPullback f g).flip
    hflf
  have hA (r : ↥(pullback p p)) : pullback.fst p p r ∈ A ↔ pullback.snd p p r ∈ A := by
    have heq : (p ≫ f) (pullback.fst p p r) = (p ≫ f) (pullback.snd p p r) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition_assoc]
    simp only [A, Set.mem_inter_iff, Set.mem_preimage, ← heq]
    exact and_congr_left fun h ↦ hinv r h
  obtain ⟨hUo, hUc, hpre⟩ := compact_open_image_of_pullback_compatible_open p A
    (finiteLocallyFree_isOpenMap_and_isClosedMap p).1
    ((sectionedPullback_locus_isOpen f g σ hσ hfp hflat hreduced).inter
      (V.2.preimage (p ≫ f).continuous)) (isCompact_locus_inter_preimage f g σ hσ V hV) hA
  exact ⟨⟨p '' A, hUo⟩, hUc, fun _ ⟨w, hw, hwx⟩ ↦ ⟨w, hw.2, hwx⟩, Set.ext_iff.mp hpre⟩

include hσ in
/-- **Tag 057I**: a geometrically connected fibre in a flat, finitely presented family with
geometrically reduced fibres and a nonempty finite locally free multisection has a quasi-compact
open neighbourhood in the source whose nonempty fibres are geometrically connected. -/
@[stacks 057I]
theorem exists_isCompact_opens_geometricallyConnected_fibers (y : Y)
    (hfp : FinitePresentation f) (hflat : Flat f) (hflf : IsFiniteLocallyFree g)
    (hZy : Nonempty (g.fiber y))
    (hreduced : ∀ y' : Y, GeometricallyReduced (f.fiberToSpecResidueField y'))
    (hconnected : GeometricallyConnected (f.fiberToSpecResidueField y)) :
    ∃ U : X.Opens, IsCompact (U : Set X) ∧ (f.fiberι y ⁻¹ᵁ U = ⊤ ∧
      ∀ y' : Y, Nonempty ((U.ι ≫ f).fiber y') →
        GeometricallyConnected ((U.ι ≫ f).fiberToSpecResidueField y')) := by
  obtain ⟨V, hV, hyV, hinv⟩ :=
    exists_nhd_locus_invariant f g σ hσ y hfp hflat hreduced hconnected
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hyV₀, hV₀V⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hyV hV
  obtain ⟨U, hUc, hUV, hU⟩ := exists_isCompact_opens_preimage_eq_locus f g σ hσ hfp hflat hflf
    hreduced hV₀ fun r hr ↦ hinv r (hV₀V hr)
  have hcond (w : ↥(pullback f g)) :
      (pullback.fst f g ≫ f) w = g (pullback.snd f g w) := by
    rw [pullback.condition, Scheme.Hom.comp_apply]
  refine ⟨U, hUc, ?_, ?_⟩
  · ext x
    refine iff_of_true ?_ trivial
    obtain ⟨z⟩ := hZy
    have hx := Scheme.Hom.apply_fiberι f y x
    obtain ⟨e, he, -⟩ := Scheme.Pullback.exists_preimage_pullback (f.fiberι y x) (g.fiberι y z)
      (hx.trans (Scheme.Hom.apply_fiberι g y z).symm)
    have hey : (pullback.fst f g ≫ f) e = y := by rw [Scheme.Hom.comp_apply, he, hx]
    change f.fiberι y x ∈ U
    exact he ▸ (hU e).2 ⟨mem_sectionedPullback_locus_of_fiber f g σ hσ y hconnected e hey,
      hey.symm ▸ hyV₀⟩
  · rintro y' ⟨v⟩
    obtain ⟨e, heV, he⟩ := hUV _ ((U.ι ≫ f).fiberι y' v).2
    have hy' : g (pullback.snd f g e) = y' := by
      rw [← hcond, Scheme.Hom.comp_apply, he]
      exact Scheme.Hom.apply_fiberι (U.ι ≫ f) y' v
    subst hy'
    refine geometricallyConnected_fiber_of_preimage_eq_locus f g σ hσ _ _ fun w hw ↦
      (hU w).trans (and_iff_left ?_)
    rw [hcond, hw, ← hcond]
    exact heV

end AlgebraicGeometry.ConnectedComponentSection
