/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFree/NowhereDense.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Preliminaries.Topology.NowhereDense.Local
public import Preliminaries.Topology.NowhereDense.OpenMap
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteCover

/-!
# Images of nowhere dense sets under finite morphisms

* `DCAG.Morphisms.isNowhereDense_image_of_isFinite`: the image of a closed nowhere dense set under a
  finite morphism is nowhere dense.

## References

* [Stacks Project, Tag 03HX](https://stacks.math.columbia.edu/tag/03HX)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Morphisms

/-- A nonempty open set contains a nonempty open set that, for each of finitely many closed sets,
either lies in it or misses it. -/
private theorem exists_isOpen_forall_subset_or_disjoint {X ι : Type*} [TopologicalSpace X]
    {R : ι → Set X} (hR : ∀ j, IsClosed (R j)) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (t : Finset ι) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∀ j ∈ t, V ⊆ R j ∨ Disjoint V (R j) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨U, subset_rfl, hU, hne, by simp⟩
  | @insert j t hj ih =>
    obtain ⟨V, hVs, hVo, hVn, hV⟩ := ih
    by_cases hVR : V ⊆ R j
    · exact ⟨V, hVs, hVo, hVn, Finset.forall_mem_insert _ _ _ |>.2 ⟨.inl hVR, hV⟩⟩
    · exact ⟨V \ R j, Set.sdiff_subset.trans hVs, hVo.sdiff (hR j), Set.sdiff_nonempty.2 hVR,
        Finset.forall_mem_insert _ _ _ |>.2 ⟨.inr Set.disjoint_sdiff_left, fun k hk ↦
          (hV k hk).imp Set.sdiff_subset.trans (.mono_left Set.sdiff_subset)⟩⟩

/-- Let `s j` be finitely many sections of `f : Y → X` with closed images that cover `Y`, and `V` an
open set of `X`. If the locus where the `i`-th section meets the image of the `j`-th one contains
`V` or misses it, for each `j`, then the image of `V` under the `i`-th section is open. -/
private theorem isOpen_image_section {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {f : Y → X} (hf : Continuous f) {n : ℕ} {s : Fin n → X → Y} (hfs : ∀ i x, f (s i x) = x)
    (hs_closed : ∀ i, IsClosed (Set.range (s i))) (hs_cover : ∀ y, ∃ i x, s i x = y)
    {V : Set X} (hV : IsOpen V) (i : Fin n)
    (h : ∀ j, V ⊆ s i ⁻¹' Set.range (s j) ∨ Disjoint V (s i ⁻¹' Set.range (s j))) :
    IsOpen (s i '' V) := by
  have hsection {j k : Fin n} {x z : X} (hz : s j z = s k x) : z = x := by
    simpa only [hfs] using congrArg f hz
  have hW : s i '' V = f ⁻¹' V \
      ⋃ j : {j : Fin n // ¬ V ⊆ s i ⁻¹' Set.range (s j)}, Set.range (s j.1) := by
    ext y
    constructor
    · rintro ⟨x, hxV, rfl⟩
      refine ⟨by simpa [hfs] using hxV, fun hyC ↦ ?_⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hyC
      exact Set.disjoint_left.mp ((h j.1).resolve_left j.2) hxV hj
    · rintro ⟨hyV, hyC⟩
      obtain ⟨j, x, rfl⟩ := hs_cover y
      have hxV : x ∈ V := by simpa [hfs] using hyV
      have hj : V ⊆ s i ⁻¹' Set.range (s j) := by
        by_contra hj
        exact hyC (Set.mem_iUnion.2 ⟨⟨j, hj⟩, x, rfl⟩)
      obtain ⟨z, hz⟩ := hj hxV
      exact ⟨x, hxV, by rw [← hz, hsection hz]⟩
  exact hW ▸ (hV.preimage hf).sdiff (isClosed_iUnion_of_finite fun j ↦ hs_closed j.1)

/-- Let `f : Y → X` be continuous with finitely many continuous sections whose images are closed and
cover `Y`. The image of a closed nowhere dense set is nowhere dense. -/
private theorem isNowhereDense_image_of_closed_sections
    {Y X : Type u} [TopologicalSpace Y] [TopologicalSpace X]
    (f : Y → X) (hf : Continuous f) {n : ℕ} (s : Fin n → X → Y)
    (hs_cont : ∀ i, Continuous (s i)) (hfs : ∀ i x, f (s i x) = x)
    (hs_closed : ∀ i, IsClosed (Set.range (s i)))
    (hs_cover : ∀ y, ∃ i x, s i x = y)
    {T : Set Y} (hT_closed : IsClosed T) (hT : IsNowhereDense T) :
    IsNowhereDense (f '' T) := by
  have himage : f '' T = ⋃ i ∈ Finset.univ, s i ⁻¹' T := by
    ext x
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_preimage]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨s i x, hi, hfs i x⟩⟩
    rintro ⟨y, hyT, rfl⟩
    obtain ⟨i, z, rfl⟩ := hs_cover y
    exact ⟨i, by rwa [hfs]⟩
  rw [himage]
  refine IsNowhereDense.biUnion fun i _ ↦ ?_
  rw [(hT_closed.preimage (hs_cont i)).isNowhereDense_iff]
  by_contra hne
  obtain ⟨V, hVs, hVo, ⟨x, hx⟩, hV⟩ := exists_isOpen_forall_subset_or_disjoint
    (R := fun j ↦ s i ⁻¹' Set.range (s j)) (fun j ↦ (hs_closed j).preimage (hs_cont i))
    isOpen_interior (Set.nonempty_iff_ne_empty.mpr hne) Finset.univ
  have hW : s i '' V ⊆ interior (closure T) := interior_maximal
    ((Set.image_subset_iff.2 (hVs.trans interior_subset)).trans subset_closure)
    (isOpen_image_section hf hfs hs_closed hs_cover hVo i fun j ↦ hV j (Finset.mem_univ j))
  rw [show interior (closure T) = ∅ from hT] at hW
  exact hW ⟨x, hx, rfl⟩

/-- The statement of `isNowhereDense_image_of_isFinite` for an affine target. -/
private theorem isNowhereDense_image_of_isFinite_of_isAffine
    {Y X : Scheme.{u}} (f : Y ⟶ X) [IsFinite f] [IsAffine X]
    {T : Set Y} (hT_closed : IsClosed T) (hT : IsNowhereDense T) :
    IsNowhereDense (f.base '' T) := by
  classical
  obtain ⟨X', g, hg_surjective, hg_flf, _, ha_flf, Z', p, i,
      hi_closed, hip, hp_flf, m, s, hs, hs_cover⟩ :=
    exists_finiteLocallyFree_cover_closedImmersion f
  set a := pullback.fst f g with ha
  set b := pullback.snd f g with hb
  obtain ⟨hT'_closed, hT'⟩ :=
    isClosedNowhereDense_preimage_of_isOpenMap a.base a.continuous
      (IsFiniteLocallyFree.isOpenMap a) T hT_closed hT
  have : IsFinite p := IsFiniteLocallyFree.isFinite p
  have hsections_base (j : Fin m) (x : X') : p.base ((s j).base x) = x := by
    simpa using congrArg (fun q : X' ⟶ X' ↦ q.base x) (hs j).2
  have hsections_closed (j : Fin m) : IsClosed (Set.range (s j).base) := by
    have : IsClosedImmersion (s j) := (hs j).1
    exact (s j).isClosedEmbedding.isClosed_range
  have hTiImage : IsNowhereDense (p.base '' (i.base '' (a.base ⁻¹' T))) :=
    isNowhereDense_image_of_closed_sections p.base p.continuous
      (fun j ↦ (s j).base) (fun j ↦ (s j).continuous) hsections_base hsections_closed hs_cover
      (i.isClosedEmbedding.isClosedMap _ hT'_closed)
      (i.isClosedEmbedding.isInducing.isNowhereDense_image hT')
  have hImageEq : p.base '' (i.base '' (a.base ⁻¹' T)) = g.base ⁻¹' (f.base '' T) := by
    calc p.base '' (i.base '' (a.base ⁻¹' T)) = (i ≫ p).base '' (a.base ⁻¹' T) := by
          rw [← Set.image_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base]
      _ = b.base '' (a.base ⁻¹' T) := by rw [hip]
      _ = g.base ⁻¹' (f.base '' T) :=
          Scheme.image_preimage_eq_of_isPullback (IsPullback.of_hasPullback f g) T
  exact ((isClosedNowhereDense_preimage_iff_of_surjective_isOpenMap g.base g.continuous
    (IsFiniteLocallyFree.isOpenMap g) hg_surjective.surj (f.base '' T)).mpr
      ⟨(f.isClosedMap _ hT_closed).preimage g.continuous, hImageEq ▸ hTiImage⟩).2

/-- **Stacks 03HX.** The image of a closed nowhere dense set under a finite morphism of schemes is
nowhere dense. -/
@[stacks 03HX "nowhere denseness of the image"]
theorem isNowhereDense_image_of_isFinite {Y X : Scheme.{u}} (f : Y ⟶ X) [IsFinite f]
    {T : Set Y} (hT_closed : IsClosed T) (hT : IsNowhereDense T) :
    IsNowhereDense (f.base '' T) := by
  classical
  refine isNowhereDense_of_forall_preimage_val
    (fun i : X.affineCover.I₀ ↦ Set.range (X.affineCover.f i).base)
    (fun i ↦ (X.affineCover.f i).isOpenEmbedding.isOpen_range) X.affineCover.iUnion_range
    (f.base '' T) fun i ↦ ?_
  set g := X.affineCover.f i with hg
  set a := pullback.fst f g with ha
  set b := pullback.snd f g with hb
  obtain ⟨hT'_closed, hT'⟩ :=
    isClosedNowhereDense_preimage_of_isOpenMap a.base a.continuous
      a.isOpenEmbedding.isOpenMap T hT_closed hT
  have hEq : b.base '' (a.base ⁻¹' T) = g.base ⁻¹' (f.base '' T) :=
    Scheme.image_preimage_eq_of_isPullback (IsPullback.of_hasPullback f g) T
  have hLocalImage : IsNowhereDense (g.base ⁻¹' (f.base '' T)) := by
    rw [← hEq]; exact isNowhereDense_image_of_isFinite_of_isAffine b hT'_closed hT'
  set e : X.affineCover.X i ≃ₜ Set.range g.base :=
    g.isOpenEmbedding.isEmbedding.toHomeomorph with he
  have heq : e '' (g.base ⁻¹' (f.base '' T)) =
      (Subtype.val : Set.range g.base → X) ⁻¹' (f.base '' T) := by
    ext z
    refine ⟨?_, fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · have hval : g.base (e.symm z) = z.1 := congrArg Subtype.val (e.apply_symm_apply z)
      change g.base (e.symm z) ∈ f.base '' T
      rw [hval]
      exact hz
  rw [← heq]
  exact e.isInducing.isNowhereDense_image hLocalImage

add_to_stacks 03HX "closedness of the image" AlgebraicGeometry.Scheme.Hom.isClosedMap

end DCAG.Morphisms

end
