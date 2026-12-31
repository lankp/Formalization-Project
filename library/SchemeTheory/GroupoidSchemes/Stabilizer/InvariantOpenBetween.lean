/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/InvariantOpenBetween.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Stabilizer.ConstructingInvariantOpens
public import SchemeTheory.GroupoidSchemes.Stabilizer.InvariantOpen
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageValuativeDiagram

/-!
# An invariant open inside a quasi-compact open

Let `(U, R, s, t, c)` be a groupoid scheme with `s` and `t` quasi-compact and flat, and let
`W ⊆ U` be a quasi-compact open. Then `W` lies in an invariant open `V` which is contained in a
quasi-compact open `W'`.

## Main results

* `AlgebraicGeometry.exists_specializes_of_mem_closure_range` and
  `AlgebraicGeometry.exists_specializes_mem_of_mem_closure_image` : a point in the closure of
  the range of a quasi-compact morphism, respectively of the image of a closed subset under one,
  is a specialization of a point of that range, respectively of the image of a point of that
  closed subset.
* `AlgebraicGeometry.GroupoidScheme.isInvariantSet_closure_target_image_source_preimage` : the
  closure of the saturation of a closed set is invariant, when the source map is flat and the
  target map quasi-compact.
* `AlgebraicGeometry.GroupoidScheme.exists_isInvariantOpen_isCompact_between`: an invariant open
  `V` and a quasi-compact open `W'` with `W ⊆ V ⊆ W'`.

## References

* [Stacks Project, Tag 0APB](https://stacks.math.columbia.edu/tag/0APB)
* [Stacks Project, Tag 0APA](https://stacks.math.columbia.edu/tag/0APA)
* [Stacks Project, Tag 03LO](https://stacks.math.columbia.edu/tag/03LO)
* [Stacks Project, Tag 02JQ](https://stacks.math.columbia.edu/tag/02JQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- A point in the closure of the range of a quasi-compact morphism of schemes is a
specialization of a point of the range. -/
theorem exists_specializes_of_mem_closure_range {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] {ξ : Y} (hξ : ξ ∈ closure (Set.range (fun x ↦ f.base x))) :
    ∃ x : X, f.base x ⤳ ξ := by
  rw [← Scheme.Hom.support_ker f, ← Scheme.IdealSheafData.range_subschemeι] at hξ
  obtain ⟨z, hz⟩ := hξ
  obtain ⟨x, hx⟩ := exists_specializes_of_image_point f z
  exact ⟨x, hz ▸ hx⟩

/-- A point in the closure of the image of a closed subset under a quasi-compact morphism of
schemes is a specialization of the image of a point of that closed subset. -/
theorem exists_specializes_mem_of_mem_closure_image {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] {C : Set X} (hC : IsClosed C) {ξ : Y}
    (hξ : ξ ∈ closure (f.base '' C)) :
    ∃ x : X, x ∈ C ∧ f.base x ⤳ ξ := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨C, hC⟩ : Closeds X)
  have hI : Set.range I.subschemeι = C :=
    I.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  obtain ⟨z, hz⟩ := exists_specializes_of_mem_closure_range (I.subschemeι ≫ f)
    (by simpa only [Scheme.Hom.comp_apply, Set.range_comp', hI] using hξ)
  exact ⟨I.subschemeι z, hI ▸ Set.mem_range_self z, by rwa [← Scheme.Hom.comp_apply]⟩

namespace GroupoidScheme

variable {S : Scheme.{u}} (G : DCAG.Groupoids.GroupoidScheme S)

/-- The closure of the saturation of a closed subset of the object scheme is invariant, provided
the source map is flat and the target map quasi-compact. -/
theorem isInvariantSet_closure_target_image_source_preimage
    [Flat G.source.left] [QuasiCompact G.target.left] {Z : Set G.objects.left}
    (hZ : IsClosed Z) :
    IsInvariantSet G (closure (G.target.left.base '' (G.source.left.base ⁻¹' Z))) := by
  have hTinv := isInvariantSet_target_image_source_preimage G Z
  intro r hr
  obtain ⟨a, haC, hspec⟩ :=
    exists_specializes_mem_of_mem_closure_image G.target.left
      (hZ.preimage G.source.left.continuous) hr
  obtain ⟨r', hr'r, hr'a⟩ := Flat.generalizingMap G.source.left hspec
  have hmem : G.target.left.base r' ∈
      G.target.left.base '' (G.source.left.base ⁻¹' Z) :=
    hTinv r' (by rw [hr'a]; exact ⟨a, haC, rfl⟩)
  exact closure_mono (Set.singleton_subset_iff.mpr hmem)
    (specializes_iff_mem_closure.mp (hr'r.map G.target.left.continuous))

/-- An invariant set which is stable under generalization and disjoint from a closed set is
disjoint from the closure of the saturation of that closed set. -/
private theorem disjoint_closure_target_image_source_preimage [QuasiCompact G.target.left]
    {E Z : Set G.objects.left} (hE : IsInvariantSet G E) (hgen : StableUnderGeneralization E)
    (hZ : IsClosed Z) (hEZ : Disjoint E Z) :
    Disjoint E (closure (G.target.left.base '' (G.source.left.base ⁻¹' Z))) := by
  refine Set.disjoint_left.2 fun x hxE hx ↦ ?_
  obtain ⟨a, haZ, hspec⟩ := exists_specializes_mem_of_mem_closure_image G.target.left
    (hZ.preimage G.source.left.continuous) hx
  exact Set.disjoint_left.1 hEZ ((Set.ext_iff.1 (source_preimage_eq_target_preimage G hE) a).2
    (hgen hspec hxE)) haZ

/-- Let `(U, R, s, t, c)` be a groupoid scheme with `s` and `t` quasi-compact and flat, and let
`W ⊆ U` be a quasi-compact open. Then there is an invariant open `V` and a quasi-compact open `W'`
with `W ⊆ V ⊆ W' ⊆ U`. -/
@[stacks 0APB]
theorem exists_isInvariantOpen_isCompact_between
    [QuasiCompact G.source.left] [Flat G.source.left]
    [QuasiCompact G.target.left] [Flat G.target.left]
    (W : G.objects.left.Opens) (hW : IsCompact (W : Set G.objects.left)) :
    ∃ V W' : G.objects.left.Opens,
      IsInvariantOpen G V ∧ IsCompact (W' : Set G.objects.left) ∧
        (W : Set G.objects.left) ⊆ (V : Set G.objects.left) ∧
        (V : Set G.objects.left) ⊆ (W' : Set G.objects.left) := by
  have hgen := (Flat.generalizingMap G.target.left).stableUnderGeneralization_image
    (W.2.stableUnderGeneralization.preimage G.source.left.continuous)
  obtain ⟨_, ⟨i⟩, V, hV, hEV⟩ := target_image_source_preimage_eq_iInter_compact_open G W hW
  have hdisj := disjoint_closure_target_image_source_preimage G
    (isInvariantSet_target_image_source_preimage G _) hgen (hV i).1.isClosed_compl
    (Set.disjoint_compl_right_iff_subset.2 (hEV.le.trans (Set.iInter_subset V i)))
  exact ⟨⟨_, isClosed_closure.isOpen_compl⟩, ⟨V i, (hV i).1⟩,
    isInvariantSet_compl G (isInvariantSet_closure_target_image_source_preimage G
      (hV i).1.isClosed_compl), (hV i).2,
    fun x hx ↦ Set.disjoint_left.1 hdisj (subset_target_image_source_preimage G _ hx),
    Set.compl_subset_comm.1 ((subset_target_image_source_preimage G _).trans subset_closure)⟩

end GroupoidScheme

end AlgebraicGeometry

end
