/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/InvariantAffineOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.Divisors.Norm.NonvanishingLocus
public import SchemeTheory.GroupoidSchemes.Stabilizer.ConstructingInvariantOpens
public import SchemeTheory.PropertiesOfSchemes.FiniteSetInBasicOpen

/-!
# Invariant affine opens of a finite flat groupoid scheme

Let `(U, R, s, t, c)` be a groupoid scheme whose source and target maps are finite locally free,
and let `u` be a point of `U` whose equivalence class `t(s⁻¹({u}))` lies in an affine open of
`U`. Then `u` has an `R`-invariant affine open neighborhood.

## Main results

* `AlgebraicGeometry.GroupoidScheme.exists_isInvariantOpen_isAffineOpen_mem`: this statement.

## References

* [Stacks Project, Tag 03JE](https://stacks.math.columbia.edu/tag/03JE)
* [Stacks Project, Tag 00DS](https://stacks.math.columbia.edu/tag/00DS)
* [Stacks Project, Tag 02KB](https://stacks.math.columbia.edu/tag/02KB)
* [Stacks Project, Tag 03BC](https://stacks.math.columbia.edu/tag/03BC)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open DCAG.Groupoids DCAG.Morphisms

universe u

namespace AlgebraicGeometry.GroupoidScheme

variable {S : Scheme.{u}} (G : GroupoidScheme S)

/-- A point lies in the saturation `t(s⁻¹(A))` of a subset `A` exactly when it is related to a
point of `A` by the equivalence relation that `s` and `t` induce. -/
private theorem mem_target_image_source_preimage_iff (A : Set G.objects.left)
    (x : G.objects.left) :
    x ∈ G.target.left.base '' (G.source.left.base ⁻¹' A) ↔
      ∃ y ∈ A, Function.SourceTargetRel G.source.left.base G.target.left.base x y :=
  ⟨fun ⟨r, hr, h⟩ ↦ ⟨_, hr, r, h, rfl⟩, fun ⟨_, hy, r, h, h'⟩ ↦
    ⟨r, (congrArg (· ∈ A) h').mpr hy, h⟩⟩

/-- If the whole equivalence class of `u` lies in `W`, then no point of that class is related to
a point outside `W`: that is, the class avoids the saturation of the complement of `W`. -/
private theorem notMem_saturation_compl_of_subset {W : Set G.objects.left}
    (u : G.objects.left)
    (hTW : G.target.left.base '' (G.source.left.base ⁻¹' {u}) ⊆ W)
    {x : G.objects.left}
    (hx : x ∈ G.target.left.base '' (G.source.left.base ⁻¹' {u})) :
    x ∉ G.target.left.base '' (G.source.left.base ⁻¹' Wᶜ) := by
  obtain ⟨_, rfl, hrel⟩ := (mem_target_image_source_preimage_iff G _ _).1 hx
  intro hx'
  obtain ⟨z, hz, hrel'⟩ := (mem_target_image_source_preimage_iff G _ _).1 hx'
  exact hz (hTW ((mem_target_image_source_preimage_iff G _ _).2 ⟨_, rfl,
    (equivalence_sourceTargetRel G).trans ((equivalence_sourceTargetRel G).symm hrel') hrel⟩))

/-- An arrow whose source avoids the saturation of the complement of `W` has its target in `W`:
otherwise the inverse arrow would put the source into that saturation. -/
private theorem target_mem_of_source_notMem_saturation_compl {W : Set G.objects.left}
    {r : G.arrows.left}
    (hr : G.source.left.base r ∉ G.target.left.base '' (G.source.left.base ⁻¹' Wᶜ)) :
    G.target.left.base r ∈ W := by
  by_contra hc
  exact hr ((Set.ext_iff.1 (source_preimage_eq_target_preimage G
    (isInvariantSet_target_image_source_preimage G Wᶜ)) r).2
      (subset_target_image_source_preimage G Wᶜ hc))

/-- A subset cut out by a condition on the targets of all the arrows with a given source is
invariant: the arrows with source `t(r)` have the same targets as the arrows with source `s(r)`,
because `s(r)` and `t(r)` are equivalent. -/
private theorem isInvariantSet_of_forall_target_mem {B E : Set G.objects.left}
    (hE : ∀ w, w ∈ E ↔ ∀ r, G.source.left.base r = w → G.target.left.base r ∈ B) :
    IsInvariantSet G E := by
  intro r hr
  rw [hE] at hr ⊢
  intro r' hr'
  obtain ⟨r'', hr''t, hr''s⟩ :=
    (equivalence_sourceTargetRel G).trans
      (show Function.SourceTargetRel G.source.left.base G.target.left.base
          (G.target.left.base r') (G.target.left.base r) from ⟨r', rfl, hr'⟩)
      (sourceTargetRel_target_source G r)
  rw [← hr''t]
  exact hr _ hr''s

/-- A finite equivalence class in an affine open `W` lies in a basic open `D(f)` of `W` such that
every arrow with source in `D(f)` has target in `W`. -/
private theorem exists_basicOpen_source_preimage_le
    [IsFinite G.source.left] [IsFinite G.target.left] {W : G.objects.left.Opens}
    (hW : IsAffineOpen W) (u : G.objects.left)
    (hu : G.target.left.base '' (G.source.left.base ⁻¹' {u}) ⊆ (W : Set G.objects.left)) :
    ∃ f : Γ(G.objects.left, W),
      G.target.left.base '' (G.source.left.base ⁻¹' {u}) ⊆ (G.objects.left.basicOpen f : Set _) ∧
        G.source.left ⁻¹ᵁ G.objects.left.basicOpen f ≤ G.target.left ⁻¹ᵁ W := by
  have hclosed : IsClosed (G.target.left.base ''
      (G.source.left.base ⁻¹' (W : Set G.objects.left)ᶜ)) :=
    G.target.left.isClosedMap _ (W.2.isClosed_compl.preimage G.source.left.continuous)
  obtain ⟨f, hf, hfW⟩ := hW.exists_basicOpen_subset_of_finite
    ((G.source.left.finite_preimage_singleton u).image _) hu ⟨_, hclosed.isOpen_compl⟩
    fun x hx ↦ notMem_saturation_compl_of_subset G u hu hx
  exact ⟨f, hf, fun r hr ↦ target_mem_of_source_notMem_saturation_compl G (hfW hr)⟩

/-- The points all of whose arrows end in `D(f)` form a basic open of `D(f)`, given by the norm
along the source of the pullback of `f` along the target. -/
private theorem exists_mem_basicOpen_iff_forall_target_mem [IsFiniteLocallyFree G.source.left]
    {W : G.objects.left.Opens} (hW : IsAffineOpen W) (f : Γ(G.objects.left, W))
    (hle : G.source.left ⁻¹ᵁ G.objects.left.basicOpen f ≤ G.target.left ⁻¹ᵁ W) :
    ∃ n : Γ(G.objects.left, G.objects.left.basicOpen f), ∀ w, w ∈ G.objects.left.basicOpen n ↔
      ∀ r, G.source.left.base r = w → G.target.left.base r ∈ G.objects.left.basicOpen f := by
  have : IsFinite G.source.left :=
    ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mp inferInstance).1
  let V := G.objects.left.basicOpen f
  let a : Γ(G.arrows.left, G.source.left ⁻¹ᵁ V) := G.target.left.appLE W _ hle f
  have ha : G.arrows.left.basicOpen a = (G.source.left ⁻¹ᵁ V) ⊓ G.target.left ⁻¹ᵁ V :=
    Scheme.basicOpen_appLE _ _ _ hle f
  let : Algebra Γ(G.objects.left, V) Γ(G.arrows.left, G.source.left ⁻¹ᵁ V) :=
    (G.source.left.app V).hom.toAlgebra
  obtain ⟨hfin, hproj⟩ :=
    finite_projective_app_of_isFiniteLocallyFree G.source.left (hW.basicOpen f)
  have : Module.Finite Γ(G.objects.left, V) Γ(G.arrows.left, G.source.left ⁻¹ᵁ V) := hfin
  have : Module.Projective Γ(G.objects.left, V) Γ(G.arrows.left, G.source.left ⁻¹ᵁ V) := hproj
  have hn (v : G.objects.left) (hv : v ∈ V) := mem_basicOpen_projectiveNorm_iff G.source.left
    (hW.basicOpen f) (IsAffineHom.isAffine_preimage _ (hW.basicOpen f)) hfin hproj a hv
  refine ⟨Algebra.projectiveNorm Γ(G.objects.left, V) a, fun w ↦ ⟨fun hw r hr ↦ ?_, fun hw ↦ ?_⟩⟩
  · exact (ha.le ((hn w (G.objects.left.basicOpen_le _ hw)).1 hw r hr)).2
  · obtain ⟨r, hr, hrw⟩ := subset_target_image_source_preimage G {w} rfl
    have hwV : w ∈ V := hrw ▸ hw r hr
    exact (hn w hwV).2 fun p hp ↦ ha.ge ⟨show G.source.left.base p ∈ V from hp ▸ hwV, hw p hp⟩

/-- **Stacks Project, Tag 03JE.** Let `(U, R, s, t, c)` be a groupoid scheme with `s` and `t`
finite locally free, and let `u` be a point of `U` whose equivalence class `t(s⁻¹({u}))` is
contained in an affine open of `U`. Then `u` has an `R`-invariant affine open neighborhood in
`U`. -/
@[stacks 03JE, sga "1 V 1.8" "orbit⊂affine⇒inv affine"]
theorem exists_isInvariantOpen_isAffineOpen_mem
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    (u : G.objects.left)
    (hu : ∃ W : G.objects.left.Opens, IsAffineOpen W ∧
      G.target.left.base '' (G.source.left.base ⁻¹' {u}) ⊆ (W : Set G.objects.left)) :
    ∃ V : G.objects.left.Opens, IsInvariantOpen G V ∧ IsAffineOpen V ∧ u ∈ V := by
  obtain ⟨W, hW, hTW⟩ := hu
  have : IsFinite G.source.left :=
    ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mp inferInstance).1
  have : IsFinite G.target.left :=
    ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mp inferInstance).1
  obtain ⟨f, hf, hle⟩ := exists_basicOpen_source_preimage_le G hW u hTW
  obtain ⟨n, hn⟩ := exists_mem_basicOpen_iff_forall_target_mem G hW f hle
  exact ⟨G.objects.left.basicOpen n, isInvariantSet_of_forall_target_mem G hn,
    (hW.basicOpen f).basicOpen n, (hn u).2 fun r hr ↦ hf ⟨r, hr, rfl⟩⟩

end AlgebraicGeometry.GroupoidScheme

end
