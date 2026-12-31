/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiMainTheoremFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RelativeDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Chow.IntegralClosedSubspaceMaps
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CompactRange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IntegralSchemeCoverGraphSplitting

/-!
# Quasi-compact open subspaces of a closed subspace

## Main results

* `exists_isOpenSubspace_preimage_eq_range`: a quasi-compact open subspace of a closed subspace `Z`
  of `X` is the intersection of `Z` with a quasi-compact open subspace of `X`.
-/

public section

open CategoryTheory Topology

universe u

/-- Let `g : P → Q` be a closed embedding and let each point of `Q` have a basis of compact open
neighbourhoods.  A compact open subset of `P` is the inverse image of a compact open subset of `Q`.
-/
private theorem Topology.IsClosedEmbedding.exists_isOpen_isCompact_preimage_eq {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] {g : P → Q} (hg : IsClosedEmbedding g)
    (hbasis : ∀ q : Q, (𝓝 q).HasBasis (fun W : Set Q ↦ IsOpen W ∧ IsCompact W ∧ q ∈ W) id)
    {A : Set P} (hAo : IsOpen A) (hAc : IsCompact A) :
    ∃ V : Set Q, IsOpen V ∧ IsCompact V ∧ g ⁻¹' V = A := by
  have hO : IsOpen (g '' Aᶜ)ᶜ := (hg.isClosedMap _ hAo.isClosed_compl).isOpen_compl
  have hgO : g ⁻¹' (g '' Aᶜ)ᶜ = A := by
    rw [Set.preimage_compl, hg.injective.preimage_image, compl_compl]
  have h (q) (hq : q ∈ g '' A) :
      ∃ K : Set Q, (IsOpen K ∧ IsCompact K ∧ q ∈ K) ∧ K ⊆ (g '' Aᶜ)ᶜ :=
    (hbasis q).mem_iff.mp (hO.mem_nhds (Set.image_subset_iff.mpr hgO.ge hq))
  choose! K hK hKO using h
  obtain ⟨t, htA, ht⟩ := (hAc.image hg.continuous).elim_nhds_subcover K
    fun q hq ↦ (hK q hq).1.mem_nhds (hK q hq).2.2
  refine ⟨⋃ q ∈ t, K q, isOpen_biUnion fun q hq ↦ (hK q (htA q hq)).1,
    t.isCompact_biUnion fun q hq ↦ (hK q (htA q hq)).2.1,
    Set.Subset.antisymm ?_ (Set.image_subset_iff.mp ht)⟩
  exact (Set.preimage_mono (Set.iUnion₂_subset fun q hq ↦ hKO q (htA q hq))).trans hgO.le

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-- Let `i : Z ⟶ X` be a closed immersion of algebraic spaces and `j : U ⟶ Z` an open immersion with
`U` quasi-compact.  The image of `j` is the inverse image of a quasi-compact open subspace of `X`.
-/
theorem exists_isOpenSubspace_preimage_eq_range (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {U Z X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hU : IsAlgebraicSpace B S hS U)
    (hX : IsAlgebraicSpace B S hS X) {j : U ⟶ Z} {i : Z ⟶ X} (hj : IsOpenImmersion B S hS j)
    (hi : IsClosedImmersion B S hS i) (hUqc : IsQuasiCompactSpace B S hS U) :
    ∃ V : Subfunctor X, IsOpenSubspace B S hS V ∧ IsQuasiCompactSpace B S hS V.toFunctor ∧
      V.preimage i = Subfunctor.range j := by
  have := (isQuasiCompactSpace_iff_compactSpace_points B S hS _ hU).1 hUqc
  obtain ⟨T, hTo, hTc, hT⟩ :=
    (isClosedEmbedding_pointsMap_of_isClosedImmersion B S hS hX
      hi).exists_isOpen_isCompact_preimage_eq (hasBasis_nhds_isOpen_isCompact B S hS _ hX)
      (isOpen_range_pointsMap_of_isOpenImmersion B S hS j hj)
      (isCompact_range (continuous_pointsMap B S hS j))
  have hV := isOpenSubspace_openSubspaceOfPoints B S hS hX T hTo
  refine ⟨openSubspaceOfPoints B S hS X T, hV, isQuasiCompactSpace_of_isCompact_range B S hS hX hV
    (by rwa [range_pointsMap_ι_openSubspaceOfPoints]), ?_⟩
  rw [preimage_openSubspaceOfPoints', hT]
  exact (range_eq_openSubspaceOfPoints_of_isOpenImmersion_of_isAlgebraicSpace B S hS hU hj).symm

end AlgebraicGeometry.Space
