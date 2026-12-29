/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformIsoNearClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupStrictTransformSeparation
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupCompositeCentre
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupPropernessReesChart
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupStrictTransformSpaceEtale
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformProperties
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Stacks.ImmersionIntoQuotientStackSubspace
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ClosedSubspaceExtension
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.StrictTransformOverAdmissibleOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RationalMapDomainOfDefinition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AlternatingCech.DiagonalComplementQuasiSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import Preliminaries.Tags.StacksAttribute

/-!
# Auxiliary results for making a proper morphism an isomorphism near a closure

Cancellation properties of the second projection of a fibre product being an isomorphism, the
separation of two disjoint closed subsets of a spectral space by disjoint constructible closed
subsets, and permanence facts for blowups and open subspaces of algebraic spaces.

## Main results

* `Topology.exists_isConstructible_isClosed_supersets_of_disjoint`: two disjoint closed subsets
  of a compact, quasi-separated, prespectral space lie in disjoint constructible closed subsets.
* `AlgebraicGeometry.Space.isQuasiCompactSpace_and_isAbsolutelyQuasiSeparated_of_isBlowupAlong`:
  a blowup of a quasi-compact and quasi-separated algebraic space in a centre of finite
  presentation is quasi-compact and quasi-separated.

## References

* [Stacks Project, Tag 0F47](https://stacks.math.columbia.edu/tag/0F47)
* [Stacks Project, Tag 0A4G](https://stacks.math.columbia.edu/tag/0A4G)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

/-! ### Separating two disjoint closed sets by constructible ones -/

namespace Topology

/-- Two disjoint closed subsets of a compact, quasi-separated, prespectral space are contained
in disjoint constructible closed subsets. -/
theorem exists_isConstructible_isClosed_supersets_of_disjoint {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [QuasiSeparatedSpace X] [PrespectralSpace X] {T T' : Set X}
    (hT : IsClosed T) (hT' : IsClosed T') (hd : Disjoint T T') :
    ∃ Tc T'c : Set X, IsClosed Tc ∧ IsClosed T'c ∧ IsConstructible Tc ∧ IsConstructible T'c ∧
      T ⊆ Tc ∧ T' ⊆ T'c ∧ Disjoint Tc T'c := by
  obtain ⟨W, hWc, hWo, hT'W, hWT⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    hT'.isCompact hT.isOpen_compl (Set.subset_compl_iff_disjoint_left.2 hd)
  obtain ⟨W', hW'c, hW'o, hW'W, hW'T'⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    hWo.isClosed_compl.isCompact hT'.isOpen_compl (Set.compl_subset_compl.2 hT'W)
  refine ⟨Wᶜ, W'ᶜ, hWo.isClosed_compl, hW'o.isClosed_compl,
    (hWc.isConstructible hWo).compl, (hW'c.isConstructible hW'o).compl,
    Set.subset_compl_comm.1 hWT, Set.subset_compl_comm.1 hW'T', ?_⟩
  exact Set.disjoint_compl_right_iff_subset.2 hW'W

end Topology

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Preliminaries -/

/-- The source of the blowup of a quasi-compact and quasi-separated algebraic space in a closed
subspace of finite presentation is quasi-compact and quasi-separated. -/
theorem isQuasiCompactSpace_and_isAbsolutelyQuasiSeparated_of_isBlowupAlong
    (hZ : B.Contains (⊤_ Scheme.{u})) {X X' : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    {Zc : ClosedSubspaces B S hS X.1} (hfp : IsFinitePresentation B S hS Zc.1.ι) {b : X' ⟶ X}
    (hb : IsBlowupAlong B S hS Zc b) :
    IsQuasiCompactSpace B S hS X'.1 ∧ IsAbsolutelyQuasiSeparated B S hS hZ X'.1 := by
  have hP := isProper_of_isBlowupAlong_of_isFinitePresentation B S hS Zc b hfp hb
  exact ⟨isQuasiCompactSpace_source_of_isQuasiCompact B S hS X.2 hXqc hP.2.1.2,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ X'.2 hXqs
      (isQuasiSeparated_of_isSeparated B S hS hP.1)⟩

/-- An algebraic space with an open immersion into another whose image is compact is
quasi-compact. -/
theorem isQuasiCompactSpace_of_isOpenImmersion_of_isCompact {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (i : F ⟶ G) (hi : IsOpenImmersion B S hS i)
    (hc : IsCompact (Set.range (pointsMap B S hS F i))) : IsQuasiCompactSpace B S hS F := by
  have : Mono i := mono_of_isOpenImmersion B S hS i hi
  have hemb : Topology.IsOpenEmbedding (pointsMap B S hS F i) :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_pointsMap B S hS _)
      (pointsMap_injective_of_mono B S hS _) (isOpenMap_pointsMap_of_isOpenImmersion B S hS _ hi)
  refine (isQuasiCompactSpace_iff_compactSpace_points B S hS _ hF).2 ⟨?_⟩
  refine hemb.isEmbedding.isCompact_iff.2 ?_
  rwa [Set.image_univ]

/-- The points of the range subfunctor of a monomorphism are the image of its map on points. -/
theorem subspacePointSet_range {A X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : A ⟶ X) [Mono f] :
    subspacePointSet B S hS X (Subfunctor.range f) = Set.range (pointsMap B S hS A f) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    obtain ⟨z', rfl⟩ := pointsMap_surjective_of_isIso B S hS (Subfunctor.toRange f) z
    exact ⟨z', by rw [← pointsMap_comp_apply, Subfunctor.toRange_ι]⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨pointsMap B S hS _ (Subfunctor.toRange f) z, ?_⟩
    rw [← pointsMap_comp_apply, Subfunctor.toRange_ι]

end AlgebraicGeometry.Space
