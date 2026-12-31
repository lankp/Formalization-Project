/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DescendOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Extension
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.PointTopology
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AffineLimitExistence
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CompactRange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionCoverRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceDeterminedByPoints
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.EtaleUniversallyBounded

/-!
# Descending a quasi-compact open subspace along a limit of algebraic spaces

Let `X` be the limit of a cofiltered system `D` of algebraic spaces over `S` with affine transition
morphisms. Every quasi-compact open subspace of `X` is the inverse image of a quasi-compact open
subspace of a stage.

## Main results

* `AlgebraicGeometry.Space.exists_stage_isCompact_isOpen_preimage_eq_of_isSiteSmall`: let `D` be a
  cofiltered system of algebraic spaces over `S` with affine transition morphisms, small for the
  site. A compact open subset of `|limit D|` is the inverse image of a compact open subset of a
  stage.
* `AlgebraicGeometry.Space.exists_isOpenSubspace_isQuasiCompactSpace_preimage_eq_of_isSiteSmall`:
  let `D` be a cofiltered system of algebraic spaces over `S` with affine transition morphisms,
  small for the site. Every quasi-compact open subspace of `limit D` is the inverse image of a
  quasi-compact open subspace of a stage.
* `AlgebraicGeometry.Space.exists_isOpenSubspace_isQuasiCompactSpace_preimage_eq`: let `D` be a
  cofiltered system of algebraic spaces over `S` with affine transition morphisms, with an index
  category smaller than the cofinality of the cutoff. Every quasi-compact open subspace of `limit D`
  is the inverse image of a quasi-compact open subspace of a stage.

## References

* [Stacks Project, Tag 0827](https://stacks.math.columbia.edu/tag/0827)
* [Stacks Project, Tag 084R](https://stacks.math.columbia.edu/tag/084R)
* [Stacks Project, Tag 086V](https://stacks.math.columbia.edu/tag/086V)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 03E4](https://stacks.math.columbia.edu/tag/03E4)
* [Stacks Project, Tag 04NN](https://stacks.math.columbia.edu/tag/04NN)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type u} [Category.{u} I] [IsCofiltered I]
  (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### Neighbourhoods coming from a single stage -/

/-- If `|limit D|` has the limit topology, then every point of an open subset `W` has a
neighbourhood in `W` that is the inverse image of an open subset of a stage. -/
private theorem exists_stage_nbhd_of_pointTopology_eq
    (htop : pointTopology B S hS (limit D) =
      ⨅ i : I, TopologicalSpace.induced (pointsMap B S hS (limit D) (limit.π D i))
        (pointTopology B S hS (D.obj i)))
    {W : Set (points B S hS (limit D))} (hW : IsOpen W) (x : points B S hS (limit D))
    (hx : x ∈ W) :
    ∃ (i : I) (V : Set (points B S hS (D.obj i))), IsOpen V ∧
      pointsMap B S hS (limit D) (limit.π D i) x ∈ V ∧
      pointsMap B S hS (limit D) (limit.π D i) ⁻¹' V ⊆ W := by
  have _ : Nonempty I := IsCofiltered.nonempty
  have hmem : W ∈ nhds x := hW.mem_nhds hx
  rw [htop] at hmem
  simp only [nhds_iInf, nhds_induced] at hmem
  obtain ⟨i, hi⟩ :=
    (Filter.mem_iInf_of_directed (directedGE_comap_nhds_limitπ B S hS D x) W).1 hmem
  obtain ⟨V, hV, hVW⟩ := Filter.mem_comap.1 hi
  obtain ⟨V', hV'V, hV'open, hxV'⟩ := mem_nhds_iff.1 hV
  exact ⟨i, V', hV'open, hxV', fun y hy ↦ hVW (hV'V hy)⟩

/-- If `|limit D|` has the limit topology, then a compact open subset is the inverse image of an
open subset of a stage. -/
private theorem exists_stage_isOpen_preimage_eq_of_pointTopology_eq
    (htop : pointTopology B S hS (limit D) =
      ⨅ i : I, TopologicalSpace.induced (pointsMap B S hS (limit D) (limit.π D i))
        (pointTopology B S hS (D.obj i)))
    {W : Set (points B S hS (limit D))} (hWopen : IsOpen W) (hWcompact : IsCompact W) :
    ∃ (i : I) (V : Set (points B S hS (D.obj i))), IsOpen V ∧
      pointsMap B S hS (limit D) (limit.π D i) ⁻¹' V = W := by
  classical
  have _ : Nonempty I := IsCofiltered.nonempty
  choose! stage nbhd hOpen hMem hSub using
    exists_stage_nbhd_of_pointTopology_eq B S hS D htop hWopen
  obtain ⟨t, htW, htcover⟩ := hWcompact.elim_nhds_subcover
    (fun x ↦ pointsMap B S hS (limit D) (limit.π D (stage x)) ⁻¹' nbhd x)
    fun x hx ↦ ((hOpen x hx).preimage
      (continuous_pointsMap B S hS (limit.π D (stage x)))).mem_nhds (hMem x hx)
  obtain ⟨j, hj⟩ := IsCofiltered.inf_objs_exists (t.image stage)
  let trans : ∀ x : {y // y ∈ t}, j ⟶ stage x.1 := fun x ↦
    (hj (Finset.mem_image_of_mem stage x.2)).some
  refine ⟨j, ⋃ x : {y // y ∈ t},
    pointsMap B S hS (D.obj j) (D.map (trans x)) ⁻¹' nbhd x.1,
    isOpen_iUnion fun x ↦ (hOpen x.1 (htW x.1 x.2)).preimage
      (continuous_pointsMap B S hS (D.map (trans x))), ?_⟩
  have hfactor : ∀ x : {y // y ∈ t},
      pointsMap B S hS (limit D) (limit.π D j) ⁻¹'
          (pointsMap B S hS (D.obj j) (D.map (trans x)) ⁻¹' nbhd x.1) =
        pointsMap B S hS (limit D) (limit.π D (stage x.1)) ⁻¹' nbhd x.1 := by
    intro x
    rw [← Set.preimage_comp, ← pointsMap_comp, limit.w]
  rw [Set.preimage_iUnion]
  refine Set.Subset.antisymm (Set.iUnion_subset fun x ↦ ?_) ?_
  · rw [hfactor x]
    exact hSub x.1 (htW x.1 x.2)
  · refine le_trans htcover (Set.iUnion₂_subset fun x hx ↦ ?_)
    rw [← hfactor ⟨x, hx⟩]
    exact Set.subset_iUnion
      (fun y : {z // z ∈ t} ↦ pointsMap B S hS (limit D) (limit.π D j) ⁻¹'
        (pointsMap B S hS (D.obj j) (D.map (trans y)) ⁻¹' nbhd y.1)) ⟨x, hx⟩

/-- If `|limit D|` has the limit topology, then a compact open subset is the inverse image of a
compact open subset of a stage. -/
private theorem exists_stage_isCompact_isOpen_preimage_eq_of_pointTopology_eq
    (htop : pointTopology B S hS (limit D) =
      ⨅ i : I, TopologicalSpace.induced (pointsMap B S hS (limit D) (limit.π D i))
        (pointTopology B S hS (D.obj i)))
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    {W : Set (points B S hS (limit D))} (hWopen : IsOpen W) (hWcompact : IsCompact W) :
    ∃ (i : I) (V : Set (points B S hS (D.obj i))), IsOpen V ∧ IsCompact V ∧
      pointsMap B S hS (limit D) (limit.π D i) ⁻¹' V = W := by
  classical
  obtain ⟨j, V', hV'open, hV'pre⟩ :=
    exists_stage_isOpen_preimage_eq_of_pointTopology_eq B S hS D htop hWopen hWcompact
  -- Shrink `V'` to a quasi-compact open neighbourhood at each point of `W`, by Tag 04NN.
  have hshrink : ∀ y ∈ W, ∃ K : Set (points B S hS (D.obj j)),
      (IsOpen K ∧ IsCompact K ∧ pointsMap B S hS (limit D) (limit.π D j) y ∈ K) ∧ K ⊆ V' :=
    fun y hy ↦ (hasBasis_nhds_isOpen_isCompact B S hS (D.obj j) (hD j)
      (pointsMap B S hS (limit D) (limit.π D j) y)).mem_iff.mp
      (hV'open.mem_nhds (by rw [← hV'pre] at hy; exact hy))
  choose! K hK hKsub using hshrink
  obtain ⟨t, htW, htcover⟩ := hWcompact.elim_nhds_subcover
    (fun y ↦ pointsMap B S hS (limit D) (limit.π D j) ⁻¹' K y)
    fun y hy ↦ ((hK y hy).1.preimage
      (continuous_pointsMap B S hS (limit.π D j))).mem_nhds (hK y hy).2.2
  refine ⟨j, ⋃ y : {z // z ∈ t}, K y.1,
    isOpen_iUnion fun y ↦ (hK y.1 (htW y.1 y.2)).1,
    isCompact_iUnion fun y ↦ (hK y.1 (htW y.1 y.2)).2.1, ?_⟩
  rw [Set.preimage_iUnion]
  refine Set.Subset.antisymm (Set.iUnion_subset fun y ↦ ?_) ?_
  · rw [← hV'pre]
    exact Set.preimage_mono (hKsub y.1 (htW y.1 y.2))
  · refine le_trans htcover (Set.iUnion₂_subset fun y hy ↦ ?_)
    exact Set.subset_iUnion
      (fun z : {w // w ∈ t} ↦ pointsMap B S hS (limit D) (limit.π D j) ⁻¹' K z.1) ⟨y, hy⟩

/-- If every compact open subset of `|limit D|` is the inverse image of a compact open subset of a
stage, then every quasi-compact open subspace of `limit D` is the inverse image of a quasi-compact
open subspace of a stage. -/
private theorem exists_isOpenSubspace_isQuasiCompactSpace_preimage_eq_of_exists_stage
    (hlim : IsAlgebraicSpace B S hS (limit D))
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hpts : ∀ {W : Set (points B S hS (limit D))}, IsOpen W → IsCompact W →
      ∃ (i : I) (V : Set (points B S hS (D.obj i))), IsOpen V ∧ IsCompact V ∧
        pointsMap B S hS (limit D) (limit.π D i) ⁻¹' V = W)
    (U : Subfunctor (limit D)) (hU : IsOpenSubspace B S hS U)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor) :
    ∃ (i : I) (V : Subfunctor (D.obj i)), IsOpenSubspace B S hS V ∧
      IsQuasiCompactSpace B S hS V.toFunctor ∧ V.preimage (limit.π D i) = U := by
  have _ : Nonempty I := IsCofiltered.nonempty
  have hUcompact : CompactSpace (points B S hS U.toFunctor) :=
    (isQuasiCompactSpace_iff_compactSpace_points B S hS U.toFunctor hU.1).mp hUqc
  obtain ⟨i, V, hVopen, hVcompact, hVpre⟩ :=
    hpts (isOpen_range_pointsMap_of_isOpenImmersion B S hS U.ι hU.2)
      (isCompact_range (continuous_pointsMap B S hS U.ι))
  have hVsub : IsOpenSubspace B S hS (openSubspaceOfPoints B S hS (D.obj i) V) :=
    isOpenSubspace_openSubspaceOfPoints B S hS (hD i) V hVopen
  refine ⟨i, openSubspaceOfPoints B S hS (D.obj i) V, hVsub, ?_, ?_⟩
  · refine isQuasiCompactSpace_of_isCompact_range B S hS (hD i) hVsub ?_
    rw [range_pointsMap_ι_openSubspaceOfPoints]
    exact hVcompact
  · rw [preimage_openSubspaceOfPoints', hVpre,
      ← eq_openSubspaceOfPoints_range_pointsMap B S hS hlim U hU]

/-! ### Descent of a quasi-compact open set of points -/

/-- Let `D` be a cofiltered system of algebraic spaces over `S` with affine transition morphisms,
small for the site. A compact open subset of `|limit D|` is the inverse image of a compact open
subset of a stage. -/
theorem exists_stage_isCompact_isOpen_preimage_eq_of_isSiteSmall (hb : IsSiteSmall B S hS D)
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    {W : Set (points B S hS (limit D))} (hWopen : IsOpen W) (hWcompact : IsCompact W) :
    ∃ (i : I) (V : Set (points B S hS (D.obj i))), IsOpen V ∧ IsCompact V ∧
      pointsMap B S hS (limit D) (limit.π D i) ⁻¹' V = W :=
  exists_stage_isCompact_isOpen_preimage_eq_of_pointTopology_eq B S hS D
    (pointTopology_limit_of_isSiteSmall B S hS D hb hD hAffine) hD hWopen hWcompact

/-! ### Descent of a quasi-compact open subspace -/

/-- Let `D` be a cofiltered system of algebraic spaces over `S` with affine transition morphisms,
small for the site. Every quasi-compact open subspace of `limit D` is the inverse image of a
quasi-compact open subspace of a stage. -/
@[stacks 0827, ega "IV 8.2.11"]
theorem exists_isOpenSubspace_isQuasiCompactSpace_preimage_eq_of_isSiteSmall (hb : IsSiteSmall B S
    hS D)
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (U : Subfunctor (limit D)) (hU : IsOpenSubspace B S hS U)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor) :
    ∃ (i : I) (V : Subfunctor (D.obj i)), IsOpenSubspace B S hS V ∧
      IsQuasiCompactSpace B S hS V.toFunctor ∧ V.preimage (limit.π D i) = U :=
  exists_isOpenSubspace_isQuasiCompactSpace_preimage_eq_of_exists_stage B S hS D
    (isAlgebraicSpace_limit_of_isSiteSmall B S hS D hb hD hAffine) hD
    (exists_stage_isCompact_isOpen_preimage_eq_of_isSiteSmall B S hS D hb hD hAffine) U hU hUqc

/-- Let `D` be a cofiltered system of algebraic spaces over `S` with affine transition morphisms,
with an index category smaller than the cofinality of the cutoff. Every quasi-compact open subspace
of `limit D` is the inverse image of a quasi-compact open subspace of a stage. -/
@[stacks 0827, ega "IV 8.2.11"]
theorem exists_isOpenSubspace_isQuasiCompactSpace_preimage_eq (hSize : #I < B.cutoff.ord.cof)
    (hHomSize : ∀ i j : I, #(i ⟶ j) < B.cutoff.ord.cof)
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (U : Subfunctor (limit D)) (hU : IsOpenSubspace B S hS U)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor) :
    ∃ (i : I) (V : Subfunctor (D.obj i)), IsOpenSubspace B S hS V ∧
      IsQuasiCompactSpace B S hS V.toFunctor ∧ V.preimage (limit.π D i) = U :=
  exists_isOpenSubspace_isQuasiCompactSpace_preimage_eq_of_isSiteSmall B S hS D (.of_lt_cof hSize
      hHomSize) hD hAffine U hU hUqc

/-! ### Systems that satisfy the site convention -/

/-- Let `D` be a cofiltered system of algebraic spaces over `S` with affine transition morphisms
that satisfies the site convention. A compact open subset of `|limit D|` is the inverse image of a
compact open subset of a stage. -/
theorem exists_stage_isCompact_isOpen_preimage_eq_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D)
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    {W : Set (points B S hS (limit D))} (hWopen : IsOpen W) (hWcompact : IsCompact W) :
    ∃ (i : I) (V : Set (points B S hS (D.obj i))), IsOpen V ∧ IsCompact V ∧
      pointsMap B S hS (limit D) (limit.π D i) ⁻¹' V = W :=
  exists_stage_isCompact_isOpen_preimage_eq_of_pointTopology_eq B S hS D
    (pointTopology_limit_of_siteContainsBaseChangeLimits B S hS D hconv hD hAffine) hD
    hWopen hWcompact

/-- Let `D` be a cofiltered system of algebraic spaces over `S` with affine transition morphisms
that satisfies the site convention. Every quasi-compact open subspace of `limit D` is the inverse
image of a quasi-compact open subspace of a stage. -/
theorem exists_isOpenSubspace_isQuasiCompactSpace_preimage_eq_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D)
    (hlim : IsAlgebraicSpace B S hS (limit D))
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (U : Subfunctor (limit D)) (hU : IsOpenSubspace B S hS U)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor) :
    ∃ (i : I) (V : Subfunctor (D.obj i)), IsOpenSubspace B S hS V ∧
      IsQuasiCompactSpace B S hS V.toFunctor ∧ V.preimage (limit.π D i) = U :=
  exists_isOpenSubspace_isQuasiCompactSpace_preimage_eq_of_exists_stage B S hS D hlim hD
    (exists_stage_isCompact_isOpen_preimage_eq_of_siteContainsBaseChangeLimits B S hS D hconv hD
      hAffine) U hU hUqc

end AlgebraicGeometry.Space

end
