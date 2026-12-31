/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Spectral/InverseLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Cofiltered
public import Preliminaries.Topology.Limits.Defs
public import Preliminaries.Topology.Spectral.LimitNonempty

/-!
# Inverse limits of spectral spaces

Let `J` be a cofiltered category and `F : J ⥤ TopCat` a diagram of spectral spaces with spectral
transition maps. Then `lim F` is a spectral space.

## Main definitions

* `SpectralDiagram`: a cofiltered diagram of spectral spaces with spectral transition maps.
* `SpectralDiagram.invLimit`: its inverse limit, as a topological space.
* `SpectralDiagram.proj`, `SpectralDiagram.projFun`: the projection to a component, as a morphism
  and as a function.

## Main results

* `SpectralDiagram.instSpectralSpaceInvLimit`: the inverse limit is a spectral space.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SpectralLimits TopologicalSpace Topology
open WithConstructibleTopology

universe v u
universe v'

namespace TopCat

section CofilteredBasis

universe w

variable {J : Type v} [Category.{w} J] [IsCofiltered J] (F : J ⥤ TopCat.{max v u})
  (C : Cone F)

/-- The preimages of open sets in the factors form a topological basis of the limit of a cofiltered
system of topological spaces. This specialises `TopCat.isTopologicalBasis_cofiltered_limit` to the
case where the chosen basis of each factor is the collection of *all* open sets. -/
lemma isTopologicalBasis_preimage_open (hC : IsLimit C) :
    IsTopologicalBasis
      {U : Set C.pt | ∃ (j : J) (V : Set (F.obj j)), IsOpen V ∧ U = C.π.app j ⁻¹' V} := by
  refine isTopologicalBasis_cofiltered_limit F C hC (fun _ ↦ {U | IsOpen U})
    (fun _ ↦ isTopologicalBasis_opens) (fun _ ↦ isOpen_univ)
    (fun _ U1 U2 hU1 hU2 ↦ hU1.inter hU2) ?_
  exact fun _ _ f _ hV ↦ hV.preimage (F.map f).hom.continuous

end CofilteredBasis

end TopCat

/-- A diagram of spectral spaces with spectral transition maps: a functor `F : J ⥤ TopCat` from a
cofiltered category `J` with objects in `Type v` and morphisms in `Type v'` such that each `F.obj j`
is a spectral space and each transition map `F.map a` is spectral. -/
structure SpectralDiagram (J : Type v) [Category.{v'} J] [IsCofiltered J] where
  /-- The underlying diagram of topological spaces. -/
  F : J ⥤ TopCat.{max v u}
  /-- Each fibre of the diagram is a spectral topological space. -/
  isSpectralSpace : ∀ j : J, SpectralSpace (F.obj j)
  /-- Each transition map is a spectral map of topological spaces. -/
  isSpectralMap : ∀ {j i : J} (a : j ⟶ i), IsSpectralMap (F.map a)

namespace SpectralDiagram

variable {J : Type v} [Category.{v'} J] [IsCofiltered J] (D : SpectralDiagram.{v, u} J)

attribute [local instance] SpectralDiagram.isSpectralSpace

/-- The inverse limit of the diagram of topological spaces, as a topological space. -/
@[implicit_reducible]
noncomputable def invLimit : TopCat := Limits.limit D.F

/-- The projection from the inverse limit to the `j`-th component, as a continuous map. -/
noncomputable def proj (j : J) : D.invLimit ⟶ D.F.obj j := Limits.limit.π D.F j

/-- The projection from the inverse limit to the `j`-th component, as a bare function on underlying
spaces. -/
noncomputable def projFun (j : J) : D.invLimit → D.F.obj j :=
  ConcreteCategory.hom (D.proj j)

/-- `D.proj j` is the limit projection. -/
lemma proj_eq (j : J) : D.proj j = Limits.limit.π D.F j := rfl

/-- `D.projFun j` is the function underlying `D.proj j`. -/
lemma projFun_apply (j : J) (x : D.invLimit) : D.projFun j x = D.proj j x := rfl

/-! ### Basic facts about projections -/

/-- The projection from the inverse limit to the `j`-th component is continuous. -/
lemma projFun_continuous (j : J) : Continuous (D.projFun j) :=
  (D.proj j).hom.continuous

/-- The projections are compatible with the transition maps: for `a : j ⟶ i`, the `i`-th coordinate
of a point of the inverse limit is the image of its `j`-th coordinate under `D.F.map a`. -/
lemma projFun_comp {j i : J} (a : j ⟶ i) (x : D.invLimit) :
    D.projFun i x = (ConcreteCategory.hom (D.F.map a)) (D.projFun j x) := by
  rw [projFun_apply, projFun_apply, proj_eq, proj_eq]
  exact (Limits.limit.w_apply D.F a x).symm

/-- A point of the inverse limit is determined by its coordinates. -/
lemma projFun_injective_pi (x y : D.invLimit)
    (h : ∀ j : J, D.projFun j x = D.projFun j y) : x = y :=
  Limits.Concrete.limit_ext D.F x y h

/-- The closure of the image of an irreducible subset of the inverse limit under the `j`-th
projection is irreducible. -/
lemma closure_image_isIrreducible (j : J) {C : Set D.invLimit}
    (hC : IsIrreducible C) : IsIrreducible (closure (D.projFun j '' C)) :=
  (hC.image (D.projFun j) (D.projFun_continuous j).continuousOn).closure

/-! ### Quasi-compact subsets -/

private lemma isSpectralDiagram : IsSpectralDiagram D.F :=
  ⟨D.isSpectralSpace, fun _ _ a ↦ D.isSpectralMap a⟩

/-- A compatible family is the family of coordinates of a point of the inverse limit. -/
private lemma exists_projFun_eq {u : ∀ j : J, D.F.obj j} (hu : u ∈ limitSet D.F) :
    ∃ x : D.invLimit, ∀ j, D.projFun j x = u j := by
  let e := (limit.isLimit D.F).conePointUniqueUpToIso (TopCat.limitConeIsLimit D.F)
  let v : (TopCat.limitCone D.F).pt := ⟨u, fun a ↦ hu a⟩
  refine ⟨e.inv v, fun j ↦ ?_⟩
  have h : e.inv ≫ D.proj j = (TopCat.limitCone D.F).π.app j :=
    (limit.isLimit D.F).conePointUniqueUpToIso_inv_comp (TopCat.limitConeIsLimit D.F) j
  exact (ConcreteCategory.congr_hom h v).trans (TopCat.limitCone_π_app_apply D.F j v)

private lemma isTopologicalBasis_preimage_open :
    IsTopologicalBasis
      {U : Set D.invLimit | ∃ (j : J) (V : Set (D.F.obj j)), IsOpen V ∧ U = D.projFun j ⁻¹' V} :=
  TopCat.isTopologicalBasis_preimage_open D.F (limit.cone D.F) (limit.isLimit D.F)

/-- The compatible families form a closed set in the product of the constructible topologies. -/
private lemma isClosed_setOf_mem_limitSet :
    IsClosed {x : ConstructibleFamily D.F | ofConstructibleFamily D.F x ∈ limitSet D.F} := by
  have h : {x : ConstructibleFamily D.F | ofConstructibleFamily D.F x ∈ limitSet D.F} =
      ⋂ (i) (k) (a : i ⟶ k), {x | WithConstructibleTopology.map (D.F.map a) (x i) = x k} := by
    ext x
    simp only [Set.mem_iInter]
    exact forall₃_congr fun _ _ _ ↦ toConstructible.injective.eq_iff.symm
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun k ↦ isClosed_iInter fun a ↦
    isClosed_setOf_map_eq D.isSpectralDiagram a

/-- The families in the product of the constructible topologies that are compatible and have their
`j`-th coordinate in a constructibly closed `U` form a compact set. -/
private lemma isCompact_setOf_mem_limitSet (j : J) {U : Set (D.F.obj j)}
    (hU : IsClosed[constructibleTopology _] U) :
    IsCompact {x : ConstructibleFamily D.F |
      ofConstructibleFamily D.F x ∈ limitSet D.F ∧ ofConstructible (x j) ∈ U} := by
  have := compactSpace_constructibleFamily D.isSpectralDiagram
  exact ((D.isClosed_setOf_mem_limitSet).inter ((isClosed_preimage_ofConstructible.mpr hU).preimage
    (continuous_apply_constructibleFamily (F := D.F) j))).isCompact

/-- The preimage in the inverse limit of a constructibly closed subset of a component is compact. -/
private lemma isCompact_projFun_preimage (j : J) {U : Set (D.F.obj j)}
    (hU : IsClosed[constructibleTopology _] U) : IsCompact (D.projFun j ⁻¹' U) := by
  have := isCompact_iff_compactSpace.mp (D.isCompact_setOf_mem_limitSet j hU)
  choose g hg using fun x : {x : ConstructibleFamily D.F |
    ofConstructibleFamily D.F x ∈ limitSet D.F ∧ ofConstructible (x j) ∈ U} ↦
      D.exists_projFun_eq x.2.1
  have hgc : Continuous g := D.isTopologicalBasis_preimage_open.continuous_iff.mpr <| by
    rintro _ ⟨i, V, hV, rfl⟩
    rw [show g ⁻¹' (D.projFun i ⁻¹' V) = (fun x ↦ x.1 i) ⁻¹' (ofConstructible ⁻¹' V) from
      Set.ext fun x ↦ by simp only [Set.mem_preimage, hg]; rfl]
    exact (isOpen_preimage_ofConstructible.mpr (constructibleTopology_le _ _ hV)).preimage
      ((continuous_apply i).comp continuous_subtype_val)
  convert isCompact_range hgc
  refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
  · refine ⟨⟨fun i ↦ toConstructible (D.projFun i x), fun _ _ a ↦ (D.projFun_comp a x).symm, hx⟩,
      ?_⟩
    exact D.projFun_injective_pi _ _ fun i ↦ hg _ i
  · rintro _ ⟨x, rfl⟩
    rw [Set.mem_preimage, hg]
    exact x.2.2

/-! ### The inverse limit is spectral -/

/-- The inverse limit of a cofiltered diagram of spectral spaces is compact. -/
instance invLimit_compactSpace : CompactSpace D.invLimit := by
  obtain ⟨j⟩ := IsCofiltered.nonempty (C := J)
  exact ⟨D.isCompact_projFun_preimage j (@isClosed_univ _ (constructibleTopology _))⟩

/-- The inverse limit of a cofiltered diagram of spectral spaces is a T0 space. -/
instance invLimit_t0Space : T0Space D.invLimit :=
  ⟨fun x y h ↦ D.projFun_injective_pi x y fun j ↦ (h.map (D.projFun_continuous j)).eq⟩

/-- The coordinates of a generic point: if `η j` is a generic point of the closure of the image of
`C` for every `j`, the family `η` is compatible. -/
private lemma mem_limitSet_of_isGenericPoint {C : Set D.invLimit} {η : ∀ j, D.F.obj j}
    (hη : ∀ j, IsGenericPoint (η j) (closure (D.projFun j '' C))) : η ∈ limitSet D.F := by
  intro i j a
  have h := (hη i).image (D.F.map a).hom.continuous
  rw [closure_image_closure (D.F.map a).hom.continuous, Set.image_image,
    ← Set.image_congr fun x _ ↦ D.projFun_comp a x] at h
  exact h.eq (hη j)

/-- The inverse limit of a cofiltered diagram of spectral spaces is quasi-sober. -/
instance invLimit_quasiSober : QuasiSober D.invLimit where
  sober {C} hC hCcl := by
    have hη (j : J) := (D.closure_image_isIrreducible j hC).isGenericPoint_genericPoint
      isClosed_closure
    obtain ⟨ξ, hξ⟩ := D.exists_projFun_eq (D.mem_limitSet_of_isGenericPoint hη)
    have key (j : J) {V : Set (D.F.obj j)} (hV : IsOpen V) :
        D.projFun j ξ ∈ V ↔ (D.projFun j '' C ∩ V).Nonempty := by
      rw [hξ, (hη j).mem_open_set_iff hV, closure_inter_open_nonempty_iff hV]
    refine ⟨ξ, Set.Subset.antisymm (hCcl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ?_))
      fun y hy ↦ D.isTopologicalBasis_preimage_open.mem_closure_iff.mpr ?_⟩
    · rw [← hCcl.closure_eq, D.isTopologicalBasis_preimage_open.mem_closure_iff]
      rintro _ ⟨j, V, hV, rfl⟩ hmem
      obtain ⟨_, ⟨c, hc, rfl⟩, hcV⟩ := (key j hV).mp hmem
      exact ⟨c, hcV, hc⟩
    · rintro _ ⟨j, V, hV, rfl⟩ hmem
      exact ⟨ξ, (key j hV).mpr ⟨_, ⟨y, hy, rfl⟩, hmem⟩, rfl⟩

/-- The preimages of the quasi-compact opens of the components form a basis. -/
private lemma isTopologicalBasis_qc_opens :
    IsTopologicalBasis (Set.range fun p : Σ j : J, {U : Set (D.F.obj j) // IsOpen U ∧ IsCompact U} ↦
      D.projFun p.1 ⁻¹' p.2.val) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x V hxV hV ↦ ?_
  · rintro _ ⟨⟨j, U, hU, _⟩, rfl⟩
    exact hU.preimage (D.projFun_continuous j)
  · obtain ⟨_, ⟨j, W, hW, rfl⟩, hxW, hWV⟩ :=
      D.isTopologicalBasis_preimage_open.exists_subset_of_mem_open hxV hV
    obtain ⟨K, hK, hxK, hKW⟩ :=
      (PrespectralSpace.isTopologicalBasis (X := D.F.obj j)).exists_subset_of_mem_open hxW hW
    exact ⟨_, ⟨⟨j, K, hK⟩, rfl⟩, hxK, fun y hy ↦ hWV (hKW hy)⟩

private lemma isCompact_projFun_preimage_of_isOpen (j : J) {U : Set (D.F.obj j)} (hU : IsOpen U)
    (hUc : IsCompact U) : IsCompact (D.projFun j ⁻¹' U) :=
  D.isCompact_projFun_preimage j (hUc.isClosed_constructibleTopology_of_isOpen hU)

/-- The inverse limit of a cofiltered diagram of spectral spaces is prespectral. -/
instance invLimit_prespectralSpace : PrespectralSpace D.invLimit := by
  refine PrespectralSpace.of_isTopologicalBasis D.isTopologicalBasis_qc_opens ?_
  rintro _ ⟨⟨j, U, hU, hUc⟩, rfl⟩
  exact D.isCompact_projFun_preimage_of_isOpen j hU hUc

/-- The inverse limit of a cofiltered diagram of spectral spaces is quasi-separated. -/
instance invLimit_quasiSeparatedSpace : QuasiSeparatedSpace D.invLimit := by
  refine QuasiSeparatedSpace.of_isTopologicalBasis D.isTopologicalBasis_qc_opens ?_
  rintro ⟨i, U, hU, hUc⟩ ⟨j, V, hV, hVc⟩
  let a := IsCofiltered.minToLeft i j
  let b := IsCofiltered.minToRight i j
  have hU' := hU.preimage (D.F.map a).hom.continuous
  have hV' := hV.preimage (D.F.map b).hom.continuous
  convert D.isCompact_projFun_preimage_of_isOpen _ (hU'.inter hV')
    (((D.isSpectralMap a).isCompact_preimage_of_isOpen hU hUc).inter_of_isOpen
      ((D.isSpectralMap b).isCompact_preimage_of_isOpen hV hVc) hU' hV') using 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, D.projFun_comp a x, D.projFun_comp b x]

/-- The inverse limit of a cofiltered diagram of spectral spaces with spectral transition maps is a
spectral space. -/
instance instSpectralSpaceInvLimit : SpectralSpace D.invLimit where

end SpectralDiagram
