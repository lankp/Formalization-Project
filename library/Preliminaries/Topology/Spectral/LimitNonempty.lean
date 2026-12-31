/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Spectral/LimitNonempty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Topology.Category.TopCat.Basic
public import Preliminaries.Topology.Spectral.ConstructibleTopology

/-!
# Limits of nonempty spectral spaces

Let `F` be a cofiltered diagram of spectral spaces and spectral maps, and let `Z i ⊆ F.obj i` be
nonempty constructibly closed subsets that the maps of `F` preserve. Then the limit of `F` has a
point that lies in every `Z i`.

## Main definitions

* `SpectralLimits.limitSet`: the compatible families of points, that is, the underlying set of the
  limit.
* `SpectralLimits.IsSpectralDiagram`: the spaces and maps of the diagram are spectral.
* `SpectralLimits.ConstructibleFamily`: the product of the spaces with their constructible
  topologies.

## Main results

* `SpectralLimits.nonempty_limitSet_inter_of_isClosed_constructible`: the limit has a point in every
  `Z i`.

## References

* [Stacks Project, Tag 0A2W](https://stacks.math.columbia.edu/tag/0A2W)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u v

namespace SpectralLimits

variable {I : Type u} [Category.{v} I]

/-- The set of families of points of the spaces `F.obj i` that are compatible with the maps of `F`.
-/
def limitSet (F : I ⥤ TopCat) : Set (∀ i, F.obj i) :=
  { x | ∀ ⦃j i : I⦄ (a : j ⟶ i), F.map a (x j) = x i }

/-- The spaces of the diagram `F` are spectral spaces and its maps are spectral maps. -/
structure IsSpectralDiagram (F : I ⥤ TopCat) : Prop where
  /-- Every space in the diagram is spectral. -/
  spectral_obj : ∀ i, SpectralSpace (F.obj i)
  /-- Every transition map of the diagram is a spectral map. -/
  spectral_map : ∀ ⦃j i : I⦄ (a : j ⟶ i), IsSpectralMap (F.map a)

/-- The product of the spaces `F.obj i` with their constructible topologies. It is an abbreviation,
so that the product topology is found. -/
abbrev ConstructibleFamily (F : I ⥤ TopCat) : Type _ := ∀ i, WithConstructibleTopology (F.obj i)

/-- A family of points of the `F.obj i` as a point of `ConstructibleFamily F`. -/
def toConstructibleFamily (F : I ⥤ TopCat) (x : ∀ i, F.obj i) : ConstructibleFamily F :=
  fun i ↦ WithConstructibleTopology.toConstructible (x i)

/-- A point of `ConstructibleFamily F` as a family of points of the `F.obj i`. -/
def ofConstructibleFamily (F : I ⥤ TopCat) (x : ConstructibleFamily F) : ∀ i, F.obj i :=
  fun i ↦ WithConstructibleTopology.ofConstructible (x i)

variable {F : I ⥤ TopCat} (hF : IsSpectralDiagram F)

omit hF in
/-- The projections of `ConstructibleFamily F` are continuous. -/
theorem continuous_apply_constructibleFamily (i : I) :
    Continuous fun x : ConstructibleFamily F ↦ x i :=
  @continuous_apply I (fun k ↦ WithConstructibleTopology (F.obj k)) _ i

include hF

/-- The product of the constructible topologies of a spectral diagram is quasi-compact. -/
theorem compactSpace_constructibleFamily : CompactSpace (ConstructibleFamily F) :=
  @Pi.compactSpace I (fun i ↦ WithConstructibleTopology (F.obj i)) _
    fun i ↦ have := hF.spectral_obj i; inferInstance

/-- The families `x` with `F.map a (x j) = x i` form a closed subset of `ConstructibleFamily F`. -/
theorem isClosed_setOf_map_eq {j i : I} (a : j ⟶ i) :
    IsClosed { x : ConstructibleFamily F |
      WithConstructibleTopology.map (F.map a) (x j) = x i } := by
  have := hF.spectral_obj i
  exact isClosed_eq ((hF.spectral_map a).continuous_withConstructibleTopology.comp
    (continuous_apply_constructibleFamily (F := F) j)) (continuous_apply_constructibleFamily i)

omit hF in
/-- The families `x` with `x i ∈ Z i` form a closed subset of `ConstructibleFamily F` if `Z i` is
constructibly closed. -/
theorem isClosed_setOf_apply_mem {Z : ∀ i, Set (F.obj i)}
    (hZ : ∀ i, @IsClosed (F.obj i) (constructibleTopology (F.obj i)) (Z i)) (i : I) :
    IsClosed { x : ConstructibleFamily F |
      WithConstructibleTopology.ofConstructible (x i) ∈ Z i } :=
  (WithConstructibleTopology.isClosed_preimage_ofConstructible.mpr (hZ i)).preimage
    (continuous_apply_constructibleFamily i)

omit hF in
/-- Let `Z i ⊆ F.obj i` be nonempty subsets that the maps of a cofiltered diagram `F` preserve. For
finitely many objects and maps there is a family of points that lies in `Z i` for these objects `i`
and is compatible with these maps. -/
theorem exists_mem_of_finite (Z : ∀ i, Set (F.obj i)) (hZ_ne : ∀ i, (Z i).Nonempty)
    [IsCofiltered I] (hZ_comp : ∀ ⦃j i : I⦄ (a : j ⟶ i), F.map a '' Z j ⊆ Z i)
    (S : Finset I) (M : Finset (Σ (j : I), Σ (i : I), (j ⟶ i))) :
    ∃ x : ∀ i, F.obj i, (∀ i ∈ S, x i ∈ Z i) ∧ (∀ m ∈ M, F.map m.2.2 (x m.1) = x m.2.1) := by
  classical
  let O : Finset I := S ∪ Finset.image (·.1) M ∪ Finset.image (·.2.1) M
  have hS_sub : ∀ i ∈ S, i ∈ O := fun i hi ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have hM_src : ∀ m ∈ M, m.1 ∈ O := fun m hm ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))
  have hM_tgt : ∀ m ∈ M, m.2.1 ∈ O := fun m hm ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)
  let H : Finset ((X : I) ×' (Y : I) ×' (_ : X ∈ O) ×' (_ : Y ∈ O) ×' (X ⟶ Y)) :=
    Finset.univ.image (fun (⟨m, hm⟩ : M) ↦ ⟨m.1, m.2.1, hM_src m hm, hM_tgt m hm, m.2.2⟩)
  obtain ⟨z, hz⟩ := hZ_ne (IsCofiltered.inf O H)
  refine ⟨fun i ↦ if h : i ∈ O then F.map (IsCofiltered.infTo O H h) z else (hZ_ne i).some, ?_, ?_⟩
  · intro i hi
    simp only [dite_eq_left (hS_sub i hi)]
    exact hZ_comp _ (Set.mem_image_of_mem _ hz)
  · intro m hm
    simp only [dite_eq_left (hM_src m hm), dite_eq_left (hM_tgt m hm)]
    have hmem : (⟨m.1, m.2.1, hM_src m hm, hM_tgt m hm, m.2.2⟩ :
        (X : I) ×' (Y : I) ×' (_ : X ∈ O) ×' (_ : Y ∈ O) ×' (X ⟶ Y)) ∈ H :=
      Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩
    have h := congr_arg (fun f ↦ F.map f z)
      (IsCofiltered.infTo_commutes O H (hM_src m hm) (hM_tgt m hm) hmem)
    rwa [F.map_comp] at h

/-- Let `Z i ⊆ F.obj i` be nonempty constructibly closed subsets that the maps of a cofiltered
spectral diagram `F` preserve. Then a compatible family of points lies in every `Z i`. -/
@[stacks 0A2W "part (1)"]
theorem nonempty_limitSet_inter_of_isClosed_constructible [IsCofiltered I]
    (Z : ∀ i, Set (F.obj i)) (hZ_ne : ∀ i, (Z i).Nonempty)
    (hZ_cl : ∀ i, @IsClosed (F.obj i) (constructibleTopology (F.obj i)) (Z i))
    (hZ_comp : ∀ ⦃j i : I⦄ (a : j ⟶ i), F.map a '' Z j ⊆ Z i) :
    { x : ∀ i, F.obj i | x ∈ limitSet F ∧ ∀ i, x i ∈ Z i }.Nonempty := by
  classical
  let t : (Σ (j : I), Σ (i : I), (j ⟶ i)) ⊕ I → Set (ConstructibleFamily F)
    | Sum.inl m => { x | WithConstructibleTopology.map (F.map m.2.2) (x m.1) = x m.2.1 }
    | Sum.inr i => { x | WithConstructibleTopology.ofConstructible (x i) ∈ Z i }
  have ht_cl : ∀ idx, IsClosed (t idx)
    | Sum.inl m => isClosed_setOf_map_eq hF m.2.2
    | Sum.inr i => isClosed_setOf_apply_mem hZ_cl i
  have hfip : ∀ u : Finset ((Σ (j : I), Σ (i : I), (j ⟶ i)) ⊕ I),
      (Set.univ ∩ ⋂ idx ∈ u, t idx).Nonempty := by
    intro u
    obtain ⟨x, hx_mem, hx_comp⟩ := exists_mem_of_finite Z hZ_ne hZ_comp
      (u.preimage Sum.inr fun _ _ _ _ h ↦ Sum.inr.inj h)
      (u.preimage Sum.inl fun _ _ _ _ h ↦ Sum.inl.inj h)
    refine ⟨toConstructibleFamily F x, Set.mem_univ _, ?_⟩
    simp only [Set.mem_iInter]
    rintro (m | i) hidx
    · exact congrArg WithConstructibleTopology.toConstructible
        (hx_comp m (Finset.mem_preimage.mpr hidx))
    · exact hx_mem i (Finset.mem_preimage.mpr hidx)
  obtain ⟨x, -, hx_all⟩ :=
    (@isCompact_univ _ _ (compactSpace_constructibleFamily hF)).inter_iInter_nonempty t ht_cl hfip
  exact ⟨ofConstructibleFamily F x,
    fun {j} {i} a ↦ congrArg WithConstructibleTopology.ofConstructible
      (Set.mem_iInter.mp hx_all (Sum.inl ⟨j, i, a⟩)),
    fun i ↦ Set.mem_iInter.mp hx_all (Sum.inr i)⟩

end SpectralLimits
