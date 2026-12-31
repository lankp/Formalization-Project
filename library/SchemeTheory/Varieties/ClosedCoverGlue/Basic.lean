/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedCoverGlue/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Sites.LocalProperties
public import Mathlib.Topology.DiscreteSubset
public import Preliminaries.Categories.Limits.SigmaDesc
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyTrivialInvertible.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Sheaf
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.Glueing.AlgebraicStructure
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf
public import Preliminaries.Topology.Irreducible.DisjointComponentLocus
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Local
public import SchemeTheory.MorphismsOfSchemes.FiniteCoproduct
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeTFAE
public import SchemeTheory.Varieties.PicSurjectiveFinite.Basic

/-!
# Finite closed covers with discrete overlaps

Let `f i : Z i ⟶ X` be finitely many closed immersions that cover `X` as a set. The overlap locus is
the union of the intersections of two distinct members. It is closed, and discrete if the
intersections are; away from it `X` is locally a single member of the cover if `X` is reduced.
Modules on the `Z i` give a module on the coproduct `∐ Z`, which is locally free of rank one if they
are invertible.

## Main definitions

* `DCAG.ClosedCoverGlue.overlapLocus`: the overlap locus of a family of morphisms.
* `DCAG.ClosedCoverGlue.moduleOnSchemeSigma`: the module on `∐ Z` given by modules on the `Z i`.

## Main results

* `DCAG.ClosedCoverGlue.exists_open_neighborhood_isIso_component_of_not_overlap`: around a point
  outside the overlap locus one member of the cover is an isomorphism and the others are empty.
* `DCAG.ClosedCoverGlue.moduleOnSchemeSigma_exists_local_free`: the module on `∐ Z` given by
  invertible modules is locally free of rank one.

## References

* [Stacks Project, Tag 09NE](https://stacks.math.columbia.edu/tag/09NE)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u v

namespace DCAG.ClosedCoverGlue

/-- An invertible module on a scheme, in the sense of `AlgebraicGeometry.SheafOfModules`, is
invertible in the sense of `DCAG.SheafOfModules`. -/
instance isInvertible_stacks_of_isInvertible (Y : Scheme.{u}) (L : Y.Modules)
    [DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] :
    DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
      (structureSheafRing Y.toRingedSpace).property L := ‹_›

/-- The equivalence between modules over the restriction of `𝒪_X` to an open `U` and modules on the
scheme `U` takes free modules to free modules. -/
noncomputable def freeOverEquivIso {X : Scheme.{u}} (U : X.Opens) (I : Type u) :
    SheafOfModules.free (R := U.toScheme.ringCatSheaf) I ≅
      (Scheme.Modules.overEquiv U).functor.obj
        (SheafOfModules.free (R := X.ringCatSheaf.over U) I) := by
  let F := (Scheme.Modules.overEquiv U).functor
  have : PreservesColimitsOfShape.{u, u} (Discrete I) F :=
    Functor.instPreservesColimitsOfShapeOfIsLeftAdjoint.{u, u, u, u + 1, u, u + 1} F
  exact @SheafOfModules.mapFreeIso _ _ _ _ _ _ _ _ _ _ _ _ F I this (Iso.refl _)

/-- The overlap locus of a family of morphisms into `X`: the union of the intersections of the
images of two distinct members. -/
def overlapLocus {ι : Type v} (X : Scheme.{u}) (Z : ι → Scheme.{u})
    (f : ∀ i, Z i ⟶ X) : Set X :=
  ⋃ p ∈ {p : ι × ι | p.1 ≠ p.2}, Set.range (f p.1) ∩ Set.range (f p.2)

/-- The overlap locus of a finite family of closed immersions is discrete if the intersections of
two distinct members are. -/
theorem overlapLocus_discrete {ι : Type v} [Finite ι] (X : Scheme.{u})
    (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X) [∀ i, IsClosedImmersion (f i)]
    (hdiscrete : ∀ i j, i ≠ j → DiscreteTopology
      (↥(Set.range (f i) ∩ Set.range (f j) : Set X))) :
    DiscreteTopology (overlapLocus X Z f) := by
  rw [← isDiscrete_iff_discreteTopology]
  apply IsDiscrete.biUnion (I := {p : ι × ι | p.1 ≠ p.2})
  · exact Set.toFinite _
  · rintro ⟨i, j⟩ hp
    exact isDiscrete_iff_discreteTopology.mpr (hdiscrete i j hp)
  · rintro ⟨i, j⟩ hp
    exact (f i).isClosedEmbedding.isClosed_range.inter (f j).isClosedEmbedding.isClosed_range

/-- The overlap locus is the complement of the set of points that lie on at most one image. -/
theorem overlapLocus_eq_compl_disjointLocus {ι : Type v} (X : Scheme.{u})
    (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X) :
    overlapLocus X Z f =
      (DCAG.Topology.Irreducible.disjointLocus fun i ↦ Set.range (f i))ᶜ := by
  ext x
  simp only [overlapLocus, Set.mem_iUnion, Set.mem_compl_iff,
    DCAG.Topology.Irreducible.mem_disjointLocus, not_forall, not_not,
    Set.mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨p, hp, hx⟩ ↦ ⟨p.1, p.2, hp, hx⟩, fun ⟨i, j, hij, hx⟩ ↦ ⟨(i, j), hij, hx⟩⟩

/-- The overlap locus of a finite family of closed immersions is closed. -/
theorem overlapLocus_closed {ι : Type v} [Finite ι] (X : Scheme.{u})
    (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X) [∀ i, IsClosedImmersion (f i)] :
    IsClosed (overlapLocus X Z f) := by
  rw [overlapLocus_eq_compl_disjointLocus, isClosed_compl_iff]
  exact DCAG.Topology.Irreducible.isOpen_disjointLocus fun i ↦
    (f i).isClosedEmbedding.isClosed_range

/-- The complement of the complement of the overlap locus is discrete if the intersections of two
distinct members are. -/
theorem overlapComplement_discrete {ι : Type v} [Finite ι] (X : Scheme.{u})
    (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X) [∀ i, IsClosedImmersion (f i)]
    (hdiscrete : ∀ i j, i ≠ j → DiscreteTopology
      (↥(Set.range (f i) ∩ Set.range (f j) : Set X))) :
    let U : X.Opens := ⟨(overlapLocus X Z f)ᶜ, (overlapLocus_closed X Z f).isOpen_compl⟩
    DiscreteTopology (Uᶜ : Set X) := by
  intro U
  have hU : (Uᶜ : Set X) = overlapLocus X Z f := compl_compl _
  exact hU ▸ overlapLocus_discrete X Z f hdiscrete

/-- A point outside the overlap locus of a cover lies on exactly one member. -/
theorem existsUnique_mem_range_of_not_overlap {ι : Type v} (X : Scheme.{u})
    (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X)
    (hcover : ∀ x : X, ∃ i z, f i z = x) {x : X}
    (hx : x ∉ overlapLocus X Z f) : ∃! i, x ∈ Set.range (f i) := by
  obtain ⟨i, hi⟩ := hcover x
  refine ⟨i, hi, fun j hj ↦ by_contra fun hij ↦ hx ?_⟩
  exact Set.mem_biUnion (x := (i, j)) (Ne.symm hij) ⟨hi, hj⟩

/-- Let `V i` be opens of the members of a finite closed cover that contain every point over a
subset `T` of `X`.  Then `T` has an open neighbourhood whose preimages lie in the `V i`. -/
theorem exists_open_preimage_le {ι : Type v} [Finite ι]
    (X : Scheme.{u}) (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X)
    [∀ i, IsClosedImmersion (f i)] {T : Set X} (V : ∀ i, (Z i).Opens)
    (hV : ∀ i (z : Z i), f i z ∈ T → z ∈ V i) :
    ∃ U : X.Opens, T ⊆ U ∧ ∀ i, f i ⁻¹ᵁ U ≤ V i := by
  have hC : IsClosed (⋃ i, f i '' (V i : Set (Z i))ᶜ) := isClosed_iUnion_of_finite fun i ↦
    (f i).isClosedEmbedding.isClosedMap _ (V i).isOpen.isClosed_compl
  refine ⟨⟨_, hC.isOpen_compl⟩, fun x hx hxC ↦ ?_, fun i z hz ↦ by_contra fun hzV ↦ ?_⟩
  · obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hxC
    exact hz (hV i z hx)
  · exact hz (Set.mem_iUnion.mpr ⟨i, z, hzV, rfl⟩)

/-- Let `s i` be sections of modules on the members that do not vanish at the points lying on
another member. Then `s i` does not vanish at the points of `Z i` over the overlap locus. -/
theorem nonvanishing_of_mem_overlap {ι : Type v} (X : Scheme.{u})
    (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X)
    (L : ∀ i, (Z i).Modules) (s : ∀ i, (L i).sections)
    (hs : ∀ i j, i ≠ j → ∀ z : Z i,
      (f i) z ∈ Set.range (f j) →
        z ∈ DCAG.SheafOfModules.nonvanishingLocus (X := (Z i).toRingedSpace) (L i) (s i))
    {i : ι} {z : Z i} (hz : (f i) z ∈ overlapLocus X Z f) :
    z ∈ DCAG.SheafOfModules.nonvanishingLocus (X := (Z i).toRingedSpace) (L i) (s i) := by
  obtain ⟨⟨j, k⟩, hjk, hj, hk⟩ := Set.mem_iUnion₂.mp hz
  by_cases hi : i = j
  · exact hs i k (hi ▸ hjk) z hk
  · exact hs i j hi z hj

/-- Let `X` be reduced.  A point outside the overlap locus of a finite closed cover has an open
neighbourhood over which one member is an isomorphism and the others are empty. -/
theorem exists_open_neighborhood_isIso_component_of_not_overlap
    {ι : Type v} [Finite ι] (X : Scheme.{u}) [IsReduced X] (Z : ι → Scheme.{u})
    (f : ∀ i, Z i ⟶ X) [∀ i, IsClosedImmersion (f i)]
    (hcover : ∀ x : X, ∃ i z, f i z = x) {x : X}
    (hx : x ∉ overlapLocus X Z f) :
    ∃ (i : ι) (U : X.Opens), x ∈ U ∧ IsIso ((f i) ∣_ U) ∧
      ∀ j, j ≠ i → f j ⁻¹ᵁ U = ⊥ := by
  classical
  obtain ⟨i, -, huniq⟩ := existsUnique_mem_range_of_not_overlap X Z f hcover hx
  obtain ⟨U, hxU, hpre⟩ := exists_open_preimage_le X Z f (T := {x})
    (fun j ↦ if j = i then ⊤ else ⊥) fun j z hz ↦ by
      rw [ite_eq_left (huniq j ⟨z, hz⟩)]
      trivial
  have hbot (j : ι) (hji : j ≠ i) : f j ⁻¹ᵁ U = ⊥ :=
    le_bot_iff.mp (by simpa [hji] using hpre j)
  refine ⟨i, U, hxU rfl, ?_, hbot⟩
  have : Surjective ((f i) ∣_ U) := ⟨fun y ↦ by
    obtain ⟨j, z, hz⟩ := hcover y.1
    have hzU : z ∈ f j ⁻¹ᵁ U := by
      change f j z ∈ U
      exact hz ▸ y.2
    obtain rfl : j = i := by_contra fun hji ↦ by simp [hbot j hji] at hzU
    exact ⟨⟨z, hzU⟩, Subtype.ext ((morphismRestrict_base_coe (f j) U ⟨z, hzU⟩).trans hz)⟩⟩
  exact isIso_of_isClosedImmersion_of_surjective ((f i) ∣_ U)

/-- The morphism `∐ Z ⟶ X` given by the `f i` takes a point `z` of `Z i` to `f i z`. -/
private theorem sigmaDesc_sigmaι_apply {ι : Type v} [Small.{u} ι] {X : Scheme.{u}}
    (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X) (i : ι) (z : Z i) :
    Limits.Sigma.desc f (Limits.Sigma.ι Z i z) = f i z := by
  change (Limits.Sigma.ι Z i ≫ Limits.Sigma.desc f) z = _
  rw [Limits.Sigma.ι_comp_desc]

/-- If `X` is covered by the images of open immersions `f i : Z i ⟶ X` and these are pairwise
disjoint, then `∐ Z ⟶ X` is an isomorphism. -/
theorem isIso_sigmaDesc_of_disjointOpenCover {ι : Type v} [Small.{u} ι]
    {X : Scheme.{u}} (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X)
    [∀ i, IsOpenImmersion (f i)]
    (hdisjoint : Pairwise (Function.onFun Disjoint (fun i ↦ Set.range ⇑(f i))))
    (hcover : ∀ x : X, ∃ i z, f i z = x) : IsIso (Limits.Sigma.desc f) := by
  have hopen : IsOpenImmersion (Limits.Sigma.desc f) := isOpenImmersion_sigmaDesc Z f hdisjoint
  have hsurjective : Surjective (Limits.Sigma.desc f) := by
    constructor
    intro x
    obtain ⟨i, z, rfl⟩ := hcover x
    exact ⟨Limits.Sigma.ι Z i z, sigmaDesc_sigmaι_apply Z f i z⟩
  exact (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨hopen, hsurjective⟩

/-- Every member of a finite cover of a space by pairwise disjoint closed sets is open. -/
theorem isOpen_of_finite_disjoint_closed_cover_piece {ι : Type v} [Finite ι]
    {α : Type u} [TopologicalSpace α] (S : ι → Set α)
    (hclosed : ∀ i, IsClosed (S i))
    (hdisjoint : Pairwise (Function.onFun Disjoint S))
    (hcover : (⋃ i, S i) = Set.univ) (i : ι) : IsOpen (S i) := by
  have hcompl : (S i)ᶜ = ⋃ j : {j : ι // j ≠ i}, S j.1 := by
    ext x
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover ▸ Set.mem_univ x)
    refine ⟨fun hx ↦ Set.mem_iUnion.mpr ⟨⟨j, fun h ↦ hx (h ▸ hj)⟩, hj⟩, fun hx hxi ↦ ?_⟩
    obtain ⟨⟨k, hk⟩, hxk⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_right.mp (hdisjoint hk) hxi hxk
  rw [← isClosed_compl_iff, hcompl]
  exact isClosed_iUnion_of_finite fun j ↦ hclosed j.1

/-- Every point of a finite coproduct of schemes lies on one of the summands. -/
theorem exists_component_point_of_sigma {ι : Type v} [Finite ι] [Small.{u} ι]
    (Z : ι → Scheme.{u}) (x : ↥(∐ Z)) : ∃ i z, Limits.Sigma.ι Z i z = x := by
  classical
  let e : ι ≃ Shrink.{u} ι := equivShrink.{u} ι
  let Z' : Shrink.{u} ι → Scheme.{u} := fun i ↦ Z (e.symm i)
  let E : (∐ Z') ≅ ∐ Z := Limits.Sigma.reindex e.symm Z
  have hι (i : Shrink.{u} ι) :
      Limits.Sigma.ι Z' i ≫ E.hom = Limits.Sigma.ι Z (e.symm i) := by
    change Limits.Sigma.ι (Z ∘ e.symm) i ≫ (Limits.Sigma.reindex e.symm Z).hom = _
    exact Limits.Sigma.ι_reindex_hom e.symm Z i
  obtain ⟨p, hp⟩ := (sigmaMk Z').surjective (E.inv x)
  rcases p with ⟨i, z⟩
  refine ⟨e.symm i, z, ?_⟩
  rw [← hι i]
  simpa [sigmaMk_mk] using congrArg E.hom hp

/-- For an open immersion `f : Y ⟶ X` and a module `M` on `Y` the module `f^* f_* M` is `M`. -/
noncomputable def pullbackPushforwardIso {Y X : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] (M : Y.Modules) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pushforward f).obj M) ≅ M :=
  ((Scheme.Modules.restrictFunctorIsoPullback f).app
      ((Scheme.Modules.pushforward f).obj M)).symm ≪≫
    (Scheme.Modules.restrictFunctorAdjCounitIso f).app M

/-- A module is zero if its sections over every open are. -/
theorem isZero_of_subsingleton_sections {X : Scheme.{u}} (M : X.Modules)
    (h : ∀ U : X.Opens, Subsingleton Γ(M, U)) : IsZero M := by
  refine (IsZero.iff_id_eq_zero _).mpr (Scheme.Modules.hom_ext _ _ fun U ↦ ?_)
  ext x
  exact (h U).elim _ _

/-- Let `f : Y ⟶ X` be an open immersion and `g : Z ⟶ X` a morphism whose image does not meet that
of `f`. Then the restriction of `g_* M` along `f` is zero. -/
theorem restrict_pushforward_isZero_of_disjoint {Y Z X : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ X) [IsOpenImmersion f]
    (hdisjoint : Disjoint (Set.range ⇑f) (Set.range ⇑g)) (M : Z.Modules) :
    Limits.IsZero
      ((Scheme.Modules.restrictFunctor f).obj ((Scheme.Modules.pushforward g).obj M)) := by
  refine isZero_of_subsingleton_sections _ fun V ↦ ?_
  have hpre : g ⁻¹ᵁ (f ''ᵁ V) = ⊥ := by
    refine le_bot_iff.mp fun z hz ↦ ?_
    obtain ⟨y, -, hy⟩ := hz
    exact Set.disjoint_left.mp hdisjoint ⟨y, rfl⟩ ⟨z, hy.symm⟩
  rw [Scheme.Modules.restrict_obj, Scheme.Modules.pushforward_obj_obj, hpre]
  exact Module.subsingleton Γ(Z, (⊥ : Z.Opens)) _

/-- The module on `∐ Z` given by modules `L i` on the `Z i`: the coproduct of their direct images.
-/
noncomputable def moduleOnSchemeSigma {ι : Type v} [Finite ι] [Small.{u} ι]
    (Z : ι → Scheme.{u}) (L : ∀ i, (Z i).Modules) : (∐ Z).Modules :=
  ∐ fun i ↦ (Scheme.Modules.pushforward (Limits.Sigma.ι Z i)).obj (L i)

/-- The restriction of `moduleOnSchemeSigma Z L` to the `i`-th summand is `L i`. -/
noncomputable def pullbackModuleOnSchemeSigmaIso {ι : Type v} [Finite ι]
    [Small.{u} ι] (Z : ι → Scheme.{u}) (L : ∀ i, (Z i).Modules) (i : ι) :
    (Scheme.Modules.pullback (Limits.Sigma.ι Z i)).obj (moduleOnSchemeSigma Z L) ≅ L i := by
  classical
  let A (j : ι) : (∐ Z).Modules := (Scheme.Modules.pushforward (Limits.Sigma.ι Z j)).obj (L j)
  let F := Scheme.Modules.pullback (Limits.Sigma.ι Z i)
  have hzero (j : ι) (hji : j ≠ i) : IsZero (F.obj (A j)) := by
    have hdisjoint : Disjoint (Set.range (Limits.Sigma.ι Z i))
        (Set.range (Limits.Sigma.ι Z j)) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
      exact hji (congrArg Sigma.fst ((sigmaι_eq_iff Z j i z y).mp hz))
    exact (restrict_pushforward_isZero_of_disjoint _ _ hdisjoint (L j)).of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback (Limits.Sigma.ι Z i)).app (A j)).symm
  have hπ : IsIso (F.map (Limits.Sigma.π A i)) := by
    refine isIso_map_sigmaDesc_of_isZero F A i hzero _ ?_
    rw [Function.update_self]
    infer_instance
  exact @asIso _ _ _ _ _ hπ ≪≫
    pullbackPushforwardIso (Limits.Sigma.ι Z i) (L i)

/-- Let the restriction of `M` along an open immersion `k : T ⟶ X` be isomorphic to the restriction
of an invertible module along an open immersion `g : T ⟶ Y`.  Then `M` is trivial on an open
neighbourhood of `k z`, for every point `z` of `T`. -/
theorem exists_trivialization_of_local_comparison {X Y T : Scheme.{u}}
    (k : T ⟶ X) (g : T ⟶ Y) [IsOpenImmersion k] [IsOpenImmersion g]
    (M : X.Modules) (L : Y.Modules)
    [DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (e : M.restrict k ≅ L.restrict g) (z : T) :
    ∃ U : X.Opens, k z ∈ U ∧ Nonempty
      (M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) := by
  obtain ⟨V₀, hz, ⟨e₀⟩⟩ := InvertibleRankOneScheme.exists_mem_isoUnit_over Y L (g z)
  let V := g ⁻¹ᵁ V₀
  let h := g ∣_ V₀
  let eL : L.restrict V₀.ι ≅ SheafOfModules.unit V₀.toScheme.ringCatSheaf :=
    ((Scheme.Modules.overFunctorEquiv V₀).app L).symm ≪≫
      (Scheme.Modules.overEquiv V₀).functor.mapIso e₀
  let eS : (L.restrict g).restrict V.ι ≅ SheafOfModules.unit V.toScheme.ringCatSheaf :=
    ((Scheme.Modules.restrictFunctorComp V.ι g).app L).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr (morphismRestrict_ι g V₀).symm).app L ≪≫
      (Scheme.Modules.restrictFunctorComp h V₀.ι).app L ≪≫
      (Scheme.Modules.restrictFunctor h).mapIso eL ≪≫ Scheme.Modules.restrictUnitIso h
  let l := V.ι ≫ k
  let el : M.restrict l ≅ SheafOfModules.unit V.toScheme.ringCatSheaf :=
    (Scheme.Modules.restrictFunctorComp V.ι k).app M ≪≫
      (Scheme.Modules.restrictFunctor V.ι).mapIso e ≪≫ eS
  let U := l.opensRange
  let eU : M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
    ((Scheme.Modules.restrictFunctorCongr l.isoOpensRange_inv_comp).app M).symm ≪≫
      (Scheme.Modules.restrictFunctorComp l.isoOpensRange.inv l).app M ≪≫
      (Scheme.Modules.restrictFunctor l.isoOpensRange.inv).mapIso el ≪≫
      Scheme.Modules.restrictUnitIso l.isoOpensRange.inv
  exact ⟨U, ⟨⟨z, hz⟩, rfl⟩, ⟨eU⟩⟩

/-- If every `L i` is invertible, then `moduleOnSchemeSigma Z L` is free of rank one on an open
neighbourhood of each point. -/
theorem moduleOnSchemeSigma_exists_local_free
    {ι : Type v} [Finite ι] [Small.{u} ι]
    (Z : ι → Scheme.{u}) (L : ∀ i, (Z i).Modules)
    [∀ i, DCAG.SheafOfModules.IsInvertible (Z i).presheaf (Z i).ringCatSheaf.2 (L i)]
    (x : ↥(∐ Z)) :
    ∃ (U : (∐ Z).Opens) (_ : x ∈ U) (I : Type u),
      Nonempty ((moduleOnSchemeSigma Z L).restrict U.ι ≅ SheafOfModules.free I) ∧
      Nonempty (I ≃ Fin 1) := by
  obtain ⟨i, y, rfl⟩ := exists_component_point_of_sigma Z x
  let e : (moduleOnSchemeSigma Z L).restrict (Limits.Sigma.ι Z i) ≅ (L i).restrict (𝟙 (Z i)) :=
    (Scheme.Modules.restrictFunctorIsoPullback _).app _ ≪≫
      pullbackModuleOnSchemeSigmaIso Z L i ≪≫ (Scheme.Modules.restrictFunctorId.app (L i)).symm
  obtain ⟨U, hU, ⟨eU⟩⟩ := exists_trivialization_of_local_comparison _ _ _ (L i) e y
  exact ⟨U, hU, PUnit, ⟨eU ≪≫ (coproductUniqueIso fun _ : PUnit.{u + 1} ↦
    SheafOfModules.unit U.toScheme.ringCatSheaf).symm⟩, ⟨Equiv.ofUnique _ _⟩⟩

end DCAG.ClosedCoverGlue

end
