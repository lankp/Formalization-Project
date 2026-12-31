/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/JacobsonPoints/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FiniteType.SpecField
public import SchemeTheory.MorphismsOfSchemes.FiniteTypePoint

/-!
# Finite type points of a scheme

A point `s` of a scheme `S` is a finite type point if `Spec κ(s) ⟶ S` is locally of finite type.

## Main definitions

* `AlgebraicGeometry.Scheme.finiteTypePoints`: the set of finite type points.

## Main results

* `AlgebraicGeometry.mapsTo_finiteTypePoints`: a morphism locally of finite type takes finite type
  points to finite type points.
* `AlgebraicGeometry.inter_finiteTypePoints_nonempty`: every nonempty locally closed subset has a
  finite type point.
* `AlgebraicGeometry.closure_inter_finiteTypePoints`: the finite type points of a closed subset are
  dense in it.

## References

* [Stacks Project, Tag 02J1](https://stacks.math.columbia.edu/tag/02J1)
* [Stacks Project, Tag 02J3](https://stacks.math.columbia.edu/tag/02J3)
* [Stacks Project, Tag 02J4](https://stacks.math.columbia.edu/tag/02J4)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory

universe u

/-- The set of finite type points of a scheme. -/
@[stacks 02J1 "finite_type_points_set"]
abbrev Scheme.finiteTypePoints (S : Scheme.{u}) : Set S :=
  {s | AlgebraicGeometry.IsFiniteTypePoint s}

/-- The point of a morphism `Spec k ⟶ S` locally of finite type, for a field `k`, is a finite type
point. -/
private lemma isFiniteTypePoint_of_locallyOfFiniteType_specField
    {k : Type u} [Field k] {S : Scheme.{u}} (g : Spec (.of k) ⟶ S)
    (hg : LocallyOfFiniteType g) :
    AlgebraicGeometry.IsFiniteTypePoint
      ((Scheme.SpecToEquivOfField k S) g).1 := by
  let s := ((Scheme.SpecToEquivOfField k S) g).1
  let k' : Type u := IsLocalRing.ResidueField (S.presheaf.stalk s)
  let g' : Spec (.of k') ⟶ S := S.fromSpecResidueField s
  have hg' : (Scheme.SpecToEquivOfField k' S) g' =
      ⟨s, CommRingCat.ofHom (RingHom.id k')⟩ := by
    apply (Scheme.SpecToEquivOfField k' S).symm.injective
    rw [(Scheme.SpecToEquivOfField k' S).symm_apply_apply]
    change g' = Spec.map (𝟙 (.of k')) ≫ S.fromSpecResidueField s
    rw [Spec.map_id]
    exact (Category.id_comp _).symm
  apply ((finiteType_specField_tfae g').out 4 1).mp
  obtain ⟨U, hU, x, hx, hxc, hfin⟩ :=
    ((finiteType_specField_tfae g).out 2 4).mp hg
  refine ⟨U, ?_, x, ?_, hxc, ?_⟩
  · refine (Scheme.preimage_eq_top_of_closedPoint_mem g' ?_).ge
    change ((Scheme.SpecToEquivOfField k' S) g').1 ∈ U.1
    rw [hg', ← hx]
    exact x.property
  · simpa only [hg'] using hx
  · change let q := (Scheme.SpecToEquivOfField k' S) g'
      let := q.2.hom.toAlgebra
      Module.Finite (S.residueField q.1) k'
    rw [hg']
    change Module.Finite k' k'
    infer_instance

/-- A morphism locally of finite type takes finite type points to finite type points ([Stacks, Tag
02J3]). -/
@[stacks 02J3]
theorem mapsTo_finiteTypePoints {T S : Scheme.{u}} (f : T ⟶ S)
    [LocallyOfFiniteType f] :
    Set.MapsTo f.base T.finiteTypePoints S.finiteTypePoints := by
  intro t ht
  have : LocallyOfFiniteType (T.fromSpecResidueField t) := ht.1
  have h := isFiniteTypePoint_of_locallyOfFiniteType_specField (T.fromSpecResidueField t ≫ f)
      (AlgebraicGeometry.locallyOfFiniteType_comp (hf := ht.1) (hg := inferInstance) _ _)
  have heq : ((Scheme.SpecToEquivOfField (T.residueField t) S)
      (T.fromSpecResidueField t ≫ f)).1 = f t := by
    change f (T.fromSpecResidueField t (IsLocalRing.closedPoint (T.residueField t))) = f t
    congr 1
    exact Scheme.fromSpecResidueField_apply t _
  change AlgebraicGeometry.IsFiniteTypePoint (f t)
  rwa [← heq]

/-- A point that is closed in an affine open is a finite type point. -/
private theorem finiteTypePoint_of_closed_in_affineOpen {S : Scheme.{u}} {x : S}
    {U : S.Opens} (hU : IsAffineOpen U) (hx : x ∈ U)
    (hclosed : IsClosed ({⟨x, hx⟩} : Set (↑U))) :
    AlgebraicGeometry.IsFiniteTypePoint x := by
  let f := S.fromSpecResidueField x
  have hspec : (Scheme.SpecToEquivOfField (S.residueField x) S) f =
      ⟨x, CommRingCat.ofHom (RingHom.id (S.residueField x))⟩ := by
    apply (Scheme.SpecToEquivOfField (S.residueField x) S).symm.injective
    rw [(Scheme.SpecToEquivOfField (S.residueField x) S).symm_apply_apply]
    change f = Spec.map (𝟙 (.of (S.residueField x))) ≫ S.fromSpecResidueField x
    rw [Spec.map_id, Category.id_comp]
  have hcoord : ((Scheme.SpecToEquivOfField (S.residueField x) S) f).1 = x := by
    rw [hspec]
  have hclosedmem : f (IsLocalRing.closedPoint (S.residueField x)) ∈ U := by
    change ((Scheme.SpecToEquivOfField (S.residueField x) S) f).1 ∈ U
    rw [hspec]
    exact hx
  have hpre : (⊤ : (Spec (.of (S.residueField x))).Opens) ≤ f ⁻¹ᵁ U :=
    (Scheme.preimage_eq_top_of_closedPoint_mem f hclosedmem).ge
  apply ((finiteType_specField_tfae f).out 4 1).mp
  refine ⟨⟨U, hU⟩, hpre, ⟨x, hx⟩, hcoord.symm, hclosed, ?_⟩
  change let q := (Scheme.SpecToEquivOfField (S.residueField x) S) f
    let := q.2.hom.toAlgebra
    Module.Finite (S.residueField q.1) (S.residueField x)
  rw [hspec]
  change Module.Finite (S.residueField x) (S.residueField x)
  infer_instance

/-- Every point of an affine open `V` specializes to a closed point of `V`. -/
private theorem exists_specializes_isClosed_singleton {S : Scheme.{u}} {V : S.Opens}
    (hV : IsAffineOpen V) (x : V) : ∃ y : V, x ⤳ y ∧ IsClosed ({y} : Set V) := by
  have : CompactSpace (V : Set S) := isCompact_iff_compactSpace.mp hV.isCompact
  obtain ⟨y, hy, hcl⟩ := (isClosed_closure (X := (V : Set S)) (s := {x})).exists_closed_singleton
    (closure_nonempty_iff.mpr (Set.singleton_nonempty x))
  exact ⟨y, specializes_iff_mem_closure.mpr hy, hcl⟩

/-- Every nonempty locally closed subset of a scheme contains a finite type point ([Stacks, Tag
02J4]). -/
@[stacks 02J4 "locally closed subsets"]
theorem inter_finiteTypePoints_nonempty {S : Scheme.{u}} {T : Set S}
    (hT : IsLocallyClosed T) (hne : T.Nonempty) :
    (T ∩ S.finiteTypePoints).Nonempty := by
  obtain ⟨U, hU, hTU⟩ := ((isLocallyClosed_tfae T).out 1 5).mp hT
  obtain ⟨x, hxT⟩ := hne
  have hxT' : x ∈ U ∩ closure T := hTU ▸ hxT
  have hxU : x ∈ U := hxT'.1
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open hxU hU
  obtain ⟨yv, hspecV, hyclosed⟩ := exists_specializes_isClosed_singleton hV ⟨x, hxV⟩
  have hspecS : x ⤳ (yv : S) := hspecV.map continuous_subtype_val
  have hyclosure : (yv : S) ∈ closure T :=
    closure_mono (Set.singleton_subset_iff.mpr hxT)
      (specializes_iff_mem_closure.mp hspecS)
  have hyT : (yv : S) ∈ T := by
    rw [hTU]
    exact ⟨hVU yv.property, hyclosure⟩
  exact ⟨yv, hyT, finiteTypePoint_of_closed_in_affineOpen hV yv.property hyclosed⟩

/-- The finite type points of a closed subset are dense in it ([Stacks, Tag 02J4]). -/
@[stacks 02J4 "closed subsets"]
theorem closure_inter_finiteTypePoints {S : Scheme.{u}} {T : Set S}
    (hT : IsClosed T) : closure (T ∩ S.finiteTypePoints) = T := by
  apply Set.Subset.antisymm
  · exact closure_minimal Set.inter_subset_left hT
  · intro x hxT
    rw [mem_closure_iff]
    intro U hU hxU
    have hTloc : IsLocallyClosed T :=
      ⟨Set.univ, T, isOpen_univ, hT, by ext y; simp⟩
    have hUloc : IsLocallyClosed U :=
      ⟨U, Set.univ, hU, isClosed_univ, by ext y; simp⟩
    obtain ⟨y, hy⟩ := inter_finiteTypePoints_nonempty (hTloc.inter hUloc)
      ⟨x, ⟨hxT, hxU⟩⟩
    exact ⟨y, hy.1.2, hy.1.1, hy.2⟩

end AlgebraicGeometry
