/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/Subgroups/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Closed and open subgroup schemes

A subgroup scheme of a group scheme over a base scheme `S` is a subscheme whose inclusion is
compatible with the group structure. Its inclusion may be a closed or an open immersion. A
closed or open subscheme of a group scheme is a subgroup scheme precisely when the identity,
the multiplication on its self-product over the base, and the inverse all factor through the
subscheme.

## Main definitions

* `AlgebraicGeometry.ClosedSubgroupScheme` bundles a group scheme with a closed-immersion
  homomorphism into a given group scheme.
* `AlgebraicGeometry.OpenSubgroupScheme` is the corresponding notion for an open immersion.

## Main results

* `AlgebraicGeometry.isClosedSubgroupScheme_iff_factor` is the factorization criterion in the
  closed case.
* `AlgebraicGeometry.isOpenSubgroupScheme_iff_factor` is the factorization criterion in the
  open case.

## References

* [Stacks Project, Tag 047D](https://stacks.math.columbia.edu/tag/047D)
* [Stacks Project, Tag 0G8L](https://stacks.math.columbia.edu/tag/0G8L)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A closed subgroup scheme of `G` over `S`. -/
@[stacks 047D "part (1)"]
structure ClosedSubgroupScheme {S : Scheme.{u}} (G : Grp (Over S)) where
  /-- The subgroup scheme as a group object over the base. -/
  carrier : Grp (Over S)
  /-- The inclusion, compatible with the group-scheme structure. -/
  ι : carrier ⟶ G
  /-- The underlying inclusion is a closed immersion of schemes. -/
  isClosedImmersion : IsClosedImmersion ι.hom.hom.left

/-- An open subgroup scheme of `G` over `S`. -/
@[stacks 047D "part (2)"]
structure OpenSubgroupScheme {S : Scheme.{u}} (G : Grp (Over S)) where
  /-- The subgroup scheme as a group object over the base. -/
  carrier : Grp (Over S)
  /-- The inclusion, compatible with the group-scheme structure. -/
  ι : carrier ⟶ G
  /-- The underlying inclusion is an open immersion of schemes. -/
  isOpenImmersion : IsOpenImmersion ι.hom.hom.left

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
  CategoryTheory.MonObj CategoryTheory.GrpObj

/-- A monomorphism into a group object carries a group-object structure as soon as the identity,
the multiplication and the inverse factor through it. -/
@[instance_reducible]
private def groupObjectOfFactors {C : Type u} [Category C] [CartesianMonoidalCategory C]
    (G : Grp C) (H : C) (j : H ⟶ G.X)
    [Mono j] (e : 𝟙_ C ⟶ H) (m : H ⊗ H ⟶ H) (i : H ⟶ H)
    (he : e ≫ j = η[G.X])
    (hm : m ≫ j = (j ⊗ₘ j) ≫ μ[G.X])
    (hi : i ≫ j = j ≫ ι[G.X]) : GrpObj H where
  one := e
  mul := m
  one_mul := by
    rw [← cancel_mono j, Category.assoc, hm, whiskerRight_comp_tensorHom_assoc, he, one_mul_hom]
  mul_one := by
    rw [← cancel_mono j, Category.assoc, hm, whiskerLeft_comp_tensorHom_assoc, he, mul_one_hom]
  mul_assoc := by
    rw [← cancel_mono j]
    simp only [Category.assoc, hm, whiskerRight_comp_tensorHom_assoc,
      whiskerLeft_comp_tensorHom_assoc]
    rw [← tensorHom_comp_whiskerRight_assoc, MonObj.mul_assoc, associator_naturality_assoc,
      tensorHom_comp_whiskerLeft_assoc]
  inv := i
  left_inv := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, hm, he, lift_map_assoc, hi,
      Category.id_comp, lift_comp_inv_left]
  right_inv := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, hm, he, lift_map_assoc, hi,
      Category.id_comp, lift_comp_inv_right]

/-- A monomorphism `j` into a group scheme is the inclusion of a subgroup scheme with property `P`
of the underlying morphism iff the identity, multiplication and inverse factor through it. -/
private theorem exists_subgroup_iff_factor {S : Scheme.{u}} (G : Grp (Over S)) {H : Over S}
    (j : H ⟶ G.X) [Mono j] (P : ∀ {X Y : Scheme.{u}}, (X ⟶ Y) → Prop) (hP : P j.left) :
    (∃ (K : Grp (Over S)) (f : K ⟶ G), P f.hom.hom.left ∧
      ∃ e : H ≅ K.X, j = e.hom ≫ f.hom.hom) ↔
      ((∃ e : 𝟙_ (Over S) ⟶ H, e ≫ j = η[G.X]) ∧
       (∃ m : H ⊗ H ⟶ H, m ≫ j = (j ⊗ₘ j) ≫ μ[G.X]) ∧
       (∃ i : H ⟶ H, i ≫ j = j ≫ ι[G.X])) := by
  constructor
  · rintro ⟨K, f, -, e, hj⟩
    refine ⟨⟨η[K.X] ≫ e.inv, ?_⟩, ⟨(e.hom ⊗ₘ e.hom) ≫ μ[K.X] ≫ e.inv, ?_⟩,
      ⟨e.hom ≫ ι[K.X] ≫ e.inv, ?_⟩⟩ <;> simp [Category.assoc, hj]
  · rintro ⟨⟨e, he⟩, ⟨m, hm⟩, ⟨i, hi⟩⟩
    let : GrpObj H := groupObjectOfFactors G H j e m i he hm hi
    have : IsMonHom j := ⟨he, hm⟩
    exact ⟨Grp.mk H, Grp.homMk j, hP, Iso.refl H, rfl⟩

/-- The factorization criterion for a closed subscheme to be a subgroup scheme. -/
@[stacks 0G8L "part (1)"]
theorem isClosedSubgroupScheme_iff_factor {S : Scheme.{u}}
    (G : Grp (Over S)) {H : Over S} (j : H ⟶ G.X)
    [AlgebraicGeometry.IsClosedImmersion j.left] :
    (∃ K : ClosedSubgroupScheme G,
      ∃ e : H ≅ K.carrier.X, j = e.hom ≫ K.ι.hom.hom) ↔
      ((∃ e : 𝟙_ (Over S) ⟶ H, e ≫ j = η[G.X]) ∧
       (∃ m : H ⊗ H ⟶ H, m ≫ j = (j ⊗ₘ j) ≫ μ[G.X]) ∧
       (∃ i : H ⟶ H, i ≫ j = j ≫ ι[G.X])) := by
  have : Mono j := Over.mono_of_mono_left j
  rw [← exists_subgroup_iff_factor G j @IsClosedImmersion inferInstance]
  exact ⟨fun ⟨K, e, hj⟩ ↦ ⟨K.carrier, K.ι, K.isClosedImmersion, e, hj⟩,
    fun ⟨K, f, hf, e, hj⟩ ↦ ⟨⟨K, f, hf⟩, e, hj⟩⟩

/-- The factorization criterion for an open subscheme to be a subgroup scheme. -/
@[stacks 0G8L "part (2)"]
theorem isOpenSubgroupScheme_iff_factor {S : Scheme.{u}}
    (G : Grp (Over S)) {H : Over S} (j : H ⟶ G.X)
    [AlgebraicGeometry.IsOpenImmersion j.left] :
    (∃ K : OpenSubgroupScheme G,
      ∃ e : H ≅ K.carrier.X, j = e.hom ≫ K.ι.hom.hom) ↔
      ((∃ e : 𝟙_ (Over S) ⟶ H, e ≫ j = η[G.X]) ∧
       (∃ m : H ⊗ H ⟶ H, m ≫ j = (j ⊗ₘ j) ≫ μ[G.X]) ∧
       (∃ i : H ⟶ H, i ≫ j = j ≫ ι[G.X])) := by
  have : Mono j := Over.mono_of_mono_left j
  rw [← exists_subgroup_iff_factor G j @IsOpenImmersion inferInstance]
  exact ⟨fun ⟨K, e, hj⟩ ↦ ⟨K.carrier, K.ι, K.isOpenImmersion, e, hj⟩,
    fun ⟨K, f, hf, e, hj⟩ ↦ ⟨⟨K, f, hf⟩, e, hj⟩⟩

end AlgebraicGeometry
