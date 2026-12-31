/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnitAndCounitIsomorphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; docstrings; one tag for each part
of a result; shorter proofs.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.Quotient
import Preliminaries.Tags.StacksAttribute

/-!
# The objects at which the unit or the counit of an adjunction is an isomorphism

Let `F ⊣ G` be an adjunction.  The objects at which the unit is an isomorphism form a full
subcategory on which `F` is fully faithful, and the objects at which the counit is an isomorphism
form one on which `G` is fully faithful.  Both are closed under direct summands.  For an adjunction
of triangulated functors both are triangulated subcategories.

## Main definitions

* `CategoryTheory.Adjunction.unitIsIso`, `CategoryTheory.Adjunction.counitIsIso`: the two
  properties of objects.
* `CategoryTheory.Adjunction.fullyFaithfulιCompLeftAdjointOfLE`,
  `CategoryTheory.Adjunction.fullyFaithfulιCompRightAdjointOfLE`: the functors are fully faithful on
  every full subcategory of such objects.

## Main results

* `CategoryTheory.Adjunction.unitIsIso_isTriangulated`,
  `CategoryTheory.Adjunction.counitIsIso_isTriangulated`: the subcategories are triangulated.

## References

* [Stacks Project, Tag 0D7Q](https://stacks.math.columbia.edu/tag/0D7Q)
* [Stacks Project, Tag 0D7R](https://stacks.math.columbia.edu/tag/0D7R)
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

open Limits ObjectProperty Pretriangulated

section

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- The objects `K` at which the unit `K ⟶ G (F K)` of an adjunction `F ⊣ G` is an isomorphism. -/
def unitIsIso : ObjectProperty C := fun K ↦ IsIso (adj.unit.app K)

/-- The objects `K` at which the counit `F (G K) ⟶ K` of an adjunction `F ⊣ G` is an isomorphism. -/
def counitIsIso : ObjectProperty D := fun K ↦ IsIso (adj.counit.app K)

/-- If the unit is an isomorphism at `K`, then the counit is one at `F K`. -/
lemma isIso_counit_app_obj_of_isIso_unit_app (K : C) (hK : IsIso (adj.unit.app K)) :
    IsIso (adj.counit.app (F.obj K)) :=
  have : IsIso (F.map (adj.unit.app K) ≫ adj.counit.app (F.obj K)) := by
    rw [adj.left_triangle_components K]
    exact IsIso.id _
  IsIso.of_isIso_comp_left (F.map (adj.unit.app K)) (adj.counit.app (F.obj K))

/-- The objects at which the unit is an isomorphism are closed under direct summands. -/
instance unitIsIso_isStableUnderRetracts : adj.unitIsIso.IsStableUnderRetracts where
  of_retract h hY :=
    MorphismProperty.of_retract (P := MorphismProperty.isomorphisms C)
      (NatTrans.retractArrowApp adj.unit h) hY

/-- The objects at which the counit is an isomorphism are closed under direct summands. -/
instance counitIsIso_isStableUnderRetracts : adj.counitIsIso.IsStableUnderRetracts where
  of_retract h hY :=
    MorphismProperty.of_retract (P := MorphismProperty.isomorphisms D)
      (NatTrans.retractArrowApp adj.counit h) hY

/-- **The unit subcategory is strictly full**: it is closed under isomorphisms, by naturality
of the unit. -/
@[stacks 0D7Q "variant: the unit subcategory is strictly full, for an arbitrary adjunction F ⊣ G; \
the tag, for the
derived adjunction Lf^* ⊣ Rf_* of a morphism of ringed topoi, is
DCAG.Cohomology.CohomologicalDescent.unitIsIso_saturated_triangulated_fullyFaithful"]
lemma isClosedUnderIsomorphisms_unitIsIso : adj.unitIsIso.IsClosedUnderIsomorphisms :=
  DCAG.DerivedCategoryComparisons.isIso_app_isClosedUnderIsomorphisms adj.unit

/-- **The counit subcategory is strictly full**: it is closed under isomorphisms, by naturality
of the counit. -/
@[stacks 0D7R "variant: the counit subcategory is strictly full, for an arbitrary adjunction F ⊣ \
G; the tag, for the
derived adjunction Lf^* ⊣ Rf_* of a morphism of ringed topoi, is
DCAG.Cohomology.CohomologicalDescent.counitIsIso_saturated_triangulated_fullyFaithful"]
lemma isClosedUnderIsomorphisms_counitIsIso : adj.counitIsIso.IsClosedUnderIsomorphisms :=
  DCAG.DerivedCategoryComparisons.isIso_app_isClosedUnderIsomorphisms adj.counit

/-- **Tag 0D7Q, saturated.** The objects at which the unit is an isomorphism form a saturated
subcategory. The tag has the derived adjunction of a morphism of ringed topoi. -/
@[stacks 0D7Q "saturated"]
instance unitIsIso_isSaturated [HasZeroMorphisms C] : adj.unitIsIso.IsSaturated :=
  IsSaturated.of_isStableUnderRetracts _

/-- **Tag 0D7R, saturated.** The objects at which the counit is an isomorphism form a saturated
subcategory. The tag has the derived adjunction of a morphism of ringed topoi. -/
@[stacks 0D7R "saturated"]
instance counitIsIso_isSaturated [HasZeroMorphisms D] : adj.counitIsIso.IsSaturated :=
  IsSaturated.of_isStableUnderRetracts _

/-- **Tag 0D7Q, fully faithful.** The left adjoint `F` is fully faithful on the objects at which the
unit is an isomorphism. -/
@[stacks 0D7Q "fully faithful"]
noncomputable def fullyFaithfulιCompLeftAdjoint : (adj.unitIsIso.ι ⋙ F).FullyFaithful where
  preimage {K L} g :=
    letI : IsIso (adj.unit.app L.obj) := L.property
    homMk (adj.homEquiv K.obj (F.obj L.obj) g ≫ inv (adj.unit.app L.obj))
  map_preimage {K L} g := by
    let : IsIso (adj.unit.app L.obj) := L.property
    change F.map (adj.homEquiv K.obj (F.obj L.obj) g ≫ inv (adj.unit.app L.obj)) = g
    simp only [Functor.map_comp, Adjunction.homEquiv_apply]
    rw [Functor.map_inv, adj.inv_map_unit, ← Functor.comp_map, Category.assoc,
      adj.counit.naturality, ← Category.assoc, adj.left_triangle_components]
    simp
  preimage_map {K L} g := by
    let : IsIso (adj.unit.app L.obj) := L.property
    apply hom_ext
    change adj.homEquiv K.obj (F.obj L.obj) (F.map g.hom) ≫ inv (adj.unit.app L.obj) = g.hom
    rw [Adjunction.homEquiv_apply, ← Functor.comp_map, ← adj.unit.naturality g.hom]
    simp

/-- **Tag 0D7R, fully faithful.** The right adjoint `G` is fully faithful on the objects at which
the counit is an isomorphism. -/
@[stacks 0D7R "fully faithful"]
noncomputable def fullyFaithfulιCompRightAdjoint : (adj.counitIsIso.ι ⋙ G).FullyFaithful where
  preimage {A B} g :=
    letI : IsIso (adj.counit.app A.obj) := A.property
    homMk (inv (adj.counit.app A.obj) ≫ (adj.homEquiv (G.obj A.obj) B.obj).symm g)
  map_preimage {A B} g := by
    let : IsIso (adj.counit.app A.obj) := A.property
    change G.map (inv (adj.counit.app A.obj) ≫ (adj.homEquiv (G.obj A.obj) B.obj).symm g) = g
    rw [Functor.map_comp, Functor.map_inv, adj.inv_counit_map]
    exact (adj.homEquiv (G.obj A.obj) B.obj).apply_symm_apply g
  preimage_map {A B} g := by
    let : IsIso (adj.counit.app A.obj) := A.property
    apply hom_ext
    change
      inv (adj.counit.app A.obj) ≫ (adj.homEquiv (G.obj A.obj) B.obj).symm (G.map g.hom) = g.hom
    rw [adj.homEquiv_counit, ← Functor.comp_map, adj.counit.naturality g.hom]
    simp

/-- The left adjoint is fully faithful on every full subcategory of objects at which the unit is an
isomorphism. -/
noncomputable def fullyFaithfulιCompLeftAdjointOfLE {P : ObjectProperty C}
    (h : P ≤ adj.unitIsIso) : (P.ι ⋙ F).FullyFaithful :=
  ((ObjectProperty.fullyFaithfulιOfLE h).comp adj.fullyFaithfulιCompLeftAdjoint).ofIso
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (ObjectProperty.ιOfLECompιIso h) F)

/-- The right adjoint is fully faithful on every full subcategory of objects at which the counit is
an isomorphism. -/
noncomputable def fullyFaithfulιCompRightAdjointOfLE {Q : ObjectProperty D}
    (h : Q ≤ adj.counitIsIso) : (Q.ι ⋙ G).FullyFaithful :=
  ((ObjectProperty.fullyFaithfulιOfLE h).comp adj.fullyFaithfulιCompRightAdjoint).ofIso
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (ObjectProperty.ιOfLECompιIso h) G)

end

section Triangulated

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] [G.CommShift ℤ]
  [adj.IsTriangulated]

/-- **Tag 0D7Q, triangulated.** For an adjunction of triangulated functors the objects at which the
unit is an isomorphism form a triangulated subcategory. -/
@[stacks 0D7Q "triangulated"]
instance unitIsIso_isTriangulated : adj.unitIsIso.IsTriangulated :=
  DCAG.DerivedCategoryComparisons.isIso_app_isTriangulated (𝟭 C) (F ⋙ G) adj.unit

/-- **Tag 0D7R, triangulated.** For an adjunction of triangulated functors the objects at which the
counit is an isomorphism form a triangulated subcategory. -/
@[stacks 0D7R "triangulated"]
instance counitIsIso_isTriangulated : adj.counitIsIso.IsTriangulated :=
  DCAG.DerivedCategoryComparisons.isIso_app_isTriangulated (G ⋙ F) (𝟭 D) adj.counit

end Triangulated

end CategoryTheory.Adjunction

end
