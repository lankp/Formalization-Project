/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Point/ConservativeFamily.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Conservative families of points

## Main definitions

* `CategoryTheory.GrothendieckTopology.IsConservativeFamily`: a family of points of a site is
  conservative.
* `CategoryTheory.GrothendieckTopology.HasConservativeFamily`: a site has a conservative family of
  points. Mathlib's `CategoryTheory.GrothendieckTopology.HasEnoughPoints` asks for a small one.

## Main results

* `CategoryTheory.GrothendieckTopology.isConservativeFamily_iff_ofObj`,
  `CategoryTheory.GrothendieckTopology.hasConservativeFamily_iff_exists`: the comparison with
  Mathlib's `CategoryTheory.ObjectProperty.IsConservativeFamilyOfPoints`.

## References

* [Stacks Project, Tag 00YK](https://stacks.math.columbia.edu/tag/00YK)
-/

@[expose] public section

namespace CategoryTheory.GrothendieckTopology

universe w v u t

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A family of points of a site is conservative if a morphism of sheaves of sets that is an
isomorphism on the fibres at these points is an isomorphism. -/
@[stacks 00YK "(1)", sga "4 IV 6.4.1" "conservative family"]
def IsConservativeFamily {ι : Type t} (p : ι → Point.{w} J) : Prop :=
  ∀ {F G : Sheaf J (Type w)} (φ : F ⟶ G),
    (∀ i, IsIso (((p i).sheafFiber (A := Type w)).map φ)) → IsIso φ

/-- A site has enough points if it has a conservative family of points. -/
@[stacks 00YK "(2)", sga "4 IV 6.4.1" "enough points"]
def HasConservativeFamily (J : GrothendieckTopology C) : Prop :=
  ∃ S : Point.{w} J → Prop,
    IsConservativeFamily (Subtype.val : Subtype S → Point.{w} J)

/-- If a property `P` holds exactly for the points of a family, then the family is conservative if
and only if `P` is a conservative family of points in the sense of Mathlib. -/
theorem isConservativeFamily_iff_of_forall_iff {ι : Type t} {p : ι → Point.{w} J}
    {P : ObjectProperty (Point.{w} J)} (hp : ∀ q, P q ↔ ∃ i, p i = q) :
    IsConservativeFamily p ↔ P.IsConservativeFamilyOfPoints := by
  constructor
  · intro h
    refine ⟨⟨?_⟩⟩
    intro F G φ hinst
    exact h φ fun i ↦ hinst ⟨p i, (hp (p i)).2 ⟨i, rfl⟩⟩
  · intro hP F G φ hφ
    rw [hP.jointlyReflectIsomorphisms_type.isIso_iff]
    rintro ⟨q, hq⟩
    obtain ⟨i, rfl⟩ := (hp q).1 hq
    exact hφ i

/-- A family of points is conservative if and only if the property to be a member of it is a
conservative family of points in the sense of Mathlib. -/
theorem isConservativeFamily_iff_ofObj {ι : Type t} (p : ι → Point.{w} J) :
    IsConservativeFamily p ↔ (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints :=
  isConservativeFamily_iff_of_forall_iff (ObjectProperty.ofObj_iff p)

/-- A property of points is a conservative family in the sense of Mathlib if and only if the family
of the points with this property is conservative. -/
theorem isConservativeFamily_subtypeVal_iff (P : ObjectProperty (Point.{w} J)) :
    IsConservativeFamily (Subtype.val : Subtype P → Point.{w} J) ↔
      P.IsConservativeFamilyOfPoints :=
  isConservativeFamily_iff_of_forall_iff
    (fun q ↦ ⟨fun h ↦ ⟨⟨q, h⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩)

/-- A site has enough points if and only if a property of points is a conservative family in the
sense of Mathlib. -/
theorem hasConservativeFamily_iff_exists (J : GrothendieckTopology C) :
    HasConservativeFamily.{w} J ↔
      ∃ P : ObjectProperty (Point.{w} J), P.IsConservativeFamilyOfPoints :=
  exists_congr isConservativeFamily_subtypeVal_iff

end CategoryTheory.GrothendieckTopology
