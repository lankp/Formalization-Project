/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenComplement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraizationOfFormalSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.SpecializingSurjection

/-!
# The open complement of a closed subspace

## Main results

* `AlgebraicGeometry.Space.openComplement_eq_openSubspaceOfPoints_compl`: the complement of a
  subfunctor is defined by the complement of its points.
* `AlgebraicGeometry.Space.range_pointsMap_ι_openComplement`: the points of the complement.
* `AlgebraicGeometry.Space.isOpenSubspace_openComplement`: the complement of a closed subspace is an
  open subspace.

## References

* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 04CD](https://stacks.math.columbia.edu/tag/04CD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A section of the complement of `T` has no point in common with `T`. -/
private theorem openComplement_le_openSubspaceOfPoints (T : Subfunctor F) :
    openComplement B S hS T ≤
      openSubspaceOfPoints B S hS F (Set.range (pointsMap B S hS T.toFunctor T.ι))ᶜ := by
  intro C x hx
  rw [mem_openSubspaceOfPoints_iff]
  rintro y ⟨p, rfl⟩ ⟨t, ht⟩
  obtain ⟨P, rfl⟩ := Quot.exists_rep p
  obtain ⟨Q, rfl⟩ := Quot.exists_rep t
  rw [pointsMap_class, pointsMap_class, FieldValuedPoint.class_eq_class_iff] at ht
  obtain ⟨r, αT, hT, αP, hP⟩ : ∃ (r : FieldValuedPoint B S hS F)
      (αT : r.siteObject ⟶ Q.siteObject), F.map αT.op Q.value.val = r.value ∧
      ∃ αP : r.siteObject ⟶ P.siteObject, F.map αP.op (F.map P.value.op x) = r.value := by
    obtain ⟨r, ⟨αT, hT⟩, ⟨αP, hP⟩⟩ := ht
    exact ⟨r, αT, hT, αP, hP⟩
  refine (hx (Opposite.op r.siteObject) (αP ≫ P.value).op ?_).elim
    (IsLocalRing.closedPoint r.carrier)
  have h : F.map (αP ≫ P.value).op x = r.value := by
    rwa [op_comp, F.map_comp, types_comp_apply]
  rw [h, ← hT]
  exact T.map αT.op Q.value.property

/-- A section which has no point in common with `T` lies in the complement of `T`. -/
private theorem openSubspaceOfPoints_le_openComplement (T : Subfunctor F) :
    openSubspaceOfPoints B S hS F (Set.range (pointsMap B S hS T.toFunctor T.ι))ᶜ ≤
      openComplement B S hS T := by
  intro C x hx D a ha
  rw [mem_openSubspaceOfPoints_iff] at hx
  rw [← not_nonempty_iff]
  rintro ⟨pt⟩
  obtain ⟨p, -⟩ := surjective_pointsToScheme B S hS D.unop pt
  have hrange : Subfunctor.range (yoneda.map a.unop ≫ yonedaEquiv.symm x) ≤ T := by
    rintro E y ⟨f, rfl⟩
    have hfa : (yoneda.map a.unop ≫ yonedaEquiv.symm x).app E f = F.map f.op (F.map a x) := by
      change F.map (f ≫ a.unop).op x = _
      rw [op_comp, F.map_comp, types_comp_apply, Quiver.Hom.op_unop]
    rw [hfa]
    exact T.map f.op ha
  refine (hx ⟨pointsMap B S hS _ (yoneda.map a.unop) p, rfl⟩)
    ⟨pointsMap B S hS _ (Subfunctor.lift _ hrange) p, ?_⟩
  rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, Subfunctor.lift_ι]

/-- The complement of a subfunctor is the subfunctor defined by the complement of its points. -/
theorem openComplement_eq_openSubspaceOfPoints_compl (T : Subfunctor F) :
    openComplement B S hS T =
      openSubspaceOfPoints B S hS F (Set.range (pointsMap B S hS T.toFunctor T.ι))ᶜ :=
  le_antisymm (openComplement_le_openSubspaceOfPoints B S hS T)
    (openSubspaceOfPoints_le_openComplement B S hS T)

/-- The points of the complement of a subfunctor are the complement of its points. -/
theorem range_pointsMap_ι_openComplement (T : Subfunctor F) :
    Set.range (pointsMap B S hS (openComplement B S hS T).toFunctor
        (openComplement B S hS T).ι) =
      (Set.range (pointsMap B S hS T.toFunctor T.ι))ᶜ := by
  rw [openComplement_eq_openSubspaceOfPoints_compl, range_pointsMap_ι_openSubspaceOfPoints]

/-- The complement of a closed subspace of an algebraic space is an open subspace. -/
theorem isOpenSubspace_openComplement (hF : IsAlgebraicSpace B S hS F) (T : Subfunctor F)
    (hT : IsClosedSubspace B S hS T) :
    IsOpenSubspace B S hS (openComplement B S hS T) := by
  rw [openComplement_eq_openSubspaceOfPoints_compl]
  exact isOpenSubspace_openSubspaceOfPoints B S hS hF _
    (isClosed_range_pointsMap_of_isClosedImmersion B S hS hF T.ι hT.2).isOpen_compl

end AlgebraicGeometry.Space

end
