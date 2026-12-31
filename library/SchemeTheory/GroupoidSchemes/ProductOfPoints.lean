/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import SchemeTheory.GroupoidSchemes.ProductOfPoints.Defs

/-!
# Rational points in open subsets of a group scheme

Every rational point of an irreducible group scheme over an algebraically closed field is the
product of two rational points of a given nonempty open subset.

## Main results

* `AlgebraicGeometry.Over.exists_imagePoint_eq`: closed points are images of rational points.
* `AlgebraicGeometry.Over.exists_mul_eq_of_isOpen`: the product decomposition.

## References

* [James S. Milne, *Algebraic groups*, 1.e]

## Tags

group scheme, rational point
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.Over

variable {k : Type u} [Field k] {X Y : Over (Spec (.of k))}

theorem imagePoint_comp (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (f : X ⟶ Y) :
    imagePoint (x ≫ f) = f.left (imagePoint x) :=
  rfl

section

variable [IsAlgClosed k] [LocallyOfFiniteType X.hom]

/-- Over an algebraically closed field every closed point is the image of a rational point. -/
theorem exists_imagePoint_eq {x : X.left} (hx : IsClosed ({x} : Set X.left)) :
    ∃ y : 𝟙_ (Over (Spec (.of k))) ⟶ X, imagePoint y = x :=
  ⟨Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp _ x hx),
    pointOfClosedPoint_apply _ x hx _⟩

/-- The image of a rational point is closed. -/
theorem isClosed_imagePoint (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    IsClosed ({imagePoint x} : Set X.left) :=
  (pointEquivClosedPoint X.hom ⟨x.left, Over.w x⟩).2

/-- A rational point is determined by its image. -/
theorem imagePoint_injective :
    Function.Injective (imagePoint : (𝟙_ (Over (Spec (.of k))) ⟶ X) → X.left) :=
  fun x y h ↦ Over.OverMorphism.ext
    (ext_of_apply_closedPoint_eq X.hom (Over.w x) (Over.w y) h)

/-- A nonempty open subset contains the image of a rational point. -/
theorem exists_imagePoint_mem {V : Set X.left} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ X, imagePoint x ∈ V := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, hxV, hx⟩ := nonempty_inter_closedPoints hne hV.isLocallyClosed
  obtain ⟨y, rfl⟩ := exists_imagePoint_eq hx
  exact ⟨y, hxV⟩

/-- An open subset that contains the images of all rational points is everything. -/
theorem eq_univ_of_forall_imagePoint_mem {V : Set X.left} (hV : IsOpen V)
    (h : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ X, imagePoint x ∈ V) : V = Set.univ := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  by_contra hne
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints (Set.nonempty_compl.2 hne)
    hV.isClosed_compl.isLocallyClosed
  obtain ⟨y, rfl⟩ := exists_imagePoint_eq hxc
  exact hx (h y)

end

/-- Let `V` be a nonempty open subset of an irreducible group scheme `G` locally of finite type over
an algebraically closed field.  Every rational point of `G` is the product of two rational points
with image in `V`. -/
theorem exists_mul_eq_of_isOpen [IsAlgClosed k] {G : Over (Spec (.of k))} [GrpObj G]
    [LocallyOfFiniteType G.hom] [IrreducibleSpace G.left] {V : Set G.left} (hV : IsOpen V)
    (hne : V.Nonempty) (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    ∃ a b : 𝟙_ (Over (Spec (.of k))) ⟶ G, imagePoint a ∈ V ∧ imagePoint b ∈ V ∧ a * b = g := by
  -- on points `j` sends `b` to `g * b⁻¹`
  let j : G ⟶ G := (toUnit G ≫ g) * (𝟙 G)⁻¹
  have hj (b : 𝟙_ (Over (Spec (.of k))) ⟶ G) : b ≫ j = g * b⁻¹ := by
    rw [MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id, comp_toUnit_assoc, toUnit_unit,
      Category.id_comp]
  obtain ⟨c, hc⟩ := exists_imagePoint_mem hV hne
  have h1 : (j.left ⁻¹' V).Nonempty := by
    refine ⟨imagePoint (c⁻¹ * g), ?_⟩
    change j.left (imagePoint _) ∈ V
    rw [← imagePoint_comp, hj, mul_inv_rev, inv_inv, mul_inv_cancel_left]
    exact hc
  obtain ⟨b, hb⟩ := exists_imagePoint_mem ((hV.preimage j.left.continuous).inter hV)
    (nonempty_preirreducible_inter (hV.preimage j.left.continuous) hV h1 hne)
  refine ⟨g * b⁻¹, b, ?_, hb.2, inv_mul_cancel_right g b⟩
  rw [← hj, imagePoint_comp]
  exact hb.1

/-- Let `Y` be proper over `k` and `U` an open subset of the product `G × Y`.  The points of `G`
over which the whole fibre lies in `U` form an open set. -/
theorem isOpen_setOf_fibre_subset {G Y : Over (Spec (.of k))} [IsProper Y.hom]
    {U : Set (G ⊗ Y).left} (hU : IsOpen U) :
    IsOpen {g : G.left | (fst G Y).left ⁻¹' {g} ⊆ U} := by
  have : IsProper (fst G Y).left :=
    inferInstanceAs (IsProper (Limits.pullback.fst G.hom Y.hom))
  have h : {g : G.left | (fst G Y).left ⁻¹' {g} ⊆ U} = ((fst G Y).left '' Uᶜ)ᶜ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
    exact ⟨fun h x hx hg ↦ hx (h hg), fun h x hx ↦ by_contra fun hU ↦ h x hU hx⟩
  rw [h]
  exact ((fst G Y).left.isClosedMap _ hU.isClosed_compl).isOpen_compl

end AlgebraicGeometry.Over
