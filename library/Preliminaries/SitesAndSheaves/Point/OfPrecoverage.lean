/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Point/OfPrecoverage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Preliminaries.SitesAndSheaves.Point.OfPreservesFiniteLimits

/-!
# Points of the topology of a precoverage

## Main definitions

* `CategoryTheory.GrothendieckTopology.Point.ofPrecoverage`: a functor to sets whose category of
  elements is cofiltered and initially small, and that is jointly surjective on the families of a
  precoverage, is a point of the topology that the precoverage generates.

## Main results

* `CategoryTheory.Functor.CoveringJointlySurjective.of_precoverage`: such a functor is jointly
  surjective on all covering sieves.
-/

@[expose] public section

namespace CategoryTheory

open Limits Opposite

universe w v u

variable {C : Type u} [Category.{v} C]

namespace Functor.CoveringJointlySurjective

/-- If `u(g)(x) = u(f)(z)` and the category of elements of `u` is cofiltered, then there are `p` and
`q` with `p ≫ f = q ≫ g` and an element that `q` sends to `x`. -/
theorem exists_comp_eq_of_map_eq {u : C ⥤ Type w} [IsCofiltered u.Elements] {X Y Z : C} {f : Z ⟶ X}
    {g : Y ⟶ X} {z : u.obj Z} {x : u.obj Y} (h : u.map f z = u.map g x) :
    ∃ (W : C) (p : W ⟶ Z) (q : W ⟶ Y) (w : u.obj W), p ≫ f = q ≫ g ∧ u.map q w = x := by
  let T : u.Elements := u.elementsMk X (u.map g x)
  let p := IsCofiltered.minToLeft (u.elementsMk Z z) (u.elementsMk Y x)
  let q := IsCofiltered.minToRight (u.elementsMk Z z) (u.elementsMk Y x)
  let α := p ≫ Functor.Elements.homMk (y := T) f h
  let β := q ≫ Functor.Elements.homMk (y := T) g rfl
  let e := IsCofiltered.eqHom α β
  refine ⟨_, (e ≫ p).hom, (e ≫ q).hom, (IsCofiltered.eq α β).val, ?_, (e ≫ q).map_val⟩
  exact (Category.assoc _ _ _).trans ((congrArg Functor.Elements.Hom.hom
    (IsCofiltered.eq_condition α β)).trans (Category.assoc _ _ _).symm)

/-- A functor to sets with cofiltered category of elements that is jointly surjective on the
families of a precoverage is jointly surjective on the covering sieves of the topology it generates.
-/
theorem of_precoverage {u : C ⥤ Type w} [IsCofiltered u.Elements] {K : Precoverage C}
    (h : ∀ {X : C} (R : Presieve X), R ∈ K X → ∀ x : u.obj X,
      ∃ (Y : C) (f : Y ⟶ X) (_ : R f) (y : u.obj Y), u.map f y = x) :
    u.CoveringJointlySurjective K.toGrothendieck := by
  intro X R hR
  rw [Precoverage.mem_toGrothendieck_iff] at hR
  induction hR with
  | of X R hR =>
    intro x
    obtain ⟨Y, f, hf, y, hy⟩ := h R hR x
    exact ⟨Y, f, ⟨Y, 𝟙 Y, f, hf, Category.id_comp f⟩, y, hy⟩
  | top X => exact fun x ↦ ⟨X, 𝟙 X, trivial, x, by simp⟩
  | pullback X S _ Y g ih =>
    intro x
    obtain ⟨Z, f, hf, z, hz⟩ := ih (u.map g x)
    obtain ⟨W, p, q, w, h, hw⟩ := exists_comp_eq_of_map_eq hz
    refine ⟨W, q, ?_, w, hw⟩
    change S (q ≫ g)
    rw [← h]
    exact S.downward_closed hf p
  | transitive X S R _ _ ih₁ ih₂ =>
    intro x
    obtain ⟨Y, f, hf, y, hy⟩ := ih₁ x
    obtain ⟨Z, g, hg, z, hz⟩ := ih₂ hf y
    exact ⟨Z, g ≫ f, hg, z, by simp [hz, hy]⟩

end Functor.CoveringJointlySurjective

namespace GrothendieckTopology.Point

/-- The point of the topology of a precoverage given by a functor to sets that is jointly surjective
on the families of the precoverage. -/
def ofPrecoverage (u : C ⥤ Type w) [IsCofiltered u.Elements]
    [InitiallySmall.{w} u.Elements] {K : Precoverage C}
    (h : ∀ {X : C} (R : Presieve X), R ∈ K X → ∀ x : u.obj X,
      ∃ (Y : C) (f : Y ⟶ X) (_ : R f) (y : u.obj Y), u.map f y = x) :
    Point.{w} K.toGrothendieck where
  fiber := u
  jointly_surjective R hR x := Functor.CoveringJointlySurjective.of_precoverage h R hR x

/-- The fibre functor of `ofPrecoverage u h` is `u`. -/
@[simp]
lemma ofPrecoverage_fiber (u : C ⥤ Type w) [IsCofiltered u.Elements]
    [InitiallySmall.{w} u.Elements] {K : Precoverage C}
    (h : ∀ {X : C} (R : Presieve X), R ∈ K X → ∀ x : u.obj X,
      ∃ (Y : C) (f : Y ⟶ X) (_ : R f) (y : u.obj Y), u.map f y = x) :
    (ofPrecoverage u h).fiber = u := rfl

end GrothendieckTopology.Point

end CategoryTheory
