/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/HomotopyCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Quotient
public import Preliminaries.DifferentialGradedAlgebra.Module.Homotopy
public import Preliminaries.Tags.StacksAttribute

/-!
# The homotopy category of differential graded modules

The homotopy category `K(A, d)` has the right differential graded `A`-modules as objects and the
homotopy classes of homomorphisms as morphisms. It is the quotient of the category of differential
graded modules by the homotopy relation.

## Main definitions

* `DifferentialGradedModule.homotopyRel`: the homotopy relation
* `DifferentialGradedModule.HomotopyCategory`: the category `K(A, d)`
* `DifferentialGradedModule.toHomotopyCategory`: the functor sending a homomorphism to its homotopy
  class

## Main results

* `DifferentialGradedModule.homotopyRelCongruence`: the homotopy relation is a congruence

## References

* [Stacks Project, Tag 09JQ](https://stacks.math.columbia.edu/tag/09JQ)
-/

@[expose] public section

open CategoryTheory

namespace DifferentialGradedModule

universe u

variable {R : Type u} [CommRing R]

section Equivalence

variable {A : DifferentialGradedAlgebra R} {M N : DifferentialGradedModule A}

/-- The zero homotopy from a homomorphism of differential graded modules to itself. -/
def Homotopy.refl (f : Hom M N) : Homotopy f f where
  toLinearMap := 0
  map_grading := by intros; simp
  homotopy_eq := by intro x; simp

/-- The negative of a homotopy, a homotopy in the opposite direction. -/
def Homotopy.symm {f g : Hom M N} (h : Homotopy f g) : Homotopy g f where
  toLinearMap := -h.toLinearMap
  map_grading n x hx := (N.grading (n - 1)).neg_mem (h.map_grading n x hx)
  homotopy_eq x := by
    simp only [LinearMap.neg_apply, map_neg]
    rw [← neg_sub (f.toFun x) (g.toFun x), h.homotopy_eq x]; abel

/-- The sum of two homotopies, a homotopy between the outer homomorphisms. -/
def Homotopy.trans {f g k : Hom M N} (h : Homotopy f g) (j : Homotopy g k) : Homotopy f k where
  toLinearMap := h.toLinearMap + j.toLinearMap
  map_grading n x hx :=
    (N.grading (n - 1)).add_mem (h.map_grading n x hx) (j.map_grading n x hx)
  homotopy_eq x := by
    simp only [LinearMap.add_apply, map_add]
    calc
      f.toFun x - k.toFun x = (f.toFun x - g.toFun x) + (g.toFun x - k.toFun x) := by abel
      _ = _ := by rw [h.homotopy_eq x, j.homotopy_eq x]; abel

/-- Every homomorphism of differential graded modules is homotopic to itself. -/
theorem Homotopic.refl (f : Hom M N) : Homotopic f f := ⟨Homotopy.refl f⟩

/-- Homotopy of homomorphisms of differential graded modules is symmetric. -/
theorem Homotopic.symm {f g : Hom M N} (h : Homotopic f g) : Homotopic g f :=
  ⟨h.some.symm⟩

/-- Homotopy of homomorphisms of differential graded modules is transitive. -/
theorem Homotopic.trans {f g k : Hom M N} (h : Homotopic f g) (j : Homotopic g k) :
    Homotopic f k :=
  ⟨h.some.trans j.some⟩

end Equivalence

/-- Homotopy of homomorphisms of differential graded modules, regarded as a relation on the
morphisms of the category `Mod_{(A,d)}`. -/
abbrev homotopyRel (A : DifferentialGradedAlgebra R) :
    HomRel (DifferentialGradedModule A) :=
  fun _ _ f g ↦ Homotopic f g

/-- Homotopy of differential graded module homomorphisms is an equivalence relation compatible
with composition on either side. -/
instance homotopyRelCongruence (A : DifferentialGradedAlgebra R) :
    Congruence (homotopyRel A) where
  equivalence := fun {_ _} ↦ ⟨Homotopic.refl, Homotopic.symm, Homotopic.trans⟩
  comp_left := by
    intro M N P a f g ⟨h⟩
    exact ⟨(Homotopy.exists_comp f g a (Hom.id P) h).choose⟩
  comp_right := by
    intro M N P f g c ⟨h⟩
    exact ⟨(Homotopy.exists_comp f g (Hom.id M) c h).choose⟩

/-- The homotopy category of right differential graded `A`-modules. -/
@[stacks 09JQ]
abbrev HomotopyCategory (A : DifferentialGradedAlgebra R) : Type _ :=
  CategoryTheory.Quotient (homotopyRel A)

/-- The canonical functor from differential graded modules to the homotopy category, sending a
homomorphism to its homotopy class. -/
abbrev toHomotopyCategory (A : DifferentialGradedAlgebra R) :
    DifferentialGradedModule A ⥤ HomotopyCategory A :=
  CategoryTheory.Quotient.functor (homotopyRel A)

/-- Two homomorphisms have the same class in the homotopy category if and only if they are
homotopic. -/
theorem toHomotopyCategory_map_eq_iff {A : DifferentialGradedAlgebra R}
    {M N : DifferentialGradedModule A} (f g : M ⟶ N) :
    (toHomotopyCategory A).map f = (toHomotopyCategory A).map g ↔ Homotopic f g :=
  CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel A) f g

/-- Homotopic homomorphisms have the same class in the homotopy category. -/
theorem toHomotopyCategory_map_eq {A : DifferentialGradedAlgebra R}
    {M N : DifferentialGradedModule A} {f g : M ⟶ N}
    (h : Homotopy f g) : (toHomotopyCategory A).map f = (toHomotopyCategory A).map g :=
  (toHomotopyCategory_map_eq_iff f g).mpr ⟨h⟩

end DifferentialGradedModule
