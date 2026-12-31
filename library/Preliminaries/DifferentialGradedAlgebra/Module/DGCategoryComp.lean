/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DGCategoryComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategoryClosedMaps
public import Preliminaries.Tags.StacksAttribute

/-!
# The category of complexes of the differential graded category of modules

In the differential graded category of right differential graded `A`-modules a closed morphism of
degree zero is a homomorphism of differential graded modules. So its category of complexes is the
category of right differential graded `A`-modules.

## Main definitions

* `DifferentialGradedModule.homOfCocycle`, `DifferentialGradedModule.cocycleOfHom`: closed morphisms
  of degree zero as homomorphisms and conversely
* `DifferentialGradedModule.dgCategoryCompEquivalence`: the equivalence of categories

## References

* [Stacks Project, Tag 09LC](https://stacks.math.columbia.edu/tag/09LC)
-/

@[expose] public section

open CategoryTheory

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra R)

/-- A closed degree-zero homogeneous map, read as a homomorphism of differential graded modules
with the same underlying linear map. -/
def homOfCocycle {L M : DifferentialGradedModule A}
    (f : (dgCategory A).Cocycle L M) : Hom L M where
  toFun := f.1.1
  map_smul x a := f.1.2.2 a x
  map_grading n x hx := by simpa using f.1.2.1 n x hx
  map_d := by
    have h : M.d ∘ₗ f.1.1 - DifferentialGraded.gradedSign R 0 • (f.1.1 ∘ₗ L.d) = 0 :=
      congrArg Subtype.val f.2
    rw [DifferentialGraded.gradedSign_zero, one_smul, sub_eq_zero] at h
    exact h.symm

/-- The underlying linear map of `homOfCocycle A f` is that of `f`. -/
@[simp] theorem homOfCocycle_toFun {L M : DifferentialGradedModule A}
    (f : (dgCategory A).Cocycle L M) :
    (homOfCocycle A f).toFun = f.1.1 := rfl

/-- A homomorphism of differential graded modules, read as a closed degree-zero homogeneous map
with the same underlying linear map. -/
def cocycleOfHom {L M : DifferentialGradedModule A} (f : Hom L M) :
    (dgCategory A).Cocycle L M :=
  ⟨(⟨f.toFun, fun i x hx ↦ by simpa using f.map_grading i x hx,
      fun a x ↦ f.map_smul x a⟩ : HomogeneousMap A L M 0), by
    apply Subtype.ext
    change M.d ∘ₗ f.toFun - DifferentialGraded.gradedSign R 0 • (f.toFun ∘ₗ L.d) = 0
    rw [DifferentialGraded.gradedSign_zero, one_smul, f.map_d, sub_self]⟩

/-- The underlying linear map of `cocycleOfHom A f` is that of `f`. -/
@[simp] theorem cocycleOfHom_val {L M : DifferentialGradedModule A} (f : Hom L M) :
    (cocycleOfHom A f).1.1 = f.toFun := rfl

/-- Reading a closed degree-zero homogeneous map as a homomorphism of differential graded
modules, as a functor out of the category of complexes. -/
def compToModules :
    (dgCategory A).Comp ⥤ DifferentialGradedModule A where
  obj X := X
  map f := homOfCocycle A f
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

/-- Reading a homomorphism of differential graded modules as a closed degree-zero homogeneous
map, as a functor into the category of complexes. -/
def modulesToComp :
    DifferentialGradedModule A ⥤ (dgCategory A).Comp where
  obj X := X
  map f := cocycleOfHom A f
  map_id _ := Subtype.ext (Subtype.ext rfl)
  map_comp _ _ := Subtype.ext (Subtype.ext rfl)

/-- The canonical equivalence between the category of complexes of the differential graded
category of differential graded modules and the category of differential graded modules. -/
def compModulesEquivalence :
    (dgCategory A).Comp ≌ DifferentialGradedModule A where
  functor := compToModules A
  inverse := modulesToComp A
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun _ ↦ Subtype.ext (Subtype.ext rfl)
  counitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun _ ↦ Hom.ext rfl
  functor_unitIso_comp _ := Hom.ext rfl

/-- The category of complexes of the differential graded category of right differential graded
`A`-modules is the category of right differential graded `A`-modules. -/
@[stacks 09LC "category_of_complexes"]
def dgCategoryCompEquivalence :
    { E : (dgCategory A).Comp ≌ DifferentialGradedModule A //
      (∀ M : (dgCategory A).Comp, E.functor.obj M = M) ∧
      (∀ (L M : (dgCategory A).Comp) (f : L ⟶ M),
        HEq (E.functor.map f).toFun f.1.1) } :=
  ⟨compModulesEquivalence A, fun _ ↦ rfl, fun _ _ _ ↦ HEq.rfl⟩

end DifferentialGradedModule
