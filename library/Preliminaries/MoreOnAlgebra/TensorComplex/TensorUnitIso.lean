/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TensorComplex/TensorUnitIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.RightMappingCone
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.LeftMappingCone
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.Descent
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.IsTriangulated

/-!
# `CochainComplex.trightCochain` at the tensor unit

Tensoring a cochain complex on the right with the tensor unit is the identity functor.

## Main results

* `CochainComplex.trightCochainTensorUnitIso`: `CochainComplex.trightCochain` at the tensor unit of
  `CochainComplex C ℤ` is isomorphic to the identity functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-- `CochainComplex.trightCochain` at the tensor unit of `CochainComplex C ℤ` is the identity
functor. -/
noncomputable def CochainComplex.trightCochainTensorUnitIso (C : Type*) [Category* C]
    [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [HasZeroObject C] [HasColimits C] :
    CochainComplex.trightCochain (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ)) ≅
      𝟭 (CochainComplex C ℤ) := by
  refine (NatIso.ofComponents (fun K ↦ (HomologicalComplex.rightUnitor K).symm) ?_).symm
  intro X Y f
  ext n
  change f.f n ≫ (HomologicalComplex.rightUnitor' Y).inv n =
    (HomologicalComplex.rightUnitor' X).inv n ≫
      (HomologicalComplex.tensorHom f (𝟙 _)).f n
  simp only [HomologicalComplex.rightUnitor'_inv, Category.assoc,
    HomologicalComplex.ι_mapBifunctorMap]
  simp only [curriedTensor_map_app, curriedTensor_obj_map, HomologicalComplex.id_f,
    whiskerLeft_id]
  rw [whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]
  simp
