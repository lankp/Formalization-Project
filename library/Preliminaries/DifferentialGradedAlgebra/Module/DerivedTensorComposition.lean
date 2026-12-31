/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorAssocHomotopy
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorUnit
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorCounitDevissage
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorHomAdjunction

/-!
# The composition of two derived tensor products

Let `N` be a differential graded `(A, B)`-bimodule and `N'` a differential graded `(B, C)`-bimodule.
If `N ⊗_B^𝐋 N' ⟶ N ⊗_B N'` is an isomorphism in `D(C, d)`, then the functors `(- ⊗_A^𝐋 N) ⊗_B^𝐋 N'`
and `- ⊗_A^𝐋 (N ⊗_B N')` are isomorphic.

## Main definitions

* `DifferentialGraded.Bimodule.derivedTensorCompNatTrans`: the morphism of functors.
* `DifferentialGraded.Bimodule.derivedTensorFunctorCompTensorIso`: the isomorphism.

## References

* [Stacks Project, Tag 0BZ3](https://stacks.math.columbia.edu/tag/0BZ3)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule DifferentialGradedAlgebra

variable {R : Type u} [CommRing R] {A B C : DifferentialGradedAlgebra.{u, u} R}

/-- The morphism `(- ⊗_A^𝐋 N) ⊗_B^𝐋 N' ⟶ (- ⊗_A N) ⊗_B N'` of functors `K(A, d) ⥤ D(C, d)`. -/
def derivedAssocCounit (N : Bimodule A B) (N' : Bimodule B C) :
    (quasiIsomorphisms A).Q ⋙ (derivedTensorFunctor N ⋙ derivedTensorFunctor N') ⟶
      (tensorHomotopyFunctor N ⋙ tensorHomotopyFunctor N') ⋙ (quasiIsomorphisms C).Q :=
  (Functor.associator (quasiIsomorphisms A).Q (derivedTensorFunctor N)
      (derivedTensorFunctor N')).inv ≫
    Functor.whiskerRight (derivedTensorFunctorCounit N) (derivedTensorFunctor N') ≫
      (Functor.associator (tensorHomotopyFunctor N) (quasiIsomorphisms B).Q
          (derivedTensorFunctor N')).hom ≫
        Functor.whiskerLeft (tensorHomotopyFunctor N) (derivedTensorFunctorCounit N') ≫
          (Functor.associator (tensorHomotopyFunctor N) (tensorHomotopyFunctor N')
            (quasiIsomorphisms C).Q).inv

/-- The components of `derivedAssocCounit N N'`. -/
theorem derivedAssocCounit_app (N : Bimodule A B) (N' : Bimodule B C)
    (X : HomotopyCategory A) :
    (derivedAssocCounit N N').app X =
      (derivedTensorFunctor N').map ((derivedTensorFunctorCounit N).app X) ≫
        (derivedTensorFunctorCounit N').app ((tensorHomotopyFunctor N).obj X) := by
  simp [derivedAssocCounit]

/-- The associativity isomorphism `(- ⊗_A N) ⊗_B N' ⟶ - ⊗_A (N ⊗_B N')` of functors
`K(A, d) ⥤ D(C, d)`. -/
def ordinaryAssocNatTrans (N : Bimodule A B) (N' : Bimodule B C) :
    (tensorHomotopyFunctor N ⋙ tensorHomotopyFunctor N') ⋙ (quasiIsomorphisms C).Q ⟶
      tensorFunctorToDerivedCategory (compTensor N N') :=
  Functor.whiskerRight (tensorHomotopyFunctorAssocIso N N').inv (quasiIsomorphisms C).Q

/-- The associativity isomorphism commutes with shifts. -/
instance ordinaryAssocNatTrans_commShift (N : Bimodule A B) (N' : Bimodule B C) :
    NatTrans.CommShift (ordinaryAssocNatTrans N N') ℤ :=
  inferInstanceAs (NatTrans.CommShift (Functor.whiskerRight
    (tensorHomotopyFunctorAssocIso N N').inv (quasiIsomorphisms C).Q) ℤ)

/-- The morphism `derivedAssocCounit N N'` commutes with shifts. -/
instance derivedAssocCounit_commShift (N : Bimodule A B) (N' : Bimodule B C) :
    NatTrans.CommShift (derivedAssocCounit N N') ℤ := by
  have h1 : NatTrans.CommShift (Functor.associator (quasiIsomorphisms A).Q
      (derivedTensorFunctor N) (derivedTensorFunctor N')).inv ℤ := inferInstance
  have h2 : NatTrans.CommShift (Functor.whiskerRight (derivedTensorFunctorCounit N)
      (derivedTensorFunctor N')) ℤ := inferInstance
  have h3 : NatTrans.CommShift (Functor.associator (tensorHomotopyFunctor N)
      (quasiIsomorphisms B).Q (derivedTensorFunctor N')).hom ℤ := inferInstance
  have h4 : NatTrans.CommShift (Functor.whiskerLeft (tensorHomotopyFunctor N)
      (derivedTensorFunctorCounit N')) ℤ := inferInstance
  have h5 : NatTrans.CommShift (Functor.associator (tensorHomotopyFunctor N)
      (tensorHomotopyFunctor N') (quasiIsomorphisms C).Q).inv ℤ := inferInstance
  have h45 := @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h4 h5
  have h345 := @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h3 h45
  have h2345 := @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h2 h345
  exact @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h1 h2345

/-- The morphism `(- ⊗_A^𝐋 N) ⊗_B^𝐋 N' ⟶ - ⊗_A^𝐋 (N ⊗_B N')` of functors `D(A, d) ⥤ D(C, d)`. -/
def derivedTensorCompNatTrans (N : Bimodule A B) (N' : Bimodule B C) :
    derivedTensorFunctor N ⋙ derivedTensorFunctor N' ⟶
      derivedTensorFunctor (compTensor N N') :=
  Functor.leftDerivedNatTrans (derivedTensorFunctor N ⋙ derivedTensorFunctor N')
    (derivedTensorFunctor (compTensor N N')) (derivedAssocCounit N N')
    (derivedTensorFunctorCounit (compTensor N N')) (quasiIsomorphisms A)
    (ordinaryAssocNatTrans N N')

/-- The defining property of `derivedTensorCompNatTrans N N'`. -/
theorem derivedTensorCompNatTrans_app_comp_counit (N : Bimodule A B) (N' : Bimodule B C)
    (X : HomotopyCategory A) :
    (derivedTensorCompNatTrans N N').app ((quasiIsomorphisms A).Q.obj X) ≫
        (derivedTensorFunctorCounit (compTensor N N')).app X =
      (derivedAssocCounit N N').app X ≫ (ordinaryAssocNatTrans N N').app X :=
  Functor.leftDerivedNatTrans_app (derivedTensorFunctor N ⋙ derivedTensorFunctor N')
    (derivedTensorFunctor (compTensor N N')) (derivedAssocCounit N N')
    (derivedTensorFunctorCounit (compTensor N N')) (quasiIsomorphisms A)
    (ordinaryAssocNatTrans N N') X

/-- The morphism `derivedTensorCompNatTrans N N'` commutes with shifts. -/
instance derivedTensorCompNatTrans_commShift (N : Bimodule A B) (N' : Bimodule B C) :
    NatTrans.CommShift (derivedTensorCompNatTrans N N') ℤ :=
  Functor.leftDerivedNatTrans_commShift
    (derivedTensorFunctor N ⋙ derivedTensorFunctor N')
    (derivedTensorFunctor (compTensor N N')) (derivedAssocCounit N N')
    (derivedTensorFunctorCounit (compTensor N N')) (quasiIsomorphisms A) ℤ
    (ordinaryAssocNatTrans N N')

/-- If `N ⊗_B^𝐋 N' ⟶ N ⊗_B N'` is an isomorphism, then `(A ⊗_A^𝐋 N) ⊗_B^𝐋 N' ⟶ A ⊗_A^𝐋 (N ⊗_B N')`
is an isomorphism. -/
private theorem isIso_derivedTensorCompNatTrans_app_regularModule (N : Bimodule A B)
    (N' : Bimodule B C)
    (h : IsIso ((derivedTensorFunctorCounit N').app ((toHomotopyCategory B).obj N.rightModule))) :
    IsIso ((derivedTensorCompNatTrans N N').app
      ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A))) := by
  let X := (toHomotopyCategory A).obj (regularModule A)
  have horth := leftOrthogonal_acyclic_toHomotopyCategory_regularModule A
  have := isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal N X horth
  have := isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal (compTensor N N') X horth
  have : IsIso ((derivedTensorFunctorCounit N').app ((tensorHomotopyFunctor N).obj X)) :=
    (NatTrans.isIso_app_iff_of_iso (derivedTensorFunctorCounit N')
      ((toHomotopyCategory B).mapIso (tensorRegularIso N).symm ≪≫
        (tensorCompFunctorQuotientIso N).app (regularModule A))).1 h
  have : IsIso ((derivedAssocCounit N N').app X) := by
    rw [derivedAssocCounit_app]
    infer_instance
  have : IsIso (ordinaryAssocNatTrans N N') :=
    inferInstanceAs (IsIso (Functor.whiskerRight (tensorHomotopyFunctorAssocIso N N').inv
      (quasiIsomorphisms C).Q))
  have : IsIso ((derivedTensorCompNatTrans N N').app ((quasiIsomorphisms A).Q.obj X) ≫
      (derivedTensorFunctorCounit (compTensor N N')).app X) := by
    rw [derivedTensorCompNatTrans_app_comp_counit]
    infer_instance
  exact (isIso_comp_right_iff _ ((derivedTensorFunctorCounit (compTensor N N')).app X)).1 this

/-- If `N ⊗_B^𝐋 N' ⟶ N ⊗_B N'` is an isomorphism, then `(- ⊗_A^𝐋 N) ⊗_B^𝐋 N' ⟶ - ⊗_A^𝐋 (N ⊗_B N')`
is an isomorphism. -/
theorem isIso_derivedTensorCompNatTrans (N : Bimodule A B) (N' : Bimodule B C)
    (h : IsIso ((derivedTensorFunctorCounit N').app ((toHomotopyCategory B).obj N.rightModule))) :
    IsIso (derivedTensorCompNatTrans N N') :=
  isIso_of_isIso_app_regularModule _ (isIso_derivedTensorCompNatTrans_app_regularModule N N' h)

/-- If `N ⊗_B^𝐋 N' ⟶ N ⊗_B N'` is an isomorphism, then the functors `(- ⊗_A^𝐋 N) ⊗_B^𝐋 N'` and
`- ⊗_A^𝐋 (N ⊗_B N')` from `D(A, d)` to `D(C, d)` are isomorphic. -/
@[stacks 0BZ3 "composition of the derived tensor functors"]
def derivedTensorFunctorCompTensorIso (N : Bimodule A B) (N' : Bimodule B C)
    (hiso : IsIso ((derivedTensorFunctorCounit N').app
      ((toHomotopyCategory B).obj N.rightModule))) :
    derivedTensorFunctor N ⋙ derivedTensorFunctor N' ≅
      derivedTensorFunctor (compTensor N N') :=
  have := isIso_derivedTensorCompNatTrans N N' hiso
  asIso (derivedTensorCompNatTrans N N')

end DifferentialGraded.Bimodule
