/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorQuasiIsoDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimoduleTensorEquivalence
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorUnit
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorCounitDevissage
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorNatTransCommShift

/-!
# The derived tensor product with a quasi-isomorphism of bimodules

A quasi-isomorphism `f : N ⟶ N'` of differential graded `(A, B)`-bimodules induces an isomorphism
`- ⊗_A^𝐋 N ⟶ - ⊗_A^𝐋 N'` of functors `D(A, d) ⥤ D(B, d)`.

## Main results

* `DifferentialGraded.Bimodule.isIso_derivedTensorNatTrans`: a quasi-isomorphism of
  bimodules induces an isomorphism of the derived tensor functors.

## References

* [Stacks Project, Tag 09S3](https://stacks.math.columbia.edu/tag/09S3)
-/

public section

open CategoryTheory

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra.{u, u} R} {N N' : Bimodule A B}

/-- The isomorphism `A ⊗_A N ≅ N` is natural in `N`. -/
theorem tensorModuleNatTrans_app_regularModule (f : N ⟶ N') :
    (tensorModuleNatTrans f).app (regularModule A) =
      (tensorRegularIso N).hom ≫ f.rightHom ≫ (tensorRegularIso N').inv := by
  refine Eq.trans ((Iso.eq_comp_inv _).2 ?_) (Category.assoc _ _ _)
  refine tensorObj_hom_ext N (regularModule A) _ _ fun x y ↦ ?_
  have h : f.rightHom.toFun (leftActionTotal A B N.rightModule N.leftAction.1 x y) =
      leftActionTotal A B N'.rightModule N'.leftAction.1 x (f.rightHom.toFun y) := by
    induction x using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | @homogeneous m a => exact Hom.map_leftActionTotal A B f m a a.2 y
  exact ((congrArg (tensorRegularIso N').hom.toFun (tensorHomOfBimoduleHom_pure f _ x y)).trans
    (tensorRegularIso_hom_pure N' x _)).trans
      (h.symm.trans (congrArg f.rightHom.toFun (tensorRegularIso_hom_pure N x y)).symm)

/-- If `f : N ⟶ N'` is a quasi-isomorphism, then `A ⊗_A^𝐋 N ⟶ A ⊗_A^𝐋 N'` is an isomorphism. -/
private theorem isIso_derivedTensorNatTrans_app_regularModule (f : N ⟶ N')
    (hf : QuasiIso ((forgetToCochainComplex B).map f.rightHom)) :
    IsIso ((derivedTensorNatTrans f).app
      ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A))) := by
  let X := (toHomotopyCategory A).obj (regularModule A)
  have hc (N : Bimodule A B) : IsIso ((derivedTensorFunctorCounit N).app X) :=
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal N X
      (leftOrthogonal_acyclic_toHomotopyCategory_regularModule A)
  have hq : IsIso ((toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).map f.rightHom) :=
    isIso_q_map_toHomotopyCategory_map _ hf
  have hq' : IsIso ((toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).map
      ((tensorRegularIso N).hom ≫ f.rightHom ≫ (tensorRegularIso N').inv)) := by
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  have hq'' : IsIso ((quasiIsomorphisms B).Q.map ((toHomotopyCategory B).map
      ((tensorModuleNatTrans f).app (regularModule A)))) := by
    rw [tensorModuleNatTrans_app_regularModule]
    exact hq'
  have : IsIso ((ordinaryTensorNatTrans f).app X) := by
    rw [ordinaryTensorNatTrans_app, tensorHomotopyNatTrans_app, Functor.map_comp, Functor.map_comp]
    infer_instance
  have : IsIso ((derivedTensorNatTrans f).app ((quasiIsomorphisms A).Q.obj X) ≫
      (derivedTensorFunctorCounit N').app X) := by
    rw [derivedTensorNatTrans_app_comp_counit]
    infer_instance
  exact (isIso_comp_right_iff _ ((derivedTensorFunctorCounit N').app X)).1 this

/-- A quasi-isomorphism `f : N ⟶ N'` of differential graded `(A, B)`-bimodules induces an
isomorphism `- ⊗_A^𝐋 N ⟶ - ⊗_A^𝐋 N'` of functors `D(A, d) ⥤ D(B, d)`. -/
@[stacks 09S3 "the second assertion"]
theorem isIso_derivedTensorNatTrans (f : N ⟶ N')
    (hf : QuasiIso ((forgetToCochainComplex B).map f.rightHom)) : IsIso (derivedTensorNatTrans f) :=
  isIso_of_isIso_app_regularModule _ (isIso_derivedTensorNatTrans_app_regularModule f hf)

end DifferentialGraded.Bimodule
