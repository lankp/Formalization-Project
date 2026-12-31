/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorAssocHomotopy.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Shift.DetectingCommShift
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorAssocIso
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorNatTransCommShift

/-!
# Associativity of the tensor product with a bimodule on the homotopy categories

Let `N` be a differential graded `(A, B)`-bimodule and `N'` a differential graded `(B, C)`-bimodule.
The associativity isomorphism of the tensor functors on differential graded modules commutes with
the shift, and it descends to an isomorphism `- ⊗_A (N ⊗_B N') ≅ (- ⊗_A N) ⊗_B N'` of functors
`K(A, d) ⥤ K(C, d)`, which commutes with the shift as well.

## Main definitions

* `DifferentialGraded.Bimodule.tensorHomotopyFunctorAssocIso`: the isomorphism on `K(A, d)`

## Implementation notes

The restriction of the isomorphism to differential graded modules is a composite of seven
isomorphisms, with the associators written out: `NatTrans.CommShift` refers to a chosen
compatibility of each functor with the shift, and those of `(F ⋙ G) ⋙ H` and `F ⋙ (G ⋙ H)` are
different terms.

## References

* [Stacks Project, Tag 09LM](https://stacks.math.columbia.edu/tag/09LM)
* [Stacks Project, Tag 0BZ3](https://stacks.math.columbia.edu/tag/0BZ3)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule DifferentialGradedAlgebra

variable {R : Type u} [CommRing R] {A B C : DifferentialGradedAlgebra.{u, u} R}

/-- The shift isomorphism of `- ⊗_A N ⊗_B N'` on pure tensors. -/
private theorem tensorComp_commShiftIso_hom_pure (N : Bimodule A B) (N' : Bimodule B C)
    (M : DifferentialGradedModule.{u, u, u} A) (n : ℤ) (x : M.M) (y : N.rightModule.M)
    (y' : N'.rightModule.M) :
    (((tensorCompFunctor N ⋙ tensorCompFunctor N').commShiftIso n).hom.app M).toFun
        ((tensorPure N' (tensorObj N (DifferentialGradedModule.shift M n))).toLinearMap
          ((tensorPure N (DifferentialGradedModule.shift M n)).toLinearMap x y) y') =
      (tensorPure N' (tensorObj N M)).toLinearMap ((tensorPure N M).toLinearMap x y) y' := by
  rw [Functor.commShiftIso_comp_hom_app]
  change (((tensorCompFunctor N').commShiftIso n).hom.app ((tensorCompFunctor N).obj M)).toFun
    (((tensorCompFunctor N').map (((tensorCompFunctor N).commShiftIso n).hom.app M)).toFun _) = _
  refine (congrArg _
    ((tensorCompFunctor_map_pure N' (((tensorCompFunctor N).commShiftIso n).hom.app M)
    _ y').trans (congrArg (fun w ↦ (tensorPure N' (DifferentialGradedModule.shift
      (tensorObj N M) n)).toLinearMap w y') (tensorShiftIso_inv_pure N M n x y)))).trans ?_
  exact tensorShiftIso_inv_pure N' (tensorObj N M) n ((tensorPure N M).toLinearMap x y) y'

/-- Both sides of the compatibility with the shift send the pure tensor `x ⊗ (y ⊗ y')` of
`M[n] ⊗_A N''` to `(x ⊗ y) ⊗ y'`. -/
private theorem assocForward_commShift_pure (N : Bimodule A B) (N' : Bimodule B C)
    (M : DifferentialGradedModule.{u, u, u} A) (n : ℤ) (x : M.M) (y : N.rightModule.M)
    (y' : N'.rightModule.M) :
    ((CategoryTheory.shiftFunctor (DifferentialGradedModule C) n).map
          (assocForward N N' M)).toFun
        ((((tensorCompFunctor (compTensor N N')).commShiftIso n).hom.app M).toFun
          (assocPure N N' (DifferentialGradedModule.shift M n) x (compPure N N' y y'))) =
      (((tensorCompFunctor N ⋙ tensorCompFunctor N').commShiftIso n).hom.app M).toFun
        ((assocForward N N' (DifferentialGradedModule.shift M n)).toFun
          (assocPure N N' (DifferentialGradedModule.shift M n) x (compPure N N' y y'))) :=
  ((congrArg (assocForward N N' M).toFun
    (tensorShiftIso_inv_pure (compTensor N N') M n x (compPure N N' y y'))).trans
      (assocForward_pure N N' M x y y')).trans
    ((congrArg _ (assocForward_pure N N' (DifferentialGradedModule.shift M n) x y y')).trans
      (tensorComp_commShiftIso_hom_pure N N' M n x y y')).symm

/-- The compatibility of the associativity isomorphism with the shift, at an object. -/
private theorem assocForward_commShift_app (N : Bimodule A B) (N' : Bimodule B C)
    (M : DifferentialGradedModule.{u, u, u} A) (n : ℤ) :
    ((tensorCompFunctor (compTensor N N')).commShiftIso n).hom.app M ≫
        (CategoryTheory.shiftFunctor (DifferentialGradedModule C) n).map
          (assocForward N N' M) =
      assocForward N N' (DifferentialGradedModule.shift M n) ≫
        ((tensorCompFunctor N ⋙ tensorCompFunctor N').commShiftIso n).hom.app M := by
  refine tensorObj_hom_ext (compTensor N N') (DifferentialGradedModule.shift M n) _ _
    fun x z ↦ ?_
  have key : ((((tensorCompFunctor (compTensor N N')).commShiftIso n).hom.app M ≫
          (CategoryTheory.shiftFunctor (DifferentialGradedModule C) n).map
            (assocForward N N' M)).toFun.comp
        (assocPure N N' (DifferentialGradedModule.shift M n) x)) =
      ((assocForward N N' (DifferentialGradedModule.shift M n) ≫
          ((tensorCompFunctor N ⋙ tensorCompFunctor N').commShiftIso n).hom.app M).toFun.comp
        (assocPure N N' (DifferentialGradedModule.shift M n) x)) := by
    refine tensorObj_linearMap_ext N' N.rightModule _ _ fun y y' ↦ ?_
    exact assocForward_commShift_pure N N' M n x y y'
  exact LinearMap.congr_fun key z

/-- The associativity isomorphism of the tensor functors commutes with the shift. -/
instance assocForward_commShift (N : Bimodule A B) (N' : Bimodule B C) :
    NatTrans.CommShift (tensorCompFunctorAssocIso N N').hom ℤ := by
  constructor
  intro n
  ext M
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  exact assocForward_commShift_app N N' M n

/-- The isomorphism between tensoring with the composite bimodule and its descent to the homotopy
category (`tensorCompFunctorQuotientIso`), reversed. -/
def assocHomotopyStep₁ (N : Bimodule A B) (N' : Bimodule B C) :
    toHomotopyCategory A ⋙ tensorHomotopyFunctor (compTensor N N') ≅
      tensorCompFunctor (compTensor N N') ⋙ toHomotopyCategory C :=
  (tensorCompFunctorQuotientIso (compTensor N N')).symm

/-- The plain associativity isomorphism, with the target localized. -/
def assocHomotopyStep₂ (N : Bimodule A B) (N' : Bimodule B C) :
    tensorCompFunctor (compTensor N N') ⋙ toHomotopyCategory C ≅
      (tensorCompFunctor N ⋙ tensorCompFunctor N') ⋙ toHomotopyCategory C :=
  Functor.isoWhiskerRight (tensorCompFunctorAssocIso N N') (toHomotopyCategory C)

/-- The isomorphism `tensorCompFunctorQuotientIso` for `N'`, after tensoring with `N`. -/
def assocHomotopyStep₄ (N : Bimodule A B) (N' : Bimodule B C) :
    tensorCompFunctor N ⋙ tensorCompFunctor N' ⋙ toHomotopyCategory C ≅
      tensorCompFunctor N ⋙ toHomotopyCategory B ⋙ tensorHomotopyFunctor N' :=
  Functor.isoWhiskerLeft (tensorCompFunctor N) (tensorCompFunctorQuotientIso N')

/-- The isomorphism `tensorCompFunctorQuotientIso` for `N`, followed by tensoring with `N'`. -/
def assocHomotopyStep₆ (N : Bimodule A B) (N' : Bimodule B C) :
    (tensorCompFunctor N ⋙ toHomotopyCategory B) ⋙ tensorHomotopyFunctor N' ≅
      (toHomotopyCategory A ⋙ tensorHomotopyFunctor N) ⋙ tensorHomotopyFunctor N' :=
  Functor.isoWhiskerRight (tensorCompFunctorQuotientIso N) (tensorHomotopyFunctor N')

/-- The associativity isomorphism, restricted along the quotient by homotopy: the plain
associativity isomorphism read through `tensorCompFunctorQuotientIso`, the compatibility of the
tensor product with the passage to homotopy classes. -/
def assocHomotopyAux (N : Bimodule A B) (N' : Bimodule B C) :
    toHomotopyCategory A ⋙ tensorHomotopyFunctor (compTensor N N') ≅
      toHomotopyCategory A ⋙ (tensorHomotopyFunctor N ⋙ tensorHomotopyFunctor N') :=
  assocHomotopyStep₁ N N' ≪≫ assocHomotopyStep₂ N N' ≪≫
    Functor.associator (tensorCompFunctor N) (tensorCompFunctor N') (toHomotopyCategory C) ≪≫
      assocHomotopyStep₄ N N' ≪≫
        (Functor.associator (tensorCompFunctor N) (toHomotopyCategory B)
          (tensorHomotopyFunctor N')).symm ≪≫
          assocHomotopyStep₆ N N' ≪≫
            Functor.associator (toHomotopyCategory A) (tensorHomotopyFunctor N)
              (tensorHomotopyFunctor N')

/-- The first step `assocHomotopyStep₁ N N'` commutes with the translation. -/
instance assocHomotopyStep₁_commShift (N : Bimodule A B) (N' : Bimodule B C) :
    NatTrans.CommShift (assocHomotopyStep₁ N N').hom ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (tensorCompFunctorQuotientIso (compTensor N N')).inv ℤ)

/-- The second step `assocHomotopyStep₂ N N'` commutes with the translation. -/
instance assocHomotopyStep₂_commShift (N : Bimodule A B) (N' : Bimodule B C) :
    NatTrans.CommShift (assocHomotopyStep₂ N N').hom ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (Functor.whiskerRight (tensorCompFunctorAssocIso N N').hom (toHomotopyCategory C)) ℤ)

/-- The fourth step `assocHomotopyStep₄ N N'` commutes with the translation. -/
instance assocHomotopyStep₄_commShift (N : Bimodule A B) (N' : Bimodule B C) :
    NatTrans.CommShift (assocHomotopyStep₄ N N').hom ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (Functor.whiskerLeft (tensorCompFunctor N) (tensorCompFunctorQuotientIso N').hom) ℤ)

/-- The sixth step `assocHomotopyStep₆ N N'` commutes with the translation. -/
instance assocHomotopyStep₆_commShift (N : Bimodule A B) (N' : Bimodule B C) :
    NatTrans.CommShift (assocHomotopyStep₆ N N').hom ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (Functor.whiskerRight (tensorCompFunctorQuotientIso N).hom (tensorHomotopyFunctor N')) ℤ)

/-- The associativity isomorphism restricted to differential graded modules commutes with the shift.
-/
instance assocHomotopyAux_commShift (N : Bimodule A B) (N' : Bimodule B C) :
    NatTrans.CommShift (assocHomotopyAux N N').hom ℤ := by
  have comp' {F G H : DifferentialGradedModule.{u, u, u} A ⥤ HomotopyCategory.{u, u, u} C}
      [F.CommShift ℤ] [G.CommShift ℤ] [H.CommShift ℤ] {α : F ⟶ G} {β : G ⟶ H}
      (_ : NatTrans.CommShift α ℤ) (_ : NatTrans.CommShift β ℤ) :
      NatTrans.CommShift (α ≫ β) ℤ := inferInstance
  have h1 : NatTrans.CommShift (assocHomotopyStep₁ N N').hom ℤ := inferInstance
  have h2 : NatTrans.CommShift (assocHomotopyStep₂ N N').hom ℤ := inferInstance
  have h3 : NatTrans.CommShift (Functor.associator (tensorCompFunctor N)
      (tensorCompFunctor N') (toHomotopyCategory C)).hom ℤ := inferInstance
  have h4 : NatTrans.CommShift (assocHomotopyStep₄ N N').hom ℤ := inferInstance
  have h5 : NatTrans.CommShift (Functor.associator (tensorCompFunctor N)
      (toHomotopyCategory B) (tensorHomotopyFunctor N')).inv ℤ := inferInstance
  have h6 : NatTrans.CommShift (assocHomotopyStep₆ N N').hom ℤ := inferInstance
  have h7 : NatTrans.CommShift (Functor.associator (toHomotopyCategory A)
      (tensorHomotopyFunctor N) (tensorHomotopyFunctor N')).hom ℤ := inferInstance
  exact comp' h1 (comp' h2 (comp' h3 (comp' h4 (comp' h5 (comp' h6 h7)))))

/-- Tensoring with the composite bimodule `N ⊗_B N'` is tensoring with `N` followed by tensoring
with `N'`, as functors `K(A, d) ⥤ K(C, d)`. -/
def tensorHomotopyFunctorAssocIso (N : Bimodule A B) (N' : Bimodule B C) :
    tensorHomotopyFunctor (compTensor N N') ≅
      tensorHomotopyFunctor N ⋙ tensorHomotopyFunctor N' where
  hom := CategoryTheory.Quotient.natTransLift (homotopyRel A) (assocHomotopyAux N N').hom
  inv := CategoryTheory.Quotient.natTransLift (homotopyRel A) (assocHomotopyAux N N').inv
  hom_inv_id := by
    rw [CategoryTheory.Quotient.comp_natTransLift, Iso.hom_inv_id,
      CategoryTheory.Quotient.natTransLift_id]
  inv_hom_id := by
    rw [CategoryTheory.Quotient.comp_natTransLift, Iso.inv_hom_id,
      CategoryTheory.Quotient.natTransLift_id]

/-- The associativity isomorphism on the homotopy categories, at the class of a module `M`, is
the restricted isomorphism `assocHomotopyAux N N'` at `M`. -/
theorem tensorHomotopyFunctorAssocIso_hom_app (N : Bimodule A B) (N' : Bimodule B C)
    (M : DifferentialGradedModule.{u, u, u} A) :
    (tensorHomotopyFunctorAssocIso N N').hom.app ((toHomotopyCategory A).obj M) =
      (assocHomotopyAux N N').hom.app M := rfl

/-- The associativity isomorphism on the homotopy categories commutes with the shift. -/
instance tensorHomotopyFunctorAssocIso_commShift (N : Bimodule A B) (N' : Bimodule B C) :
    NatTrans.CommShift (tensorHomotopyFunctorAssocIso N N').hom ℤ := by
  have hw : Functor.whiskerLeft (toHomotopyCategory A)
        (tensorHomotopyFunctorAssocIso N N').hom =
      (assocHomotopyAux N N').hom :=
    NatTrans.ext (funext fun M ↦ tensorHomotopyFunctorAssocIso_hom_app N N' M)
  have h : NatTrans.CommShift
      (Functor.whiskerLeft (toHomotopyCategory A)
        (tensorHomotopyFunctorAssocIso N N').hom) ℤ := by
    rw [hw]
    infer_instance
  exact NatTrans.commShift_of_whiskerLeft (toHomotopyCategory A)
    (tensorHomotopyFunctorAssocIso N N').hom h

end DifferentialGraded.Bimodule

end
