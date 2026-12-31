/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorBimoduleMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorTriangulated
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorFunctor
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorHomAdjunction
public import Preliminaries.Tags.StacksAttribute

/-!
# The morphism of tensor functors induced by a homomorphism of bimodules

Let `f : N ⟶ N'` be a homomorphism of differential graded `(A, B)`-bimodules. The homomorphisms
`M ⊗_A N ⟶ M ⊗_A N'`, `x ⊗ y ↦ x ⊗ f(y)`, form morphisms of functors on differential graded modules,
on `K(A, d)` and on `D(A, d)`.

## Main definitions

* `DifferentialGraded.Bimodule.tensorModuleNatTrans`: the morphism `- ⊗_A N ⟶ - ⊗_A N'` on modules.
* `DifferentialGraded.Bimodule.tensorHomotopyNatTrans`: the morphism `- ⊗_A N ⟶ - ⊗_A N'` on
  `K(A, d)`.
* `DifferentialGraded.Bimodule.derivedTensorNatTrans`: the morphism `- ⊗_A^𝐋 N ⟶ - ⊗_A^𝐋 N'` on
  `D(A, d)`.

## References

* [Stacks Project, Tag 09S3](https://stacks.math.columbia.edu/tag/09S3)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R}

/-- The universal pure tensor of `M ⊗_A N'`, read through `f` as a balanced bilinear map out of
`M` and `N`: it sends `(x, y)` to the pure tensor `x ⊗ f(y)`. -/
private def tensorBilinearOfHom {N N' : Bimodule A B} (f : N ⟶ N')
    (M : DifferentialGradedModule A) :
    BalancedBilinearMap M N ((tensorDGFunctor N').functor.obj M) where
  toLinearMap := ((tensorDGFunctor N').pure M).toLinearMap.compl₂ f.rightHom.toFun
  map_grading p q x y :=
    ((tensorDGFunctor N').pure M).map_grading p q x (f.rightHom.gradedMap q y)
  map_d p x y := by
    have hd : f.rightHom.toFun (N.rightModule.d y) = N'.rightModule.d (f.rightHom.toFun y) :=
      LinearMap.congr_fun f.rightHom.map_d y
    change ((tensorDGFunctor N').functor.obj M).d
        (((tensorDGFunctor N').pure M).toLinearMap x (f.rightHom.toFun y)) = _
    rw [((tensorDGFunctor N').pure M).map_d p x (f.rightHom.toFun y)]
    change _ = ((tensorDGFunctor N').pure M).toLinearMap (M.d x) (f.rightHom.toFun y) +
      (p.negOnePow : ℤ) • ((tensorDGFunctor N').pure M).toLinearMap x
        (f.rightHom.toFun (N.rightModule.d y))
    rw [hd]
  balance p q n x y a := by
    have h := ((tensorDGFunctor N').pure M).balance p q n x (f.rightHom.gradedMap q y) a
    change ((tensorDGFunctor N').pure M).toLinearMap
        (MulOpposite.op (a : A.A) • (x : M.M)) (f.rightHom.toFun (y : N.rightModule.M)) = _
    change _ = ((tensorDGFunctor N').pure M).toLinearMap x
      (f.rightHom.toFun ((show N.rightModule.grading (q + n) from
        (N.leftAction.1.action n a).v q (q + n) (by lia) y) : N.rightModule.M))
    rw [f.map_left n q a y]
    exact h
  map_right x y b := by
    change ((tensorDGFunctor N').pure M).toLinearMap x
      (f.rightHom.toFun (MulOpposite.op b • y)) = _
    rw [f.rightHom.map_smul y b]
    exact ((tensorDGFunctor N').pure M).map_right x (f.rightHom.toFun y) b

/-- The homomorphism `M ⊗_A N ⟶ M ⊗_A N'`, `x ⊗ y ↦ x ⊗ f(y)`, of a homomorphism `f : N ⟶ N'` of
bimodules. -/
@[no_expose]
def tensorHomOfBimoduleHom {N N' : Bimodule A B} (f : N ⟶ N')
    (M : DifferentialGradedModule A) :
    DifferentialGradedModule.Hom ((tensorDGFunctor N).functor.obj M)
      ((tensorDGFunctor N').functor.obj M) :=
  ((tensorDGFunctor N).universal M ((tensorDGFunctor N').functor.obj M)
    (tensorBilinearOfHom f M)).choose

/-- `1 ⊗ f` sends the pure tensor `x ⊗ y` to the pure tensor `x ⊗ f(y)`. -/
theorem tensorHomOfBimoduleHom_pure {N N' : Bimodule A B} (f : N ⟶ N')
    (M : DifferentialGradedModule A) (x : M.M) (y : N.rightModule.M) :
    (tensorHomOfBimoduleHom f M).toFun (((tensorDGFunctor N).pure M).toLinearMap x y) =
      ((tensorDGFunctor N').pure M).toLinearMap x (f.rightHom.toFun y) :=
  ((tensorDGFunctor N).universal M ((tensorDGFunctor N').functor.obj M)
    (tensorBilinearOfHom f M)).choose_spec.1 x y

/-- Tensoring with the identity of a bimodule is the identity. -/
theorem tensorHomOfBimoduleHom_id (N : Bimodule A B) (M : DifferentialGradedModule A) :
    tensorHomOfBimoduleHom (𝟙 N) M =
      DifferentialGradedModule.Hom.id ((tensorDGFunctor N).functor.obj M) :=
  tensorObj_hom_ext N M _ _ fun _ _ ↦ tensorHomOfBimoduleHom_pure ..

/-- Tensoring with a composite of homomorphisms of bimodules is the composite. -/
theorem tensorHomOfBimoduleHom_comp {N N' N'' : Bimodule A B} (f : N ⟶ N') (g : N' ⟶ N'')
    (M : DifferentialGradedModule A) :
    tensorHomOfBimoduleHom (f ≫ g) M =
      DifferentialGradedModule.Hom.comp (tensorHomOfBimoduleHom g M)
        (tensorHomOfBimoduleHom f M) :=
  tensorObj_hom_ext N M _ _ fun x y ↦ (tensorHomOfBimoduleHom_pure (f ≫ g) M x y).trans
    ((congrArg (tensorHomOfBimoduleHom g M).toFun (tensorHomOfBimoduleHom_pure f M x y)).trans
      (tensorHomOfBimoduleHom_pure g M x (f.rightHom.toFun y))).symm

/-- The morphism `- ⊗_A N ⟶ - ⊗_A N'` of functors on differential graded `A`-modules induced by
`f : N ⟶ N'`. -/
def tensorModuleNatTrans {N N' : Bimodule A B} (f : N ⟶ N') :
    tensorCompFunctor N ⟶ tensorCompFunctor N' where
  app M := tensorHomOfBimoduleHom f M
  naturality L M g := by
    refine tensorObj_hom_ext N L _ _ fun x y ↦ ?_
    change (tensorHomOfBimoduleHom f M).toFun
        (((tensorCompFunctor N).map g).toFun (((tensorDGFunctor N).pure L).toLinearMap x y)) =
      ((tensorCompFunctor N').map g).toFun
        ((tensorHomOfBimoduleHom f L).toFun (((tensorDGFunctor N).pure L).toLinearMap x y))
    rw [tensorCompFunctor_map_pure, tensorHomOfBimoduleHom_pure, tensorHomOfBimoduleHom_pure,
      tensorCompFunctor_map_pure]

/-- At `M` the morphism `tensorModuleNatTrans f` is `x ⊗ y ↦ x ⊗ f(y)`. -/
@[simp] theorem tensorModuleNatTrans_app {N N' : Bimodule A B} (f : N ⟶ N')
    (M : DifferentialGradedModule A) :
    (tensorModuleNatTrans f).app M = tensorHomOfBimoduleHom f M := rfl

/-- The identity of `N` induces the identity of `- ⊗_A N`. -/
@[simp] theorem tensorModuleNatTrans_id (N : Bimodule A B) :
    tensorModuleNatTrans (𝟙 N) = 𝟙 (tensorCompFunctor N) :=
  NatTrans.ext (funext fun M ↦ tensorHomOfBimoduleHom_id N M)

/-- The composite `f ≫ g` induces the composite of the morphisms induced by `f` and `g`. -/
@[simp] theorem tensorModuleNatTrans_comp {N N' N'' : Bimodule A B} (f : N ⟶ N') (g : N' ⟶ N'') :
    tensorModuleNatTrans (f ≫ g) = tensorModuleNatTrans f ≫ tensorModuleNatTrans g :=
  NatTrans.ext (funext fun M ↦ tensorHomOfBimoduleHom_comp f g M)

/-- `1 ⊗ f` on the homotopy categories, before descending along the quotient: the transformation
`tensorModuleNatTrans f` read through `tensorCompFunctorQuotientIso`, the compatibility of the
tensor product with the passage to homotopy classes. -/
private def tensorHomotopyNatTransAux {N N' : Bimodule A B} (f : N ⟶ N') :
    toHomotopyCategory A ⋙ tensorHomotopyFunctor N ⟶
      toHomotopyCategory A ⋙ tensorHomotopyFunctor N' :=
  (tensorCompFunctorQuotientIso N).inv ≫
    Functor.whiskerRight (tensorModuleNatTrans f) (toHomotopyCategory B) ≫
      (tensorCompFunctorQuotientIso N').hom

/-- The morphism `- ⊗_A N ⟶ - ⊗_A N'` of functors `K(A, d) ⥤ K(B, d)` induced by `f : N ⟶ N'`. -/
@[no_expose]
def tensorHomotopyNatTrans {N N' : Bimodule A B} (f : N ⟶ N') :
    tensorHomotopyFunctor N ⟶ tensorHomotopyFunctor N' :=
  CategoryTheory.Quotient.natTransLift (homotopyRel A) (tensorHomotopyNatTransAux f)

/-- The component of `1 ⊗ f` at the class of a differential graded module `M` is the class of
`M ⊗ N ⟶ M ⊗ N'`, through `tensorCompFunctorQuotientIso`. -/
theorem tensorHomotopyNatTrans_app {N N' : Bimodule A B} (f : N ⟶ N')
    (M : DifferentialGradedModule A) :
    (tensorHomotopyNatTrans f).app ((toHomotopyCategory A).obj M) =
      (tensorCompFunctorQuotientIso N).inv.app M ≫
        (toHomotopyCategory B).map ((tensorModuleNatTrans f).app M) ≫
          (tensorCompFunctorQuotientIso N').hom.app M := by
  change (tensorHomotopyNatTransAux f).app M = _
  rfl

/-- `1 ⊗ f` between the functors `K(A, d) ⥤ D(B, d)` whose left derived functors are `- ⊗_A^𝐋 N` and
`- ⊗_A^𝐋 N'`: the transformation on the homotopy categories, with the target localized at the
quasi-isomorphisms. -/
def ordinaryTensorNatTrans {N N' : Bimodule A B} (f : N ⟶ N') :
    tensorFunctorToDerivedCategory N ⟶ tensorFunctorToDerivedCategory N' :=
  Functor.whiskerRight (tensorHomotopyNatTrans f) (quasiIsomorphisms B).Q

/-- The component of `1 ⊗ f` with localized target is the image under the localization of its
component on the homotopy categories. -/
theorem ordinaryTensorNatTrans_app {N N' : Bimodule A B} (f : N ⟶ N') (X : HomotopyCategory A) :
    (ordinaryTensorNatTrans f).app X =
      (quasiIsomorphisms B).Q.map ((tensorHomotopyNatTrans f).app X) := rfl

/-- The morphism `- ⊗_A^𝐋 N ⟶ - ⊗_A^𝐋 N'` of functors `D(A, d) ⥤ D(B, d)` induced by `f : N ⟶ N'`.
-/
@[stacks 09S3 "the natural transformation 1 (x) f"]
def derivedTensorNatTrans {N N' : Bimodule A B} (f : N ⟶ N') :
    derivedTensorFunctor N ⟶ derivedTensorFunctor N' :=
  Functor.leftDerivedNatTrans (derivedTensorFunctor N) (derivedTensorFunctor N')
    (derivedTensorFunctorCounit N) (derivedTensorFunctorCounit N')
    (quasiIsomorphisms A) (ordinaryTensorNatTrans f)

/-- The component of `1 ⊗ f` at the image of an object of `K(A, d)` is ordinary tensoring with `f`,
through the comparisons `derivedTensorFunctorCounit` of the derived with the ordinary tensor
product.
-/
theorem derivedTensorNatTrans_app_comp_counit {N N' : Bimodule A B} (f : N ⟶ N')
    (X : HomotopyCategory A) :
    (derivedTensorNatTrans f).app ((quasiIsomorphisms A).Q.obj X) ≫
        (derivedTensorFunctorCounit N').app X =
      (derivedTensorFunctorCounit N).app X ≫ (ordinaryTensorNatTrans f).app X :=
  Functor.leftDerivedNatTrans_app (derivedTensorFunctor N) (derivedTensorFunctor N')
    (derivedTensorFunctorCounit N) (derivedTensorFunctorCounit N')
    (quasiIsomorphisms A) (ordinaryTensorNatTrans f) X

end DifferentialGraded.Bimodule

end
