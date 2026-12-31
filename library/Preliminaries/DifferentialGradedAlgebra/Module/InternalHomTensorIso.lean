/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomTensorIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Shift.DetectingCommShift
public import Preliminaries.Categories.Localization.LiftNatTransCommShift
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorTriangulated
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorUnit
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryDevissage
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedHomCoproducts
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorFunctor
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorHomAdjunction
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorNatTransCommShift
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorTriangulated
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomCommShift
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomTensorComparison
public import Preliminaries.DifferentialGradedAlgebra.Module.RegularModuleCompact
public import Preliminaries.MoreOnAlgebra.Devissage.CompactGeneratedNatTransPositions
public import Preliminaries.Tags.StacksAttribute

/-!
# The functor `RHom(T, -)` as a derived tensor product

Let `T` be a differential graded `(A, B)`-bimodule, compact in `D(B, d)`, and let `S = Hom_B(T, B)`.
If `S ⟶ RHom(T, B)` is an isomorphism in `D(A, d)`, then `N ⊗_B^𝐋 S ≅ RHom(T, N)`, functorially in
the object `N` of `D(B, d)`.

## Main definitions

* `DifferentialGraded.Bimodule.derivedEvalNatTrans`: the morphism `- ⊗_B^𝐋 S ⟶ RHom(T, -)`.
* `DifferentialGraded.Bimodule.derivedTensorHomDualFunctorIso`: the isomorphism
  `- ⊗_B^𝐋 S ≅ RHom(T, -)`.

## Main results

* `DifferentialGraded.Bimodule.evalModuleNatTrans_commShift`: the morphism `- ⊗_B S ⟶ Hom_B(T, -)`
  commutes with shifts.
* `DifferentialGraded.Bimodule.isIso_derivedEvalNatTrans`: the morphism `- ⊗_B^𝐋 S ⟶ RHom(T, -)` is
  an isomorphism.

## References

* [Stacks Project, Tag 0BZ0](https://stacks.math.columbia.edu/tag/0BZ0)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra.{u, u} R}

/-- Two bilinear maps on `N × Hom_B(T, B)` that agree on homogeneous elements are equal. -/
private theorem bilinear_ext_of_homogeneous (T : Bimodule A B)
    (N : DifferentialGradedModule.{u, u, u} B) {Z : Type*} [AddCommGroup Z] [Module R Z]
    (F G : N.M →ₗ[R] (homDualModule T).M →ₗ[R] Z)
    (h : ∀ (q p : ℤ) (x : N.grading q) (f : (homDualModule T).grading p), F x.1 f.1 = G x.1 f.1)
    (y : N.M) (f : (homDualModule T).M) : F y f = G y f := by
  induction y using DirectSum.Decomposition.inductionOn N.grading with
  | zero => simp
  | @homogeneous q x =>
    induction f using DirectSum.Decomposition.inductionOn (homDualModule T).grading with
    | zero => simp
    | @homogeneous p g => exact h q p x g
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

/-- The isomorphism `Hom_B(T, M)[n] ≅ Hom_B(T, M[n])` carries `x · f` to `x · f`, for homogeneous
`x` and `f`. -/
theorem homPresentationShiftIso_hom_evalTotal_graded (T : Bimodule A B)
    (M : DifferentialGradedModule.{u, u, u} B) (n q p : ℤ)
    (x : (DifferentialGradedModule.shift M n).grading q)
    (f : (homDualModule T).grading p) :
    (homPresentationShiftIso A B T.rightModule T.leftAction M n).hom.toFun
        (evalTotal T M x.1 f.1) =
      evalTotal T (DifferentialGradedModule.shift M n) x.1 f.1 := by
  set hpsi := (homPresentationShiftIso A B T.rightModule T.leftAction M n).hom
  let xM : M.grading (q + n) := ⟨x.1, x.property⟩
  let u : (homPresentation T M).module.grading (q + p + n) :=
    ⟨evalTotal T M x.1 f.1, mem_grading_congr (show q + n + p = q + p + n by lia)
      (evalTotal_mem T M (q + n) p xM f)⟩
  have hw : hpsi.toFun (evalTotal T M x.1 f.1) ∈
      (homPresentation T (DifferentialGradedModule.shift M n)).module.grading (q + p) :=
    hpsi.map_grading (q + p) u.1 u.property
  refine Eq.trans ((homPresentation T
    (DifferentialGradedModule.shift M n)).coe_eq_of_homogeneousEquiv
    rfl ⟨hpsi.toFun (evalTotal T M x.1 f.1), hw⟩ (evalGraded T x f) ?_)
    (evalTotal_eq_evalGraded T (DifferentialGradedModule.shift M n) x f).symm
  intro k t
  refine Eq.trans (homPresentationShiftIso_apply A B T.rightModule T.leftAction M n
    (q + p) k u t) ?_
  refine Eq.trans (homogeneousEquiv_val_apply_congr (homPresentation T M)
    (show q + p + n = q + n + p by lia) u (evalGraded T xM f)
    (evalTotal_eq_evalGraded T M xM f) t) ?_
  have hev : ∀ (N : DifferentialGradedModule.{u, u, u} B) (m : ℤ) (z : N.grading m),
      (((homPresentation T N).homogeneousEquiv (m + p) (evalGraded T z f)).1 t : N.M) =
        MulOpposite.op ((((homDualPresentation T).homogeneousEquiv p) f).1
          (t : T.rightModule.M)) • z.1 := fun N m z ↦ by
    rw [homogeneousEquiv_evalGraded, evalPair_apply]
  exact (hev M (q + n) xM).trans (hev (DifferentialGradedModule.shift M n) q x).symm

/-- The isomorphism `Hom_B(T, M)[n] ≅ Hom_B(T, M[n])` carries `y · f` to `y · f`. -/
theorem homPresentationShiftIso_hom_evalTotal (T : Bimodule A B)
    (M : DifferentialGradedModule.{u, u, u} B) (n : ℤ) (y : M.M)
    (f : (homDualModule T).M) :
    (homPresentationShiftIso A B T.rightModule T.leftAction M n).hom.toFun
        (evalTotal T M y f) =
      evalTotal T (DifferentialGradedModule.shift M n) y f := by
  exact bilinear_ext_of_homogeneous T (DifferentialGradedModule.shift M n)
    ((evalTotal T M).compr₂
      (homPresentationShiftIso A B T.rightModule T.leftAction M n).hom.toFun)
    (evalTotal T (DifferentialGradedModule.shift M n))
    (homPresentationShiftIso_hom_evalTotal_graded T M n) y f

/-- The morphism `- ⊗_B S ⟶ Hom_B(T, -)` commutes with shifts. -/
instance evalModuleNatTrans_commShift (T : Bimodule A B) :
    NatTrans.CommShift (evalModuleNatTrans T) ℤ := by
  refine ⟨fun n ↦ ?_⟩
  ext M
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  refine tensorObj_hom_ext (homDualBimodule T) (DifferentialGradedModule.shift M n) _ _
    fun x y ↦ ?_
  set e := homPresentationShiftIso A B T.rightModule T.leftAction M n
  have hkey : e.inv.toFun (evalTotal T (DifferentialGradedModule.shift M n) x y) =
      evalTotal T M x y := by
    rw [← homPresentationShiftIso_hom_evalTotal T M n x y]
    exact LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun e.hom_inv_id) _
  have hL : ((CategoryTheory.shiftFunctor (DifferentialGradedModule A) n).map
        ((evalModuleNatTrans T).app M)).toFun
        ((((tensorCompFunctor (homDualBimodule T)).commShiftIso n).hom.app M).toFun
          (((tensorDGFunctor (homDualBimodule T)).pure
            (DifferentialGradedModule.shift M n)).toLinearMap x y)) =
      evalTotal T M x y := by
    rw [commShiftIso_tensorCompFunctor_hom_app]
    refine Eq.trans (congrArg
      (fun z : ((tensorDGFunctor (homDualBimodule T)).functor.obj M).M ↦
        ((evalModuleNatTrans T).app M).toFun z)
      (tensorShiftIso_inv_pure (homDualBimodule T) M n x y)) ?_
    exact evalHom_pure T M x y
  exact hL.trans ((congrArg e.inv.toFun
    (evalHom_pure T (DifferentialGradedModule.shift M n) x y)).trans hkey).symm

/-- The morphism `M ⊗_B S ⟶ Hom_B(T, M)` in `K(A, d)`, natural in the module `M`, commutes with
shifts. -/
instance evalHomotopyNatTransAux_commShift (T : Bimodule A B) :
    NatTrans.CommShift (evalHomotopyNatTransAux T) ℤ :=
  inferInstanceAs (NatTrans.CommShift
    ((tensorCompFunctorQuotientIso (homDualBimodule T)).inv ≫
      Functor.whiskerRight (evalModuleNatTrans T) (toHomotopyCategory A) ≫
        (homHomotopyDescent T.rightModule T.leftAction).inv) ℤ)

/-- The morphism `- ⊗_B S ⟶ Hom_B(T, -)` of functors on `K(B, d)` commutes with shifts. -/
instance evalHomotopyNatTrans_commShift (T : Bimodule A B) :
    NatTrans.CommShift (evalHomotopyNatTrans T) ℤ := by
  have h : NatTrans.CommShift
      (Functor.whiskerLeft (CategoryTheory.Quotient.functor (homotopyRel B))
        (evalHomotopyNatTrans T)) ℤ := by
    rw [show Functor.whiskerLeft (CategoryTheory.Quotient.functor (homotopyRel B))
        (evalHomotopyNatTrans T) = evalHomotopyNatTransAux T from
      CategoryTheory.whiskerLeft_natTransLift _]
    infer_instance
  exact NatTrans.commShift_of_whiskerLeft (toHomotopyCategory B) (evalHomotopyNatTrans T) h

/-- The morphism `- ⊗_B S ⟶ Hom_B(T, -)` of functors `K(B, d) ⥤ D(A, d)` commutes with shifts. -/
instance evalToDerivedCategoryNatTrans_commShift (T : Bimodule A B) :
    NatTrans.CommShift (evalToDerivedCategoryNatTrans T) ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (Functor.whiskerRight (evalHomotopyNatTrans T) (quasiIsomorphisms A).Q) ℤ)

/-- The composite `M ⊗_B^𝐋 S ⟶ M ⊗_B S ⟶ Hom_B(T, M) ⟶ RHom(T, M)` for `M` in `K(B, d)`. -/
def evalDerivedAux (T : Bimodule A B) :
    (quasiIsomorphisms B).Q ⋙ derivedTensorFunctor (homDualBimodule T) ⟶
      (quasiIsomorphisms B).Q ⋙ (derivedHomData A B T.rightModule T.leftAction).functor :=
  derivedTensorFunctorCounit (homDualBimodule T) ≫ evalToDerivedCategoryNatTrans T ≫
    (derivedHomData A B T.rightModule T.leftAction).comparison

/-- The composite `M ⊗_B^𝐋 S ⟶ M ⊗_B S ⟶ Hom_B(T, M) ⟶ RHom(T, M)` commutes with shifts. -/
instance evalDerivedAux_commShift (T : Bimodule A B) :
    NatTrans.CommShift (evalDerivedAux T) ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (derivedTensorFunctorCounit (homDualBimodule T) ≫ evalToDerivedCategoryNatTrans T ≫
      (derivedHomData A B T.rightModule T.leftAction).comparison) ℤ)

/-- The morphism `- ⊗_B^𝐋 S ⟶ RHom(T, -)` of functors `D(B, d) ⥤ D(A, d)`. -/
def derivedEvalNatTrans (T : Bimodule A B) :
    derivedTensorFunctor (homDualBimodule T) ⟶
      (derivedHomData A B T.rightModule T.leftAction).functor :=
  Localization.liftNatTrans (quasiIsomorphisms B).Q (quasiIsomorphisms B)
    ((quasiIsomorphisms B).Q ⋙ derivedTensorFunctor (homDualBimodule T))
    ((quasiIsomorphisms B).Q ⋙ (derivedHomData A B T.rightModule T.leftAction).functor)
    (derivedTensorFunctor (homDualBimodule T))
    (derivedHomData A B T.rightModule T.leftAction).functor (evalDerivedAux T)

/-- The morphism `- ⊗_B^𝐋 S ⟶ RHom(T, -)` commutes with shifts. -/
instance derivedEvalNatTrans_commShift (T : Bimodule A B) :
    NatTrans.CommShift (derivedEvalNatTrans T) ℤ :=
  Localization.liftNatTrans_compLeft_commShift (quasiIsomorphisms B).Q (quasiIsomorphisms B)
    (derivedTensorFunctor (homDualBimodule T))
    (derivedHomData A B T.rightModule T.leftAction).functor ℤ (evalDerivedAux T)

/-- At a module `X` the morphism `- ⊗_B^𝐋 S ⟶ RHom(T, -)` is
`X ⊗_B^𝐋 S ⟶ X ⊗_B S ⟶ Hom_B(T, X) ⟶ RHom(T, X)`. -/
theorem derivedEvalNatTrans_app_q (T : Bimodule A B) (X : HomotopyCategory B) :
    (derivedEvalNatTrans T).app ((quasiIsomorphisms B).Q.obj X) =
      (evalDerivedAux T).app X := by
  simp [derivedEvalNatTrans]

/-- The element `x · f` of `Hom_B(T, B)` is the product of `x` and `f` for the left action of `B`,
for homogeneous `x` and `f`. -/
theorem evalTotal_regular_graded (T : Bimodule A B) (n p : ℤ) (x : B.grading n)
    (f : (homDualModule T).grading p) :
    evalTotal T (regularModule B) x.1 f.1 =
      leftActionTotal B A (homDualModule T) (homDualBimodule T).leftAction.1 x.1 f.1 := by
  have hR : leftActionTotal B A (homDualModule T) (homDualBimodule T).leftAction.1 x.1 f.1 =
      (homDualSmul T x f : (homDualModule T).M) := by
    rw [leftActionTotal_apply B A (homDualModule T) (homDualBimodule T).leftAction.1 n x]
    exact totalizeCochain_apply_of_eq A (homDualModule T) n p (p + n) rfl _ f
  rw [hR, evalTotal_eq_evalGraded T (regularModule B) x f]
  refine (homPresentation T (regularModule B)).coe_eq_of_homogeneousEquiv
    (show n + p = p + n by lia) (evalGraded T x f) (homDualSmul T x f) ?_
  intro k t
  rw [homogeneousEquiv_evalGraded, evalPair_apply,
    homDualBimodule_action_apply T n p k x f t, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]

/-- The element `x · f` of `Hom_B(T, B)` is the product of `x` and `f` for the left action of `B`.
-/
theorem evalTotal_regular (T : Bimodule A B) (x : (regularModule B).M)
    (f : (homDualModule T).M) :
    evalTotal T (regularModule B) x f =
      leftActionTotal B A (homDualModule T) (homDualBimodule T).leftAction.1 x f := by
  exact bilinear_ext_of_homogeneous T (regularModule B) (evalTotal T (regularModule B))
    (leftActionTotal B A (homDualModule T) (homDualBimodule T).leftAction.1)
    (evalTotal_regular_graded T) x f

/-- The morphism `B ⊗_B Hom_B(T, B) ⟶ Hom_B(T, B)` is the isomorphism `b ⊗ f ↦ b f`. -/
theorem evalHom_regular (T : Bimodule A B) :
    evalHom T (regularModule B) = (tensorRegularIso (homDualBimodule T)).hom :=
  tensorObj_hom_ext (homDualBimodule T) (regularModule B) _ _ fun x y ↦
    (evalHom_pure T (regularModule B) x y).trans
      ((evalTotal_regular T x y).trans (tensorRegularIso_hom_pure (homDualBimodule T) x y).symm)

/-- The morphism `B ⊗_B Hom_B(T, B) ⟶ Hom_B(T, B)` is an isomorphism in `D(A, d)`. -/
theorem isIso_evalToDerivedCategoryNatTrans_app_regular (T : Bimodule A B) :
    IsIso ((evalToDerivedCategoryNatTrans T).app
      ((toHomotopyCategory B).obj (regularModule B))) := by
  have : IsIso ((evalModuleNatTrans T).app (regularModule B)) :=
    (congrArg (fun f ↦ IsIso f) (evalHom_regular T)).mpr
      (tensorRegularIso (homDualBimodule T)).isIso_hom
  have : IsIso ((evalHomotopyNatTrans T).app ((toHomotopyCategory B).obj (regularModule B))) := by
    rw [evalHomotopyNatTrans_app]
    infer_instance
  exact ((quasiIsomorphisms A).Q.mapIso (asIso ((evalHomotopyNatTrans T).app
    ((toHomotopyCategory B).obj (regularModule B))))).isIso_hom

/-- Let `T` be compact in `D(B, d)` such that `Hom_B(T, B) ⟶ RHom(T, B)` is an isomorphism.  Then
`N ⊗_B^𝐋 Hom_B(T, B) ⟶ RHom(T, N)` is an isomorphism for all `N`. -/
theorem isIso_derivedEvalNatTrans (T : Bimodule A B)
    (h1 : IsCompactObject.{u}
      ((toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).obj T.rightModule))
    (h2 : IsIso ((derivedHomData A B T.rightModule T.leftAction).comparison.app
      ((toHomotopyCategory B).obj (regularModule B)))) :
    IsIso (derivedEvalNatTrans T) := by
  have : IsCompactObject.{u} ((derivedTensorFunctor T).obj
      ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A))) :=
    isCompactObject_of_iso (derivedTensorRegularIso T) h1
  have := preservesColimitsOfShape_discrete_derivedHomFunctor T
  have := isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal (homDualBimodule T) _
    (leftOrthogonal_acyclic_toHomotopyCategory_regularModule B)
  have := isIso_evalToDerivedCategoryNatTrans_app_regular T
  have : IsIso ((evalDerivedAux T).app ((toHomotopyCategory B).obj (regularModule B))) := by
    rw [evalDerivedAux, NatTrans.comp_app, NatTrans.comp_app]
    infer_instance
  exact isIso_of_isIso_app_regularModule _ ((derivedEvalNatTrans_app_q T _).symm ▸ this)

/-- Let `T` be a differential graded `(A, B)`-bimodule such that

1. `T` is a compact object of `D(B, d)`;
2. the morphism `Hom_B(T, B) ⟶ RHom(T, B)` is an isomorphism in `D(A, d)`.

Then `N ⊗_B^𝐋 Hom_B(T, B) ≅ RHom(T, N)`, functorially in the object `N` of `D(B, d)`. -/
@[stacks 0BZ0 "the second assertion: the functorial isomorphism N ⊗_B^L S ≅ RHom(T, N)"]
def derivedTensorHomDualFunctorIso (T : Bimodule A B)
    (h1 : IsCompactObject.{u}
      ((toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).obj T.rightModule))
    (h2 : IsIso ((derivedHomData A B T.rightModule T.leftAction).comparison.app
      ((toHomotopyCategory B).obj (regularModule B)))) :
    derivedTensorFunctor (homDualBimodule T) ≅
      (derivedHomData A B T.rightModule T.leftAction).functor :=
  have := isIso_derivedEvalNatTrans T h1 h2
  asIso (derivedEvalNatTrans T)

end DifferentialGraded.Bimodule

end
