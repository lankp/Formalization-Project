/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorRegularRight.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorUnit
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorAlgebraComparison
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorLeftPropertyP
public import Preliminaries.DifferentialGradedAlgebra.Module.RegularModuleRepresents
public import Preliminaries.Tags.StacksAttribute

/-!
# Restriction of scalars as a tensor product

For a homomorphism `ψ : C → B` of differential graded algebras, `B` is a differential graded
`(B, C)`-bimodule. Restriction of scalars along `ψ` is the tensor product with this bimodule, on
differential graded modules and on derived categories.

## Main definitions

* `DifferentialGraded.Bimodule.regularRight`: the `(B, C)`-bimodule `B`
* `DifferentialGraded.Bimodule.tensorRegularRightIso`: the isomorphism `M ⊗_B B ≅ M|_C`
* `DifferentialGraded.Bimodule.tensorRegularRightNatIso`: the natural isomorphism `- ⊗_B B ≅ -|_C`
* `DifferentialGraded.Bimodule.derivedTensorRegularRightIso`: the isomorphism `- ⊗_B^𝐋 B ≅ -|_C` of
  functors `D(B, d) ⥤ D(C, d)`

## References

* [Stacks Project, Tag 0BYX](https://stacks.math.columbia.edu/tag/0BYX)
* [Stacks Project, Tag 09LM](https://stacks.math.columbia.edu/tag/09LM)
* [Stacks Project, Tag 09LS](https://stacks.math.columbia.edu/tag/09LS)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule DifferentialGradedAlgebra

variable {R : Type u} [CommRing R] {B C : DifferentialGradedAlgebra.{u, u} R}

/-- The `(B, C)`-bimodule `B` of a homomorphism `ψ : C → B`. -/
@[reducible] def regularRight (ψ : C.Hom B) : Bimodule B C where
  rightModule := restrictScalars ψ (regularModule B)
  leftAction := restrictScalarsBimoduleStructure ψ (regularBimoduleStructure (idHom B))

/-- The right action of `B` on `M` as a bilinear map. -/
private def rightActionBilinear (M : DifferentialGradedModule.{u, u, u} B) :
    M.M →ₗ[R] B.A →ₗ[R] M.M where
  toFun x :=
    { toFun := fun b ↦ MulOpposite.op b • x
      map_add' := by intros; simp [add_smul]
      map_smul' := by intros; simp [smul_assoc] }
  map_add' := by intros; ext; simp [smul_add]
  map_smul' := by
    intro r x; ext b
    exact smul_comm (MulOpposite.op b) r x

/-- The graded Leibniz rule for the right action, with an arbitrary scalar in the second
variable: both sides are additive in it, so the homogeneous case suffices. -/
private theorem rightAction_leibniz (M : DifferentialGradedModule.{u, u, u} B) (p : ℤ)
    (x : M.grading p) (y : B.A) :
    M.d (MulOpposite.op y • (x : M.M)) =
      MulOpposite.op y • M.d (x : M.M) +
        (p.negOnePow : ℤ) • (MulOpposite.op (B.d y) • (x : M.M)) := by
  induction y using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp
  | add y z hy hz =>
    simp only [MulOpposite.op_add, add_smul, map_add, hy, hz, smul_add]
    abel
  | @homogeneous q y => exact M.leibniz p q (x : M.M) y.1 x.property y.property

/-- The right action of `B` on `M` as a balanced bilinear map. -/
private def rightUnitorBilinear (ψ : C.Hom B) (M : DifferentialGradedModule.{u, u, u} B) :
    BalancedBilinearMap M (regularRight ψ) ((restrictScalarsFunctor ψ).obj M) where
  toLinearMap := rightActionBilinear M
  map_grading p q x y := M.smul_mem p q x.1 y.1 x.property y.property
  map_d p x y := rightAction_leibniz M p x y
  balance p q n x y a :=
    (op_smul_op_smul x.1 a.1 y.1).trans
      (congrArg (fun w : B.A ↦ MulOpposite.op w • x.1)
        (regularBimoduleStructure_action (idHom B) n q a y).symm)
  map_right x y b := by
    exact (op_smul_op_smul (α := B.A) (β := M.M) x y (ψ.toAlgebraHom b)).symm

/-- The homomorphism `M ⊗_B B → M|_C`, `x ⊗ b ↦ x b`. -/
private def rightUnitorHom (ψ : C.Hom B) (M : DifferentialGradedModule.{u, u, u} B) :
    DifferentialGradedModule.Hom ((tensorDGFunctor (regularRight ψ)).functor.obj M)
      ((restrictScalarsFunctor ψ).obj M) :=
  ((tensorDGFunctor (regularRight ψ)).universal M ((restrictScalarsFunctor ψ).obj M)
    (rightUnitorBilinear ψ M)).choose

private theorem rightUnitorHom_pure (ψ : C.Hom B) (M : DifferentialGradedModule.{u, u, u} B)
    (x : M.M) (y : B.A) :
    (rightUnitorHom ψ M).toFun
        (((tensorDGFunctor (regularRight ψ)).pure M).toLinearMap x y) =
      MulOpposite.op y • x :=
  ((tensorDGFunctor (regularRight ψ)).universal M ((restrictScalarsFunctor ψ).obj M)
    (rightUnitorBilinear ψ M)).choose_spec.1 x y

/-- In `M ⊗_B B` one has `x b ⊗ 1 = x ⊗ b`. -/
private theorem pure_op_smul_one (ψ : C.Hom B) (M : DifferentialGradedModule.{u, u, u} B)
    (x : M.M) (b : B.A) :
    ((tensorDGFunctor (regularRight ψ)).pure M).toLinearMap (MulOpposite.op b • x)
        (1 : B.A) =
      ((tensorDGFunctor (regularRight ψ)).pure M).toLinearMap x b := by
  induction b using DirectSum.Decomposition.inductionOn B.grading with
  | zero =>
    rw [MulOpposite.op_zero, zero_smul, map_zero, LinearMap.zero_apply]
    exact (map_zero (((tensorDGFunctor (regularRight ψ)).pure M).toLinearMap x)).symm
  | add b b' hb hb' =>
    rw [show MulOpposite.op (b + b') • x =
        MulOpposite.op b • x + MulOpposite.op b' • x from by
      rw [MulOpposite.op_add, add_smul], map_add, LinearMap.add_apply, hb, hb']
    exact (map_add (((tensorDGFunctor (regularRight ψ)).pure M).toLinearMap x) b b').symm
  | @homogeneous n b =>
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero =>
      rw [smul_zero, map_zero, LinearMap.zero_apply]
      exact (LinearMap.zero_apply _).symm
    | add x x' hx hx' =>
      simp only [smul_add, map_add, LinearMap.add_apply, hx, hx']
    | @homogeneous p x =>
      refine (((tensorDGFunctor (regularRight ψ)).pure M).balance p 0 n x
        ⟨(1 : B.A), SetLike.one_mem_graded B.grading⟩ b).trans ?_
      refine congrArg (((tensorDGFunctor (regularRight ψ)).pure M).toLinearMap (x : M.M)) ?_
      refine (regularBimoduleStructure_action (idHom B) n 0 b
        ⟨(1 : B.A), SetLike.one_mem_graded B.grading⟩).trans ?_
      simp

/-- The inclusion `x ↦ x ⊗ 1` of `M|_C` into `M ⊗_B B`. -/
private def rightUnitorInv (ψ : C.Hom B) (M : DifferentialGradedModule.{u, u, u} B) :
    DifferentialGradedModule.Hom ((restrictScalarsFunctor ψ).obj M)
      ((tensorDGFunctor (regularRight ψ)).functor.obj M) where
  toFun := LinearMap.flip ((tensorDGFunctor (regularRight ψ)).pure M).toLinearMap (1 : B.A)
  map_smul x c := by
    refine (pure_op_smul_one ψ M x (ψ.toAlgebraHom c)).trans ?_
    refine Eq.trans ?_
      (((tensorDGFunctor (regularRight ψ)).pure M).map_right x (1 : B.A) c)
    refine congrArg (((tensorDGFunctor (regularRight ψ)).pure M).toLinearMap x) ?_
    exact (one_mul (ψ.toAlgebraHom c)).symm
  map_grading n x hx := by
    have h := ((tensorDGFunctor (regularRight ψ)).pure M).map_grading n 0 ⟨x, hx⟩
      ⟨(1 : B.A), SetLike.one_mem_graded B.grading⟩
    rwa [add_zero] at h
  map_d := by
    have key : ∀ x : M.M,
        ((tensorDGFunctor (regularRight ψ)).pure M).toLinearMap (M.d x) (1 : B.A) =
          ((tensorDGFunctor (regularRight ψ)).functor.obj M).d
            (((tensorDGFunctor (regularRight ψ)).pure M).toLinearMap x (1 : B.A)) := by
      intro x
      induction x using DirectSum.Decomposition.inductionOn M.grading with
      | zero => simp
      | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
      | @homogeneous p x =>
        have h := ((tensorDGFunctor (regularRight ψ)).pure M).map_d p x (1 : B.A)
        rw [show (regularRight ψ).rightModule.d (1 : B.A) = 0 from d_one B, map_zero,
          smul_zero, add_zero] at h
        exact h.symm
    exact LinearMap.ext key

/-- The isomorphism `M ⊗_B B ≅ M|_C`, `x ⊗ b ↦ x b`, of right differential graded `C`-modules. -/
@[no_expose]
def tensorRegularRightIso (ψ : C.Hom B) (M : DifferentialGradedModule.{u, u, u} B) :
    tensorObj (regularRight ψ) M ≅ (restrictScalarsFunctor ψ).obj M where
  hom := rightUnitorHom ψ M
  inv := rightUnitorInv ψ M
  hom_inv_id := by
    refine tensorObj_hom_ext (regularRight ψ) M _ (DifferentialGradedModule.Hom.id _)
      fun x y ↦ ?_
    have key : ∀ z : B.A, (rightUnitorInv ψ M).toFun ((rightUnitorHom ψ M).toFun
        (((tensorDGFunctor (regularRight ψ)).pure M).toLinearMap x z)) =
          ((tensorDGFunctor (regularRight ψ)).pure M).toLinearMap x z := fun z ↦ by
      rw [show (rightUnitorHom ψ M).toFun
          (((tensorDGFunctor (regularRight ψ)).pure M).toLinearMap x z) =
            MulOpposite.op z • x from rightUnitorHom_pure ψ M x z]
      exact pure_op_smul_one ψ M x z
    exact key y
  inv_hom_id := by
    refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ ?_)
    have key : ∀ z : M.M, (rightUnitorHom ψ M).toFun
        (((tensorDGFunctor (regularRight ψ)).pure M).toLinearMap z (1 : B.A)) = z := fun z ↦
      (rightUnitorHom_pure ψ M z (1 : B.A)).trans (by rw [MulOpposite.op_one, one_smul])
    exact key x

/-- The right unitor sends the pure tensor `x ⊗ b` to `x b`, which determines it. -/
theorem tensorRegularRightIso_hom_pure (ψ : C.Hom B)
    (M : DifferentialGradedModule.{u, u, u} B) (x : M.M) (y : B.A) :
    (tensorRegularRightIso ψ M).hom.toFun
        (((tensorDGFunctor (regularRight ψ)).pure M).toLinearMap x y) =
      MulOpposite.op y • x :=
  rightUnitorHom_pure ψ M x y

/-- Restriction of scalars along `ψ : C → B` is the tensor product with the `(B, C)`-bimodule `B`,
naturally in the module. -/
@[stacks 0BYX "restriction of scalars as a tensor product, on differential graded modules"]
def tensorRegularRightNatIso (ψ : C.Hom B) :
    tensorCompFunctor (regularRight ψ) ≅ restrictScalarsFunctor ψ :=
  NatIso.ofComponents (fun M ↦ tensorRegularRightIso ψ M) (by
    intro M N f
    refine tensorObj_hom_ext (regularRight ψ) M _ _ fun x y ↦ ?_
    have key : ∀ z : B.A, (tensorRegularRightIso ψ N).hom.toFun
        (((tensorCompFunctor (regularRight ψ)).map f).toFun
          (((tensorDGFunctor (regularRight ψ)).pure M).toLinearMap x z)) =
        ((restrictScalarsFunctor ψ).map f).toFun
          ((tensorRegularRightIso ψ M).hom.toFun
            (((tensorDGFunctor (regularRight ψ)).pure M).toLinearMap x z)) := fun z ↦ by
      rw [tensorCompFunctor_map_pure, tensorRegularRightIso_hom_pure,
        tensorRegularRightIso_hom_pure]
      exact (f.map_smul x z).symm
    exact key y)

/-- The tensor product with the `(B, C)`-bimodule `B` preserves quasi-isomorphisms. -/
theorem tensorPreservesQuasiIso_regularRight (ψ : C.Hom B) :
    TensorPreservesQuasiIso (regularRight ψ) := by
  intro M M' f hf
  set e := Functor.isoWhiskerRight (tensorRegularRightNatIso ψ) (forgetToCochainComplex C)
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e.app M) (e.app M') (e.hom.naturality f).symm)).mpr hf

/-- Tensoring with the regular bimodule, read on the homotopy categories, is restriction of
scalars: both are quotient lifts, so the identification on differential graded modules descends.
-/
def tensorHomotopyRegularRightIso (ψ : C.Hom B) :
    tensorHomotopyFunctor (regularRight ψ) ≅ restrictScalarsHomotopyFunctor ψ :=
  CategoryTheory.Quotient.natIsoLift _
    ((tensorCompFunctorQuotientIso (regularRight ψ)).symm ≪≫
      Functor.isoWhiskerRight (tensorRegularRightNatIso ψ) (toHomotopyCategory C) ≪≫
      (restrictScalarsHomotopyFunctorIso ψ).symm)

/-- On derived categories, restriction of scalars along `ψ : C → B` is the derived tensor product
with the `(B, C)`-bimodule `B`. -/
@[stacks 0BYX "restriction of scalars as a tensor product, on derived categories"]
def derivedTensorRegularRightIso (ψ : C.Hom B) :
    derivedTensorFunctor (regularRight ψ) ≅ derivedRestriction ψ :=
  Localization.liftNatIso (quasiIsomorphisms B).Q (quasiIsomorphisms B)
    ((quasiIsomorphisms B).Q ⋙ derivedTensorFunctor (regularRight ψ))
    ((quasiIsomorphisms B).Q ⋙ derivedRestriction ψ)
    (derivedTensorFunctor (regularRight ψ)) (derivedRestriction ψ)
    (derivedTensorIsoOfPreservesQuasiIso (regularRight ψ)
        (tensorPreservesQuasiIso_regularRight ψ) ≪≫
      Functor.isoWhiskerRight (tensorHomotopyRegularRightIso ψ) (quasiIsomorphisms C).Q ≪≫
      (derivedRestrictionFactorization ψ).symm)

end DifferentialGraded.Bimodule

end
