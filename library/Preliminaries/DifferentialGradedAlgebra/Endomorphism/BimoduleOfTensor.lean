/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Endomorphism/BimoduleOfTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimoduleDefs
public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimoduleTensorInclusion
public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.LeftModule

/-!
# Modules over the graded tensor product as bimodules

Let `C = Aᵒᵖ` be the graded opposite of `A`. A right differential graded module `N` over the graded
tensor product `C ⊗ B` is a right `B`-module and a right `C`-module, that is, a left `A`-module. The
two actions make it a differential graded `(A, B)`-bimodule.

## Main definitions

* `DifferentialGraded.Bimodule.tensorAlgebra`: the graded tensor product `C ⊗ B`
* `DifferentialGraded.Bimodule.ofTensorRightModule`: the right `B`-module of `N`
* `DifferentialGraded.Bimodule.ofTensorLeftModule`: the left `A`-module of `N`
* `DifferentialGraded.Bimodule.ofTensorModule`: the bimodule

## Main results

* `DifferentialGraded.Bimodule.ofTensorModule_leftAction_apply`: `a ∈ A` acts as `a ⊗ 1` up to the
  sign

## References

* [Stacks Project, Tag 0FQJ](https://stacks.math.columbia.edu/tag/0FQJ)
-/

@[expose] public section

open CategoryTheory CochainComplex.HomComplex
open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R]

namespace DifferentialGradedModule

/-- An isomorphism of differential graded modules induces an isomorphism of the underlying
complexes. -/
noncomputable def isoToCochainComplexIso {C : DifferentialGradedAlgebra R}
    {M N : DifferentialGradedModule C} (e : M ≅ N) : M.toCochainComplex ≅ N.toCochainComplex := by
  let f (n : ℤ) : M.grading n ≃ₗ[R] N.grading n := {
    toFun := e.hom.gradedMap n
    invFun := e.inv.gradedMap n
    left_inv := fun x ↦ Subtype.ext <|
      congrArg (fun g : DifferentialGradedModule.Hom M M ↦ g.toFun x) e.hom_inv_id
    right_inv := fun x ↦ Subtype.ext <|
      congrArg (fun g : DifferentialGradedModule.Hom N N ↦ g.toFun x) e.inv_hom_id
    map_add' := fun x y ↦ Subtype.ext <| e.hom.toFun.map_add (x : M.M) (y : M.M)
    map_smul' := fun r x ↦ Subtype.ext <| e.hom.toFun.map_smul r (x : M.M) }
  refine HomologicalComplex.Hom.isoOfComponents (fun n ↦ (f n).toModuleIso) ?_
  rintro n _ rfl
  simp only [DifferentialGradedModule.toCochainComplex_X,
    DifferentialGradedModule.toCochainComplex_d]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
  ext x
  simp only [LinearMap.comp_apply, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom]
  change N.d (e.hom.toFun (x : M.M)) = e.hom.toFun (M.d (x : M.M))
  simpa only [LinearMap.comp_apply] using
    (congrArg (fun g : M.M →ₗ[R] N.M ↦ g (x : M.M)) e.hom.map_d).symm

/-- An isomorphism of differential graded modules induces a linear equivalence of the underlying
modules. -/
noncomputable def isoToLinearEquiv {C : DifferentialGradedAlgebra R}
    {M N : DifferentialGradedModule C} (e : M ≅ N) : M.M ≃ₗ[R] N.M where
  toFun := e.hom.toFun
  invFun := e.inv.toFun
  left_inv x := congrArg (fun f : DifferentialGradedModule.Hom M M ↦ f.toFun x) e.hom_inv_id
  right_inv x := congrArg (fun f : DifferentialGradedModule.Hom N N ↦ f.toFun x) e.inv_hom_id
  map_add' := e.hom.toFun.map_add
  map_smul' := e.hom.toFun.map_smul

end DifferentialGradedModule

namespace DifferentialGraded.Bimodule

variable (A : DifferentialGradedAlgebra R) (B : DifferentialGradedAlgebra R)

/-- The graded opposite of `A`, as a differential graded algebra. -/
noncomputable abbrev oppAlgebra : DifferentialGradedAlgebra R :=
  (DifferentialGradedAlgebra.opposite R A).toDifferentialGradedAlgebra

/-- The graded tensor product of the graded opposite of `A` with `B`. -/
noncomputable abbrev tensorAlgebra : DifferentialGradedAlgebra R :=
  DifferentialGradedAlgebra.tensorProduct (oppAlgebra A) B

/-- The right differential graded `B`-module underlying a right module over
`tensorAlgebra A B`. -/
noncomputable abbrev ofTensorRightModule (N : DifferentialGradedModule (tensorAlgebra A B)) :
    DifferentialGradedModule B :=
  DifferentialGradedModule.tensorRestrictRight (oppAlgebra A) B N

/-- The right differential graded module over the graded opposite of `A` underlying a right module
over `tensorAlgebra A B`. -/
noncomputable abbrev ofTensorOppModule (N : DifferentialGradedModule (tensorAlgebra A B)) :
    DifferentialGradedModule (oppAlgebra A) :=
  DifferentialGradedModule.tensorRestrictLeft (oppAlgebra A) B N

/-- The left differential graded `A`-module underlying a right module over
`tensorAlgebra A B`. -/
noncomputable abbrev ofTensorLeftModule (N : DifferentialGradedModule (tensorAlgebra A B)) :
    LeftModule A :=
  (leftRightEquivalence R A).equivalence.inverse.obj (ofTensorOppModule A B N)

/-- The counit isomorphism identifying the right module over the graded opposite attached to
`ofTensorLeftModule` with `ofTensorOppModule`. -/
noncomputable abbrev ofTensorCounitIso (N : DifferentialGradedModule (tensorAlgebra A B)) :
    (leftRightEquivalence R A).equivalence.functor.obj (ofTensorLeftModule A B N) ≅
      ofTensorOppModule A B N :=
  (leftRightEquivalence R A).equivalence.counitIso.app (ofTensorOppModule A B N)

/-- The identification of the complex underlying `ofTensorLeftModule` with the complex underlying
`ofTensorRightModule`. -/
noncomputable abbrev ofTensorCochainIso (N : DifferentialGradedModule (tensorAlgebra A B)) :
    LeftModule.toCochainComplex A (ofTensorLeftModule A B N) ≅
      (ofTensorRightModule A B N).toCochainComplex :=
  (LeftModule.oppositeCochainIso A (ofTensorLeftModule A B N) ≪≫
    DifferentialGradedModule.isoToCochainComplexIso (ofTensorCounitIso A B N)) ≪≫
      eqToIso (by rfl)

/-- The left differential graded `A`-action on the complex underlying a right module over the
graded tensor product. -/
noncomputable abbrev ofTensorAction (N : DifferentialGradedModule (tensorAlgebra A B)) :
    A.LeftAction (ofTensorRightModule A B N).toCochainComplex :=
  LeftModule.leftAction A (ofTensorLeftModule A B N) _ (ofTensorCochainIso A B N)

/-- On a homogeneous element, the left `A`-action attached to a right module over the graded tensor
product is the action of `a ⊗ 1`, up to the Koszul sign. -/
theorem ofTensorModule_leftAction_apply (N : DifferentialGradedModule (tensorAlgebra A B))
    {m p : ℤ} (a : A.grading m) (x : (ofTensorRightModule A B N).grading p) :
    letI : Module (MulOpposite (tensorAlgebra A B).A) (ofTensorRightModule A B N).M := N.rmodule
    leftActionTotal A B (ofTensorRightModule A B N) (ofTensorAction A B N) (a : A.A) x.val =
      (m * p).negOnePow •
        ((MulOpposite.op (GradedTensorProduct.includeLeft (oppAlgebra A).grading B.grading
            ((DifferentialGradedAlgebra.opposite R A).equiv.symm (a : A.A))) :
              MulOpposite (tensorAlgebra A B).A) • x.val) := by
  let L := ofTensorLeftModule A B N
  let E := leftRightEquivalence R A
  let i := ofTensorCochainIso A B N
  let h := ofTensorCounitIso A B N
  let c := (DifferentialGradedAlgebra.opposite R A).equiv.symm a.1
  have hc : c ∈ (oppAlgebra A).grading m := by
    rw [DifferentialGradedAlgebra.Opposite.mem_grading_iff]
    simp [c]
  let y : (E.equivalence.functor.obj L).grading p := h.inv.gradedMap p x
  let z : L.grading p := ⟨E.underlying L y.1, (E.grading L p y.1).mp y.2⟩
  have hy : h.hom.toFun y.1 = x.1 :=
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun h.inv_hom_id) x.1
  have hz : i.hom.f p z = x :=
    Subtype.ext <| (congrArg h.hom.toFun ((E.underlying L).symm_apply_apply _)).trans hy
  have hinv : (E.underlying L).symm (a.1 • z.1) =
      (m * p).negOnePow • (MulOpposite.op c • y.1) := by
    rw [LinearEquiv.symm_apply_eq, map_zsmul_unit, E.action L m p c y.1 hc y.2, smul_smul,
      Int.units_mul_self, one_smul, LinearEquiv.apply_symm_apply]
  have hv := LeftModule.leftAction_apply A L _ i m p a z
  rw [hz] at hv
  refine (leftActionTotal_apply_coe A B
    (ofTensorRightModule A B N) (ofTensorAction A B N) a x).trans
    ((congrArg Subtype.val hv).trans ((congrArg h.hom.toFun hinv).trans ?_))
  rw [map_zsmul_unit, h.hom.map_smul]
  exact congrArg (fun z ↦ (m * p).negOnePow • (MulOpposite.op c • z)) hy

/-- The left action of `A` attached to a right module over the graded tensor product commutes with
the right action of `B`. -/
private theorem ofTensorAction_op_smul (N : DifferentialGradedModule (tensorAlgebra A B)) {n : ℤ}
    (a : A.grading n) (b : B.A) (x : (ofTensorRightModule A B N).M) :
    leftActionTotal A B (ofTensorRightModule A B N) (ofTensorAction A B N) a
        (MulOpposite.op b • x) =
      MulOpposite.op b • leftActionTotal A B (ofTensorRightModule A B N) (ofTensorAction A B N)
        a x := by
  let _ : Module (MulOpposite ((oppAlgebra A).grading ᵍ⊗[R] B.grading))
      (ofTensorRightModule A B N).M := N.rmodule
  let _ : IsScalarTower R (MulOpposite ((oppAlgebra A).grading ᵍ⊗[R] B.grading))
      (ofTensorRightModule A B N).M := N.isScalarTower
  let M := ofTensorRightModule A B N
  induction b using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp
  | add b c hb hc => simp [add_smul, hb, hc]
  | @homogeneous q b =>
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp
    | add x y hx hy => simp [smul_add, hx, hy]
    | @homogeneous p x =>
      let c : (oppAlgebra A).grading n :=
        ⟨(DifferentialGradedAlgebra.opposite R A).equiv.symm a, by
          rw [DifferentialGradedAlgebra.Opposite.mem_grading_iff]
          simp⟩
      let u := MulOpposite.op
        (GradedTensorProduct.includeLeft (oppAlgebra A).grading B.grading c.1)
      let v := MulOpposite.op
        (GradedTensorProduct.includeRight (oppAlgebra A).grading B.grading b.1)
      have hs : (n * (p + q)).negOnePow * (n * q).negOnePow = (n * p).negOnePow := by
        rw [← Int.negOnePow_add, show n * (p + q) + n * q = n * p + 2 * (n * q) by ring,
          Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
      refine (ofTensorModule_leftAction_apply A B N a ⟨_, M.smul_mem p q x b x.2 b.2⟩).trans
        (.trans ?_ (congrArg (v • ·) (ofTensorModule_leftAction_apply A B N a x)).symm)
      change (n * (p + q)).negOnePow • (u • (v • x.1)) = v • ((n * p).negOnePow • (u • x.1))
      rw [DifferentialGradedAlgebra.op_includeLeft_smul_op_includeRight_smul (oppAlgebra A) B c b,
        smul_smul, hs]
      exact smul_comm (n * p).negOnePow v (u • x.1)

/-- A right differential graded module over the graded tensor product of the graded opposite of `A`
with `B` is a differential graded `(A, B)`-bimodule. -/
noncomputable abbrev ofTensorModule (N : DifferentialGradedModule (tensorAlgebra A B)) :
    Bimodule A B :=
  ⟨ofTensorRightModule A B N, ofTensorAction A B N, fun n a ↦
    ⟨⟨leftActionTotal A B (ofTensorRightModule A B N) (ofTensorAction A B N) a,
      fun _ x hx ↦ leftActionTotal_apply_mem A B _ (ofTensorAction A B N) a ⟨x, hx⟩,
      by exact ofTensorAction_op_smul A B N a⟩,
    fun _ x ↦ (leftActionTotal_apply_coe A B _ (ofTensorAction A B N) a x).symm⟩⟩

end DifferentialGraded.Bimodule
