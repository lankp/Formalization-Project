/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/Subquotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.DirectSum.GradedSubmodule
public import Preliminaries.DifferentialGradedAlgebra.Abelian.Basic

/-!
# Cokernels of homomorphisms of differential graded modules

Let `f : M ⟶ N` be a homomorphism of right differential graded modules. Its image is a homogeneous
submodule that is stable under the differential, so that the quotient of `N` by the image is a
differential graded module.

## Main definitions

* `DifferentialGradedModule.Hom.range`: the image of `f`
* `DifferentialGradedModule.Hom.cokernelObj`: the quotient of `N` by the image
* `DifferentialGradedModule.Hom.cokernelπ`: the projection to the quotient
* `DifferentialGradedModule.Hom.cokernelDesc`: the homomorphism out of the quotient given by a
  homomorphism `g` with `f ≫ g = 0`

## References

* [Stacks Project, Tag 09JJ](https://stacks.math.columbia.edu/tag/09JJ)
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}
  {M N : DifferentialGradedModule.{u, v, w} A}

/-- The image of a homomorphism of differential graded modules, as a right `A`-submodule of the
target. -/
def Hom.range (f : Hom M N) : Submodule (MulOpposite A.A) N.M where
  carrier := {y | ∃ x, f.toFun x = y}
  add_mem' := by rintro a b ⟨x, rfl⟩ ⟨z, rfl⟩; exact ⟨x + z, by simp⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c y ⟨x, rfl⟩
    exact ⟨(MulOpposite.op c.unop) • x, by rw [f.map_smul]; rfl⟩

/-- An element lies in the image of `f` exactly when it is a value of `f`. -/
theorem Hom.mem_range (f : Hom M N) (y : N.M) : y ∈ f.range ↔ ∃ x, f.toFun x = y := Iff.rfl

/-- The image of `f`, with scalars restricted to `R`, is the range of the underlying linear
map. -/
theorem Hom.range_restrictScalars (f : Hom M N) :
    (f.range).restrictScalars R = LinearMap.range f.toFun := by
  ext y
  rw [Submodule.restrictScalars_mem, Hom.mem_range, LinearMap.mem_range]

/-- A homomorphism commutes with taking graded components. -/
private theorem Hom.map_decompose (f : Hom M N) (x : M.M) (n : ℤ) :
    f.toFun (DirectSum.decompose M.grading x n : M.M) =
      (DirectSum.decompose N.grading (f.toFun x) n : N.M) :=
  (DirectSum.coe_decompose_apply_map M.grading N.grading f.toFun
    (fun i y hy ↦ f.map_grading i y hy) x n).symm

/-- The image is homogeneous: every graded component of an element of the image is again in the
image. -/
theorem Hom.decompose_mem_range (f : Hom M N) (n : ℤ) (y : N.M)
    (hy : y ∈ (f.range).restrictScalars R) :
    (DirectSum.decompose N.grading y n : N.M) ∈ (f.range).restrictScalars R := by
  rw [Hom.range_restrictScalars, LinearMap.mem_range] at hy ⊢
  obtain ⟨x, rfl⟩ := hy
  exact ⟨_, f.map_decompose x n⟩

/-- The differential maps the image into itself. -/
theorem Hom.d_mem_range (f : Hom M N) (y : N.M) (hy : y ∈ (f.range).restrictScalars R) :
    N.d y ∈ (f.range).restrictScalars R := by
  rw [Hom.range_restrictScalars, LinearMap.mem_range] at hy ⊢
  obtain ⟨x, rfl⟩ := hy
  exact ⟨M.d x, f.toFun_d_apply x⟩

/-- The grading of the cokernel of `f`: the grading induced on the quotient by that of the
target. -/
noncomputable def Hom.cokernelGrading (f : Hom M N) (n : ℤ) :
    Submodule R (N.M ⧸ (f.range).restrictScalars R) :=
  Submodule.quotientGrading N.grading ((f.range).restrictScalars R) n

/-- The quotient of the target by the image of `f` is graded. -/
@[instance_reducible]
noncomputable def Hom.cokernelDecomposition (f : Hom M N) :
    DirectSum.Decomposition f.cokernelGrading :=
  Submodule.quotientGrading.decomposition N.grading ((f.range).restrictScalars R)
    (fun n y hy ↦ f.decompose_mem_range n y hy)

/-- The differential induced on the quotient of the target by the image of `f`. -/
def Hom.cokernelD (f : Hom M N) : (N.M ⧸ f.range) →ₗ[R] (N.M ⧸ f.range) :=
  Submodule.mapQ ((f.range).restrictScalars R) ((f.range).restrictScalars R) N.d
    (fun y hy ↦ f.d_mem_range y hy)

/-- The differential of the cokernel of `f` sends the class of `y` to the class of `N.d y`. -/
@[simp] theorem Hom.cokernelD_mk (f : Hom M N) (y : N.M) :
    f.cokernelD (Submodule.Quotient.mk (p := f.range) y) =
      Submodule.Quotient.mk (p := f.range) (N.d y) := rfl

/-- The quotient of the target of `f` by its image, as a differential graded module. -/
@[implicit_reducible]
noncomputable def Hom.cokernelObj (f : Hom M N) : DifferentialGradedModule.{u, v, w} A where
  M := N.M ⧸ f.range
  isScalarTower := ⟨fun r a y ↦ Submodule.Quotient.induction_on _ y fun y ↦
    congrArg (Submodule.Quotient.mk (p := f.range)) (smul_assoc r a y)⟩
  grading := f.cokernelGrading
  decomposition := f.cokernelDecomposition
  smul_mem := by
    rintro n m _ a ⟨y, hyN, rfl⟩ ha
    exact ⟨(MulOpposite.op a) • y, N.smul_mem n m y a hyN ha, rfl⟩
  d := f.cokernelD
  d_comp_d := LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun y ↦
    congrArg (Submodule.Quotient.mk (p := f.range)) (LinearMap.congr_fun N.d_comp_d y)
  d_mem := by
    rintro n _ ⟨y, hyN, rfl⟩
    exact ⟨N.d y, N.d_mem n y hyN, rfl⟩
  leibniz := by
    rintro n m _ a ⟨y, hyN, rfl⟩ ha
    change f.cokernelD ((MulOpposite.op a) • (Submodule.Quotient.mk (p := f.range) y)) =
      (MulOpposite.op a) • f.cokernelD (Submodule.Quotient.mk (p := f.range) y) +
        (n.negOnePow : ℤ) • ((MulOpposite.op (A.d a)) • Submodule.Quotient.mk (p := f.range) y)
    rw [← Submodule.Quotient.mk_smul, Hom.cokernelD_mk, Hom.cokernelD_mk,
      ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, N.leibniz n m y a hyN ha]

/-- The underlying module of `f.cokernelObj` is the quotient of the target by the image of
`f`. -/
@[simp] theorem Hom.cokernelObj_M (f : Hom M N) : (f.cokernelObj).M = (N.M ⧸ f.range) := rfl

/-- The projection of the target of `f` onto the quotient by its image. -/
def Hom.cokernelπ (f : Hom M N) : N ⟶ f.cokernelObj where
  toFun := ((f.range).restrictScalars R).mkQ
  map_smul := by
    intro x a
    change Submodule.Quotient.mk (p := f.range) ((MulOpposite.op a) • x) =
      (MulOpposite.op a) • Submodule.Quotient.mk (p := f.range) x
    rw [Submodule.Quotient.mk_smul]
  map_grading _ x hx := ⟨x, hx, rfl⟩
  map_d := LinearMap.ext fun _ ↦ rfl

/-- The cokernel projection sends an element of the target to its class. -/
@[simp] theorem Hom.cokernelπ_toFun_apply (f : Hom M N) (y : N.M) :
    (f.cokernelπ).toFun y = Submodule.Quotient.mk (p := f.range) y := rfl

/-- The homomorphism from the cokernel of `f` given by a homomorphism `g` with `f ≫ g = 0`. -/
def Hom.cokernelDesc {T : DifferentialGradedModule.{u, v, w} A} (f : M ⟶ N) (g : N ⟶ T)
    (h : f ≫ g = 0) :
    f.cokernelObj ⟶ T where
  toFun := ((f.range).restrictScalars R).liftQ g.toFun <| by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.congr_fun (congrArg Hom.toFun h) x
  map_smul := by
    rintro ⟨x⟩ a
    exact g.map_smul x a
  map_grading := by
    rintro n _ ⟨x, hx, rfl⟩
    exact g.map_grading n x hx
  map_d := by
    refine LinearMap.ext ?_
    rintro ⟨x⟩
    exact LinearMap.congr_fun g.map_d x

/-- The composite of the projection to the cokernel and `cokernelDesc f g`. -/
@[reassoc (attr := simp)] theorem Hom.cokernelπ_comp_cokernelDesc
    {T : DifferentialGradedModule.{u, v, w} A} (f : M ⟶ N)
    (g : N ⟶ T) (h : f ≫ g = 0) : f.cokernelπ ≫ f.cokernelDesc g h = g := rfl

end DifferentialGradedModule
