/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/GradedSubmodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.DirectSum.GradedSubmodule
public import Preliminaries.DifferentialGradedAlgebra.Module.Admissible

/-!
# Differential graded submodules

A right `A`-submodule of a differential graded module `M` that contains the homogeneous components
of its elements and is stable under the differential is a differential graded module, and its
inclusion into `M` is a homomorphism.

## Main definitions

* `DifferentialGradedModule.GradedSub`: differential graded submodules
* `DifferentialGradedModule.GradedSub.obj`: the differential graded module
* `DifferentialGradedModule.GradedSub.ι`: the inclusion into `M`
* `DifferentialGradedModule.GradedSub.incl`: the inclusion into a larger submodule

## Main results

* `DifferentialGradedModule.GradedSub.isAdmissibleMono_incl`: an inclusion with a graded retraction
  is an admissible monomorphism

## References

* [Stacks Project, Tag 09JI](https://stacks.math.columbia.edu/tag/09JI)
* [Stacks Project, Tag 09JT](https://stacks.math.columbia.edu/tag/09JT)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra R}
  {M : DifferentialGradedModule A}

/-- A differential graded submodule of `M`: a right `A`-submodule that contains the homogeneous
components of its elements and is stable under the differential. -/
structure GradedSub (M : DifferentialGradedModule A) where
  /-- The underlying right `A`-submodule. -/
  carrier : Submodule (MulOpposite A.A) M.M
  /-- Homogeneity: every graded component of an element of the submodule is in the submodule. -/
  decompose_mem : ∀ (n : ℤ) (x : M.M), x ∈ carrier →
    (DirectSum.decompose M.grading x n : M.M) ∈ carrier
  /-- Stability under the differential. -/
  d_mem : ∀ x : M.M, x ∈ carrier → M.d x ∈ carrier

namespace GradedSub

variable (S : GradedSub M)

/-- The grading of a differential graded submodule: the one induced by the grading of the
ambient module. -/
def grading (n : ℤ) : Submodule R ↥S.carrier :=
  Submodule.inducedGrading M.grading ((S.carrier).restrictScalars R) n

/-- A differential graded submodule is a graded submodule, so it inherits the direct-sum
decomposition. -/
@[instance_reducible]
def decomposition : DirectSum.Decomposition S.grading :=
  Submodule.inducedGrading.decomposition M.grading ((S.carrier).restrictScalars R)
    (fun n x hx ↦ S.decompose_mem n x hx)

/-- The differential of a differential graded submodule: the restriction of that of the ambient
module. -/
def d : ↥S.carrier →ₗ[R] ↥S.carrier :=
  LinearMap.restrict M.d (p := (S.carrier).restrictScalars R)
    (q := (S.carrier).restrictScalars R) (fun x hx ↦ S.d_mem x hx)

/-- The differential of a differential graded submodule, read in the ambient module, is the
differential of the ambient module. -/
@[simp] theorem d_coe_apply (x : ↥S.carrier) : ((S.d x : ↥S.carrier) : M.M) = M.d (x : M.M) :=
  rfl

/-- A differential graded submodule as a differential graded module. -/
@[implicit_reducible]
def obj : DifferentialGradedModule A where
  M := ↥S.carrier
  grading := S.grading
  decomposition := S.decomposition
  smul_mem := by
    intro n m x a hx ha
    change (x : M.M) ∈ M.grading n at hx
    change (MulOpposite.op a • x : M.M) ∈ M.grading (n + m)
    exact M.smul_mem n m x.val a hx ha
  d := S.d
  d_comp_d := by
    ext x
    have hdd := LinearMap.congr_fun M.d_comp_d (x : M.M)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero,
      d_coe_apply] using hdd
  d_mem := by
    intro n x hx
    change (x : M.M) ∈ M.grading n at hx
    change (M.d (x : M.M)) ∈ M.grading (n + 1)
    exact M.d_mem n x.val hx
  leibniz := by
    intro n m x a hx ha
    change (x : M.M) ∈ M.grading n at hx
    exact Subtype.ext (M.leibniz n m x.val a hx ha)

/-- The grading of `S.obj` is `S.grading`. -/
@[simp] theorem obj_grading : S.obj.grading = S.grading := rfl

/-- The inclusion of a differential graded submodule into `M`. -/
def ι : S.obj ⟶ M where
  toFun := ((S.carrier).restrictScalars R).subtype
  map_smul _ _ := rfl
  map_grading _ _ hx := hx
  map_d := by ext x; rfl

/-- The inclusion of a differential graded submodule sends an element to itself, read in the
ambient module. -/
@[simp] theorem ι_toFun_apply (x : ↥S.carrier) : (S.ι).toFun x = (x : M.M) := rfl

/-- The inclusion of a differential graded submodule is injective. -/
theorem ι_injective : Function.Injective (S.ι).toFun := fun _ _ h ↦ Subtype.ext h

/-- An element of a differential graded submodule lies in it, read in the ambient module. -/
theorem ι_mem (x : ↥S.carrier) : (S.ι).toFun x ∈ S.carrier := x.2

/-- An element of a differential graded submodule has degree `n` if and only if it has degree `n` in
`M`. -/
theorem mem_obj_grading {n : ℤ} {x : S.obj.M} :
    x ∈ S.obj.grading n ↔ (S.ι).toFun x ∈ M.grading n := Submodule.mem_inducedGrading

/-- The inclusion of a differential graded submodule into a larger one. -/
def incl {S T : GradedSub M} (h : S.carrier ≤ T.carrier) : S.obj ⟶ T.obj where
  toFun := LinearMap.restrict LinearMap.id (p := (S.carrier).restrictScalars R)
    (q := (T.carrier).restrictScalars R) (fun _ hx ↦ h hx)
  map_smul _ _ := rfl
  map_grading _ _ hx := hx
  map_d := by ext x; rfl

/-- The inclusion into a larger differential graded submodule, followed by the inclusion of that
one into the ambient module, is the inclusion of the smaller one. -/
@[simp] theorem incl_ι {S T : GradedSub M} (h : S.carrier ≤ T.carrier) (x : S.obj.M) :
    (T.ι).toFun ((incl h).toFun x) = (S.ι).toFun x := rfl

/-- A map of graded right `A`-modules `S → T` given by an `R`-linear endomorphism of `M` that
commutes with the action of `A`, preserves degrees and sends `S` into `T`. -/
def gradedHomOfRestrict {S T : GradedSub M} (f : M.M →ₗ[R] M.M)
    (hsmul : ∀ (x : M.M) (a : A.A), f (MulOpposite.op a • x) = MulOpposite.op a • f x)
    (hgrading : ∀ (n : ℤ) (x : M.M), x ∈ M.grading n → f x ∈ M.grading n)
    (hmem : ∀ x : M.M, x ∈ S.carrier → f x ∈ T.carrier) : GradedHom S.obj T.obj where
  toFun := LinearMap.restrict f (p := (S.carrier).restrictScalars R)
    (q := (T.carrier).restrictScalars R) (fun x hx ↦ hmem x hx)
  map_smul _ a := Subtype.ext (hsmul _ a)
  map_grading n _ hx := hgrading n _ hx

/-- On elements, `gradedHomOfRestrict f` is `f`. -/
@[simp] theorem gradedHomOfRestrict_ι {S T : GradedSub M} (f : M.M →ₗ[R] M.M)
    (hsmul hgrading hmem) (x : S.obj.M) :
    (T.ι).toFun ((gradedHomOfRestrict (S := S) (T := T) f hsmul hgrading hmem).toFun x)
      = f ((S.ι).toFun x) := rfl

/-- The inclusion `S → T` is an admissible monomorphism if an endomorphism `f` of the graded right
`A`-module `M` sends `T` into `S` and is the identity on `S`. -/
theorem isAdmissibleMono_incl {S T : GradedSub M} (h : S.carrier ≤ T.carrier)
    (f : M.M →ₗ[R] M.M)
    (hsmul : ∀ (x : M.M) (a : A.A), f (MulOpposite.op a • x) = MulOpposite.op a • f x)
    (hgrading : ∀ (n : ℤ) (x : M.M), x ∈ M.grading n → f x ∈ M.grading n)
    (hmem : ∀ x : M.M, x ∈ T.carrier → f x ∈ S.carrier)
    (hfix : ∀ x : M.M, x ∈ S.carrier → f x = x) :
    IsAdmissibleMono (incl h) :=
  ⟨gradedHomOfRestrict (S := T) (T := S) f hsmul hgrading hmem,
    fun x ↦ S.ι_injective (by
      rw [gradedHomOfRestrict_ι, incl_ι]
      exact hfix _ (S.ι_mem x))⟩

end GradedSub

end DifferentialGradedModule

end
