/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/ExtLinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive
public import Mathlib.CategoryTheory.Localization.Linear
public import Mathlib.CategoryTheory.Quotient.Linear
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategory
public import Preliminaries.DifferentialGradedAlgebra.Module.Triangulated
public import Preliminaries.Tags.StacksAttribute

/-!
# The linear structure on differential graded modules

For a differential graded algebra `(A, d)` over a commutative ring `R` the category of right
differential graded `A`-modules, its homotopy category `K(A, d)` and its derived category `D(A, d)`
are `R`-linear, and so are the functors between them.

## Main definitions

* `DifferentialGradedModule.instLinear`: the category of differential graded modules is `R`-linear
* `DifferentialGradedModule.instLinearHomotopyCategory`: `K(A, d)` is `R`-linear
* `DifferentialGradedModule.instLinearDerivedCategory`: `D(A, d)` is `R`-linear

## References

* [Stacks Project, Tag 0CS5](https://stacks.math.columbia.edu/tag/0CS5)
* [Stacks Project, Tag 09KW](https://stacks.math.columbia.edu/tag/09KW)
-/

@[expose] public section

open CategoryTheory

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra R}

/-- The scalar multiple of a homomorphism of differential graded modules by an element of the
base ring: its underlying map is the scalar multiple of the underlying map. -/
def Hom.smul (r : R) {M N : DifferentialGradedModule A} (f : Hom M N) : Hom M N where
  toFun := r • f.toFun
  map_smul x a := by
    simp only [LinearMap.smul_apply, f.map_smul]
    exact smul_comm r (MulOpposite.op a) (f.toFun x)
  map_grading n x hx := (N.grading n).smul_mem r (f.map_grading n x hx)
  map_d := by
    ext x
    have hf := LinearMap.congr_fun f.map_d x
    simp only [LinearMap.comp_apply] at hf ⊢
    simp only [LinearMap.smul_apply, hf]
    exact (N.d.map_smul r (f.toFun x)).symm

/-- The base ring acts on the homomorphisms between two differential graded `A`-modules. -/
instance instSMulHom (M N : DifferentialGradedModule A) : SMul R (Hom M N) :=
  ⟨fun r f ↦ Hom.smul r f⟩

/-- The underlying map of a scalar multiple of a homomorphism of differential graded modules is
the scalar multiple of its underlying map. -/
@[simp]
theorem Hom.smul_toFun (r : R) {M N : DifferentialGradedModule A} (f : Hom M N) :
    (r • f).toFun = r • f.toFun :=
  rfl

/-- The homomorphisms between two differential graded `A`-modules form an `R`-module. -/
instance instModuleHom (M N : DifferentialGradedModule A) : Module R (Hom M N) where
  one_smul f := by ext x; simp
  mul_smul a b f := by ext x; simp [mul_smul]
  smul_zero a := by ext x; simp
  smul_add a f g := by ext x; simp
  add_smul a b f := by ext x; simp [add_smul]
  zero_smul f := by ext x; simp

/-- The category of right differential graded `A`-modules is `R`-linear. -/
instance instLinear : Linear R (DifferentialGradedModule A) where
  homModule := instModuleHom
  smul_comp M N P r f g := by
    refine Hom.ext (LinearMap.ext fun x ↦ ?_)
    exact g.toFun.map_smul r (f.toFun x)
  comp_smul M N P f r g := by
    refine Hom.ext (LinearMap.ext fun x ↦ ?_)
    rfl

/-- The scalar multiple of a homotopy, a homotopy between the scalar multiples of the
homomorphisms it connects. -/
def Homotopy.smul (r : R) {M N : DifferentialGradedModule A} {f g : Hom M N}
    (h : Homotopy f g) : Homotopy (r • f) (r • g) where
  toLinearMap := r • h.toLinearMap
  map_grading n x hx := (N.grading (n - 1)).smul_mem r (h.map_grading n x hx)
  homotopy_eq x := by
    have := h.homotopy_eq x
    simp only [Hom.smul_toFun, LinearMap.smul_apply, ← smul_sub, this, smul_add, map_smul]

/-- Homotopy of homomorphisms of differential graded modules is compatible with the action of
the base ring. -/
theorem homotopyRel_smul (r : R) ⦃M N : DifferentialGradedModule A⦄ (f g : M ⟶ N)
    (h : homotopyRel A f g) : homotopyRel A (r • f) (r • g) :=
  ⟨h.some.smul r⟩

/-- The homotopy category of right differential graded `A`-modules is `R`-linear. -/
noncomputable instance instLinearHomotopyCategory : Linear R (HomotopyCategory A) :=
  Quotient.linear R (homotopyRel A) homotopyRel_smul

/-- The quotient functor to the homotopy category is `R`-linear. -/
instance instLinearToHomotopyCategory : (toHomotopyCategory A).Linear R :=
  Quotient.linear_functor R (homotopyRel A) homotopyRel_smul

/-- The derived category of right differential graded `A`-modules is `R`-linear. -/
noncomputable instance instLinearDerivedCategory :
    Linear R ((quasiIsomorphisms A).Localization) :=
  Localization.linear R (quasiIsomorphisms A).Q (quasiIsomorphisms A)

/-- The localization functor to the derived category is `R`-linear. -/
instance instLinearDerivedCategoryQ :
    ((quasiIsomorphisms A).Q (C := HomotopyCategory A)).Linear R :=
  Localization.functor_linear R (quasiIsomorphisms A).Q (quasiIsomorphisms A)

end DifferentialGradedModule

end
