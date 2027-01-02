/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DGA/Abelian/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Preliminaries.CommutativeAlgebra.DirectSum.GradedSubmodule
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Differential graded algebras and modules

A differential graded algebra `(A, d)` over a commutative ring `R` is a `ℤ`-graded `R`-algebra
`A = ⊕_n A^n` with an `R`-linear differential `d` of degree `+1` such that `d ∘ d = 0` and
`d (a b) = d(a) b + (-1)^n a d(b)` for `a ∈ A^n`. A right differential graded module over `(A, d)`
is a graded right `A`-module `M = ⊕_n M^n` with an `R`-linear differential of degree `+1` such that
`d ∘ d = 0` and `d (m a) = d(m) a + (-1)^n m d(a)` for `m ∈ M^n`. With the `A`-linear maps
compatible with the gradings and the differentials they form a preadditive category.

A right `A`-module is a module over `Aᵐᵒᵖ`: the right action of `a` is `MulOpposite.op a •`.
-/

@[expose] public section


open CategoryTheory CategoryTheory.Limits

universe u v w w' w'' t

variable (R : Type u) [CommRing R]

/-- A differential graded algebra over a commutative ring `R`: an `R`-algebra `A` with a
`ℤ`-grading `A = ⊕_n A^n` making it a graded algebra, and an `R`-linear differential `d` of degree
`+1` with `d ∘ d = 0` satisfying the Leibniz rule on homogeneous elements. -/
@[sga "6 VII 2.1"]
structure DifferentialGradedAlgebra where
  /-- The underlying type of the algebra, independent of the base-ring universe. -/
  A : Type v
  [ring : Ring A]
  [isAlg : Algebra R A]
  /-- The `ℤ`-grading `A = ⊕_n A^n` by `R`-submodules. -/
  grading : ℤ → Submodule R A
  /-- The grading makes `A` a graded algebra: `A = ⊕_n A^n`, `A^n · A^m ⊆ A^{n+m}` and `1 ∈ A^0`. -/
  [gradedAlg : GradedAlgebra grading]
  /-- The differential, an `R`-linear endomorphism. -/
  d : A →ₗ[R] A
  /-- Square-zero: `d ∘ d = 0`. -/
  d_comp_d : d ∘ₗ d = 0
  /-- The differential has degree `+1`. -/
  d_mem : ∀ (n : ℤ) (a : A), a ∈ grading n → d a ∈ grading (n + 1)
  /-- Leibniz rule: for `a ∈ A^n` and `b ∈ A^m`, `d (a * b) = d a * b + (-1)^n • (a * d b)`. -/
  leibniz : ∀ (n m : ℤ) (a b : A), a ∈ grading n → b ∈ grading m →
    d (a * b) = d a * b + (n.negOnePow : ℤ) • (a * d b)

attribute [instance] DifferentialGradedAlgebra.ring DifferentialGradedAlgebra.isAlg
  DifferentialGradedAlgebra.gradedAlg

variable {R}

/-- The differential of a differential graded algebra kills the unit. -/
theorem DifferentialGradedAlgebra.d_one (A : DifferentialGradedAlgebra.{u, v} R) : A.d 1 = 0 := by
  have h : (1 : A.A) ∈ A.grading 0 := SetLike.one_mem_graded A.grading
  simpa using A.leibniz 0 0 1 1 h h

/-- A right differential graded module over a differential graded algebra `(A, d)`: an `R`-module
`M` with an `R`-bilinear right `A`-action, a `ℤ`-grading `M = ⊕_n M^n` by `R`-submodules with
`M^n A^m ⊆ M^{n+m}`, and an `R`-linear differential `d` of degree `+1` with `d ∘ d = 0` satisfying
the Leibniz rule on homogeneous elements. -/
@[stacks 09JI]
structure DifferentialGradedModule (A : DifferentialGradedAlgebra.{u, v} R) where
  /-- The underlying type of the module, independent of the base ring and algebra. -/
  M : Type w
  [addCommGroup : AddCommGroup M]
  [module : Module R M]
  /-- The right `A`-action, as a module over `A.Aᵐᵒᵖ`: the right action of `a : A.A` on `x : M` is
  `MulOpposite.op a • x`. -/
  [rmodule : Module (MulOpposite A.A) M]
  /-- The `R`-module structure is compatible with the right `A`-action: `r • x` is the right action
  of `algebraMap R A r` on `x`. -/
  [isScalarTower : IsScalarTower R (MulOpposite A.A) M]
  /-- The `ℤ`-grading `M = ⊕_n M^n` by `R`-submodules. -/
  grading : ℤ → Submodule R M
  /-- The grading is a direct sum decomposition `M = ⊕_n M^n`. -/
  [decomposition : DirectSum.Decomposition grading]
  /-- Graded module: `M^n · A^m ⊆ M^{n+m}`. -/
  smul_mem : ∀ (n m : ℤ) (x : M) (a : A.A), x ∈ grading n → a ∈ A.grading m →
    (MulOpposite.op a) • x ∈ grading (n + m)
  /-- The differential, an `R`-linear endomorphism. -/
  d : M →ₗ[R] M
  /-- Square-zero: `d ∘ d = 0`. -/
  d_comp_d : d ∘ₗ d = 0
  /-- The differential has degree `+1`. -/
  d_mem : ∀ (n : ℤ) (x : M), x ∈ grading n → d x ∈ grading (n + 1)
  /-- Leibniz rule: for `x ∈ M^n` and `a ∈ A^m`, `d (x a) = (d x) a + (-1)^n • (x (d a))`. -/
  leibniz : ∀ (n m : ℤ) (x : M) (a : A.A), x ∈ grading n → a ∈ A.grading m →
    d ((MulOpposite.op a) • x) = (MulOpposite.op a) • (d x)
      + (n.negOnePow : ℤ) • ((MulOpposite.op (A.d a)) • x)

attribute [instance] DifferentialGradedModule.addCommGroup DifferentialGradedModule.module
  DifferentialGradedModule.rmodule DifferentialGradedModule.isScalarTower
  DifferentialGradedModule.decomposition

variable {A : DifferentialGradedAlgebra.{u, v} R}

/-- A homomorphism of right differential graded `A`-modules: an `R`-linear map respecting the right
`A`-action, the grading and the differential. -/
@[ext]
structure DifferentialGradedModule.Hom (M : DifferentialGradedModule.{u, v, w} A)
    (N : DifferentialGradedModule.{u, v, w'} A) where
  /-- The underlying `R`-linear map. -/
  toFun : M.M →ₗ[R] N.M
  /-- Compatibility with the right `A`-action: `f (x a) = (f x) a`. -/
  map_smul : ∀ (x : M.M) (a : A.A), toFun ((MulOpposite.op a) • x) = (MulOpposite.op a) • (toFun x)
  /-- Compatibility with the gradings: `f(M^n) ⊆ N^n`. -/
  map_grading : ∀ (n : ℤ) (x : M.M), x ∈ M.grading n → toFun x ∈ N.grading n
  /-- Compatibility with the differentials: `f ∘ d_M = d_N ∘ f`. -/
  map_d : toFun ∘ₗ M.d = N.d ∘ₗ toFun

namespace DifferentialGradedModule

/-- A homomorphism of differential graded modules commutes with the differentials. -/
theorem Hom.toFun_d_apply {M : DifferentialGradedModule.{u, v, w} A}
    {N : DifferentialGradedModule.{u, v, w'} A} (f : Hom M N) (x : M.M) :
    f.toFun (M.d x) = N.d (f.toFun x) :=
  LinearMap.congr_fun f.map_d x

/-- Membership in a graded piece `M^i` transported along an equality of degrees `i = j`. -/
theorem mem_grading_congr {M : DifferentialGradedModule.{u, v, w} A} {i j : ℤ} (hij : i = j)
    {z : M.M} (hz : z ∈ M.grading i) : z ∈ M.grading j :=
  hij ▸ hz

/-- The right action of the image of `r : R` in the algebra on a differential graded module is the
action of `r`. -/
theorem op_algebraMap_smul (M : DifferentialGradedModule.{u, v, w} A) (r : R) (m : M.M) :
    MulOpposite.op (algebraMap R A.A r) • m = r • m := by
  rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, MulOpposite.op_one]
  exact smul_one_smul (MulOpposite A.A) r m

/-- The identity homomorphism. -/
def Hom.id (M : DifferentialGradedModule.{u, v, w} A) : Hom M M where
  toFun := LinearMap.id
  map_smul _ _ := rfl
  map_grading _ _ hx := hx
  map_d := by simp

/-- Composition of homomorphisms of differential graded modules. -/
def Hom.comp {M : DifferentialGradedModule.{u, v, w} A}
    {N : DifferentialGradedModule.{u, v, w'} A} {P : DifferentialGradedModule.{u, v, w''} A}
    (g : Hom N P) (f : Hom M N) : Hom M P where
  toFun := g.toFun ∘ₗ f.toFun
  map_smul := by intro x a; simp [f.map_smul, g.map_smul]
  map_grading n x hx := g.map_grading n _ (f.map_grading n x hx)
  map_d := by
    rw [LinearMap.comp_assoc, f.map_d, ← LinearMap.comp_assoc, g.map_d, LinearMap.comp_assoc]

/-- The category `Mod_(A, d)` of (right) differential graded `A`-modules. -/
instance : Category (DifferentialGradedModule.{u, v, w} A) where
  Hom M N := Hom M N
  id M := Hom.id M
  comp f g := Hom.comp g f
  id_comp := by intro M N f; ext x; simp [Hom.comp, Hom.id]
  comp_id := by intro M N f; ext x; simp [Hom.comp, Hom.id]
  assoc := by intro M N P Q f g h; ext x; simp [Hom.comp]

/-- The underlying map of a composite is the composite of the underlying maps. -/
@[simp] lemma Hom.comp_toFun_apply {M N P : DifferentialGradedModule.{u, v, w} A}
    (f : M ⟶ N) (g : N ⟶ P) (x : M.M) : (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

/-- The inverse of an isomorphism of differential graded modules is its left inverse on elements. -/
theorem iso_inv_hom_apply {X Y : DifferentialGradedModule.{u, v, w} A} (f : X ≅ Y) (x : X.M) :
    f.inv.toFun (f.hom.toFun x) = x :=
  LinearMap.congr_fun (congrArg Hom.toFun f.hom_inv_id) x

/-- The inverse of an isomorphism of differential graded modules is its right inverse on elements.
-/
theorem iso_hom_inv_apply {X Y : DifferentialGradedModule.{u, v, w} A} (f : X ≅ Y) (y : Y.M) :
    f.hom.toFun (f.inv.toFun y) = y :=
  LinearMap.congr_fun (congrArg Hom.toFun f.inv_hom_id) y

/-- The zero homomorphism. -/
instance instZero (M : DifferentialGradedModule.{u, v, w} A)
    (N : DifferentialGradedModule.{u, v, w'} A) : Zero (Hom M N) where
  zero :=
    { toFun := 0
      map_smul := by simp
      map_grading := by simp
      map_d := by simp }

/-- Addition of homomorphisms. -/
instance instAdd (M : DifferentialGradedModule.{u, v, w} A)
    (N : DifferentialGradedModule.{u, v, w'} A) : Add (Hom M N) where
  add f g :=
    { toFun := f.toFun + g.toFun
      map_smul := fun x a ↦ by
        simp only [LinearMap.add_apply, f.map_smul, g.map_smul, smul_add]
      map_grading := fun n x hx ↦
        (N.grading n).add_mem (f.map_grading n x hx) (g.map_grading n x hx)
      map_d := by rw [LinearMap.add_comp, LinearMap.comp_add, f.map_d, g.map_d] }

/-- Negation of homomorphisms. -/
instance instNeg (M : DifferentialGradedModule.{u, v, w} A)
    (N : DifferentialGradedModule.{u, v, w'} A) : Neg (Hom M N) where
  neg f :=
    { toFun := -f.toFun
      map_smul := fun x a ↦ by simp only [LinearMap.neg_apply, f.map_smul, smul_neg]
      map_grading := fun n x hx ↦ (N.grading n).neg_mem (f.map_grading n x hx)
      map_d := by rw [LinearMap.neg_comp, LinearMap.comp_neg, f.map_d] }

/-- Subtraction of homomorphisms. -/
instance instSub (M : DifferentialGradedModule.{u, v, w} A)
    (N : DifferentialGradedModule.{u, v, w'} A) : Sub (Hom M N) where
  sub f g := f + -g

/-- The underlying map of `0` is zero. -/
@[simp] lemma Hom.hom_zero_toFun (M : DifferentialGradedModule.{u, v, w} A)
    (N : DifferentialGradedModule.{u, v, w'} A) :
    (0 : Hom M N).toFun = 0 := rfl

/-- The underlying map of `f + g` is the sum of the underlying maps. -/
@[simp] lemma Hom.hom_add_toFun {M : DifferentialGradedModule.{u, v, w} A}
    {N : DifferentialGradedModule.{u, v, w'} A} (f g : Hom M N) :
    (f + g).toFun = f.toFun + g.toFun := rfl

/-- The underlying map of `-f` is the negation of the underlying map. -/
@[simp] lemma Hom.hom_neg_toFun {M : DifferentialGradedModule.{u, v, w} A}
    {N : DifferentialGradedModule.{u, v, w'} A} (f : Hom M N) :
    (-f).toFun = -f.toFun := rfl

/-- The underlying map of `f - g` is the difference of the underlying maps. -/
@[simp] lemma Hom.hom_sub_toFun {M : DifferentialGradedModule.{u, v, w} A}
    {N : DifferentialGradedModule.{u, v, w'} A} (f g : Hom M N) :
    (f - g).toFun = f.toFun - g.toFun :=
  (sub_eq_add_neg _ _).symm

/-- The additive commutative group structure on hom-sets, transported from the
underlying linear maps via the injective `toFun`. -/
instance instAddCommGroup
    (M : DifferentialGradedModule.{u, v, w} A)
    (N : DifferentialGradedModule.{u, v, w'} A) : AddCommGroup (Hom M N) where
  add := (· + ·)
  zero := 0
  neg := (- ·)
  sub := (· - ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by intro f g h; ext x; simp [add_assoc]
  zero_add := by intro f; ext x; simp
  add_zero := by intro f; ext x; simp
  add_comm := by intro f g; ext x; simp [add_comm]
  neg_add_cancel := by intro f; ext x; simp
  sub_eq_add_neg := by intro f g; ext x; simp [sub_eq_add_neg]

/-- The category `Mod_(A, d)` is preadditive. -/
instance instPreadditive : Preadditive (DifferentialGradedModule.{u, v, w} A) where
  homGroup M N := instAddCommGroup M N
  add_comp _ _ _ _ _ h := Hom.ext (LinearMap.comp_add _ _ h.toFun)
  comp_add _ _ _ f _ _ := Hom.ext (LinearMap.add_comp f.toFun _ _)

end DifferentialGradedModule
