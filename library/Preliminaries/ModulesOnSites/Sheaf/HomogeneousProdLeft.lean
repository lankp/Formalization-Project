/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/HomogeneousProdLeft.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification

/-!
# Products of sections of degree one of a graded algebra, from the left

## Main definitions

* `DCAG.GradedAlgebra.homogeneousProdLeft`: the product `z₀ · (z₁ ⋯ zₙ₋₁)`, formed from the left.

## Main results

* `DCAG.GradedAlgebra.homogeneousProdLeft_eq_homogeneousProd`: it is equal to the product formed
  from the right.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory Opposite

universe v u w a

namespace DCAG.GradedAlgebra

section ProdLeft

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  {Pc : ℤ → PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)}
  (A : DCAG.GradedAlgebra Pc)

/-- `DCAG.GradedAlgebra.incl` is injective, with `DCAG.GradedAlgebra.proj` as a left
inverse. -/
theorem incl_inj_of_proj {i : ℤ} {X : Cᵒᵖ} {x y : (Pc i).obj X} (h : A.incl i x = A.incl i y) :
    x = y := by
  have h2 := congrArg (A.proj X i) h
  rwa [A.proj_incl, A.proj_incl] at h2

/-- Transporting a homogeneous section along an equality of degrees does not change its image in
the ungraded realization. -/
theorem incl_degCast {X : Cᵒᵖ} {i j : ℤ} (h : i = j) (x : (Pc i).obj X) :
    A.incl j (_root_.DCAG.degCast (F := fun k : ℤ => ((Pc k).obj X : Type (max w a))) h x)
      = A.incl i x := by
  subst h
  rfl

/-- The ordered product of `n` degree-one local sections of a graded algebra, multiplying on the
left: `z₀ · (z₁ ⋯ zₙ₋₁)`. -/
noncomputable def homogeneousProdLeft (X : Cᵒᵖ) :
    (n : ℕ) → (Fin n → (Pc 1).obj X) → (Pc (n : ℤ)).obj X
  | 0, _ => A.one.eval X
  | n + 1, z =>
      _root_.DCAG.degCast (F := fun k : ℤ => ((Pc k).obj X : Type (max w a)))
        (show (1 : ℤ) + (n : ℤ) = ((n + 1 : ℕ) : ℤ) by lia)
        ((A.mul 1 (n : ℤ)).app X (z 0) (homogeneousProdLeft X n fun i => z i.succ))

/-- The left-handed ordered product of degree-one sections, read in the ungraded realization, is the
product of their images. -/
theorem incl_homogeneousProdLeft (X : Cᵒᵖ) (n : ℕ) (z : Fin n → (Pc 1).obj X) :
    A.incl (n : ℤ) (A.homogeneousProdLeft X n z) = (List.ofFn fun i => A.incl 1 (z i)).prod := by
  induction n with
  | zero =>
      rw [List.ofFn_zero, List.prod_nil]
      exact (A.one_eq_incl X).symm
  | succ n ih =>
      rw [homogeneousProdLeft,
        A.incl_degCast (show (1 : ℤ) + (n : ℤ) = ((n + 1 : ℕ) : ℤ) by lia),
        List.ofFn_succ, List.prod_cons, ← ih fun i => z i.succ]
      exact (A.incl_mul_incl 1 (n : ℤ) (z 0) (A.homogeneousProdLeft X n fun i => z i.succ)).symm

/-- The left-handed and right-handed ordered products of degree-one sections agree. -/
theorem homogeneousProdLeft_eq_homogeneousProd (X : Cᵒᵖ) (n : ℕ) (z : Fin n → (Pc 1).obj X) :
    A.homogeneousProdLeft X n z = A.homogeneousProd X n z :=
  A.incl_inj_of_proj
    ((A.incl_homogeneousProdLeft X n z).trans (A.incl_homogeneousProd X n z).symm)

/-- The left-handed ordered product of degree-one sections commutes with restriction. -/
theorem homogeneousProdLeft_naturality {X Y : Cᵒᵖ} (f : X ⟶ Y) (n : ℕ)
    (z : Fin n → (Pc 1).obj X) :
    (Pc (n : ℤ)).map f (A.homogeneousProdLeft X n z) =
      A.homogeneousProdLeft Y n fun i => (Pc 1).map f (z i) := by
  rw [A.homogeneousProdLeft_eq_homogeneousProd X n z,
    A.homogeneousProdLeft_eq_homogeneousProd Y n fun i => (Pc 1).map f (z i)]
  exact A.homogeneousProd_naturality f n z

end ProdLeft

end DCAG.GradedAlgebra
