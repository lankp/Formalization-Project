/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/Transport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification

/-!
# The sheafification of a commutative graded algebra

The degreewise sheafification of a commutative graded algebra of presheaves of modules is a
commutative sheaf of graded algebras.

## Main results

* `DCAG.GradedAlgebra.heq_sheafify_mul_comm`: the multiplication of the sheafification is
  commutative -/

@[expose] public noncomputable section

open CategoryTheory Opposite PresheafOfModules

namespace DCAG.GradedAlgebra

universe v u t a

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {P : ℤ → PresheafOfModules.{a} R.obj} (A : GradedAlgebra P)
  (S : ℤ → SheafOfModules.{a} R) (u : ∀ n, P n ⟶ (S n).val)
  [∀ n, PresheafOfModules.IsLocallySurjective J (u n)]
  [∀ n, PresheafOfModules.IsLocallyInjective J (u n)]

section Sheafify

variable {R₀ : Cᵒᵖ ⥤ RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]
  {Q : ℤ → PresheafOfModules.{a} R₀} (B : GradedAlgebra Q)

/-- The degreewise sheafification of a commutative graded algebra of presheaves of modules is
commutative. -/
public theorem heq_sheafify_mul_comm
    (hc : ∀ (i j : ℤ) (X : Cᵒᵖ) (x : (Q i).obj X) (y : (Q j).obj X),
      HEq ((B.mul i j).app X x y) ((B.mul j i).app X y x))
    (i j : ℤ) (X : C) (a : ((B.sheafify α).piece i).val.obj (op X))
    (b : ((B.sheafify α).piece j).val.obj (op X)) :
    HEq (((B.sheafify α).mul i j).app (op X) a b)
      (((B.sheafify α).mul j i).app (op X) b a) := by
  refine heq_of_isSeparated
    (congrArg (fun n : ℤ ↦ (PresheafOfModules.sheafification α).obj (Q n)) (add_comm i j))
    (J.intersection_covering (liftSieve_mem α (Q i) a) (liftSieve_mem α (Q j) b)) ?_
  rintro Y f ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩
  refine (heq_of_eq (B.sheafifyMul_restrict α i j f.op a b x₀ y₀ hx₀ hy₀)).trans
    (HEq.trans ?_ (heq_of_eq (B.sheafifyMul_restrict α j i f.op b a y₀ x₀ hy₀ hx₀)).symm)
  exact heq_apply _ _
    (fun n s ↦ Hom.app (PresheafOfModules.sheafifyUnit α (Q n)) (op Y) s) (add_comm i j)
    (hc i j (op Y) x₀ y₀)

end Sheafify

end DCAG.GradedAlgebra

end
