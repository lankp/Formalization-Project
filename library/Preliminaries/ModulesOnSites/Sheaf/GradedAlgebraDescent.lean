/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEssentialImage
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor

/-!
# Descent of a sheaf of graded algebras to a quotient of the ring sheaf
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u t a

namespace SheafOfModules.GradedAlgebra

open DCAG.SheafOfModules.ChangeOfRings

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R R' : Sheaf J RingCat.{t}} (α : R ⟶ R') [Presheaf.IsLocallySurjective J α.hom]
  (A : GradedAlgebra.{t, t} R)
  (hA : ∀ (n : ℤ) (X : Cᵒᵖ) (b : R.obj.obj X), b ∈ RingHom.ker (α.hom.app X).hom →
    ∀ m : (A.piece n).val.obj X, b • m = 0)

/-- The sheaf of graded `R`-algebras `A`, annihilated by the kernel of a locally surjective `α : R ⟶
R'`, as one of graded `R'`-algebras. -/
def descend : GradedAlgebra.{t, t} R' where
  piece n := liftedSheaf α (A.piece n) (hA n)
  mul i j :=
    DCAG.BilinearMap.ofRestrictScalars α.hom
      ((((A.mul i j).compLeft
            (restrictScalarsLiftedSheafIso α (A.piece i) (hA i)).hom.val).compRight
          (restrictScalarsLiftedSheafIso α (A.piece j) (hA j)).hom.val).postcomp
        (restrictScalarsLiftedSheafIso α (A.piece (i + j)) (hA (i + j))).inv.val)
      ((A.piece (i + j)).isSheaf.isSeparated)
  one := A.one
  mul_assoc i j k U x y z := A.mul_assoc i j k U x y z
  one_mul i U x := A.one_mul i U x
  mul_one i U x := A.mul_one i U x

/-- The pieces of `descend α A hA` with scalars restricted to `R` are those of `A`. -/
def restrictScalarsDescendPieceIso (n : ℤ) :
    (SheafOfModules.restrictScalars α).obj ((descend α A hA).piece n) ≅ A.piece n :=
  restrictScalarsLiftedSheafIso α (A.piece n) (hA n)

end SheafOfModules.GradedAlgebra
