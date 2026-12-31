/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DegreeZeroDerivedStructure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.Linear
public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroAlgebra
public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroShift
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategory
public import Preliminaries.DifferentialGradedAlgebra.Module.ExtLinear
public import Preliminaries.DifferentialGradedAlgebra.Module.Pretriangulated

/-!
# The equivalence `D(S, d) ≌ D(A)` is linear and commutes with the shift

Let `S` be an `R`-algebra in degree zero and `A` an `R`-algebra identified with `Sᵐᵒᵖ`. The
equivalence between the derived category of differential graded modules over `S` and the derived
category of `A`-modules is additive, `R`-linear and commutes with the shift.

## Main definitions

* `DifferentialGradedModule.degreeZeroDerivedComponentIso`: the equivalence sends a differential
  graded module to its complex of `A`-modules
* `DifferentialGradedModule.degreeZeroDerivedEquivalence_functor_commShift`: the compatibility with
  the shift

## Main results

* `DifferentialGradedModule.degreeZeroDerivedEquivalence_functor_linear`: the equivalence is
  `R`-linear -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DifferentialGradedAlgebra
open scoped ModuleCat.Algebra

universe u w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A]

attribute [local instance] degreeZeroOppositeModule degreeZeroComponentModule

variable {S : Type u} [Ring S] [Algebra R S] [IsOppositeAlgebra R S A]

/-- The functor from differential graded modules over `S` to complexes of `A`-modules is `R`-linear.
-/
instance degreeZeroComponentFunctor_linear :
    (degreeZeroComponentFunctor R A).Linear R where
  map_smul {_ N} f r := by
    ext n x
    apply Subtype.ext
    have h : oppositeEquiv R S A (algebraMap R A r) • (f.toFun x.1) = r • f.toFun x.1 := by
      rw [oppositeEquiv_algebraMap]
      exact op_algebraMap_smul N r (f.toFun x.1)
    exact h.symm

section Derived

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- The equivalence `D(S, d) ≌ D(A)` lifts the functor from differential graded modules to `D(A)`.
-/
instance degreeZeroDerivedLifting :
    Localization.Lifting
      (toHomotopyCategory (degreeZero R S) ⋙ (quasiIsomorphisms (degreeZero R S)).Q)
      ((HomologicalComplex.quasiIso (ModuleCat.{u} A) (.up ℤ)).inverseImage
        (degreeZeroComponentFunctor R A))
      (degreeZeroComponentFunctor R A ⋙ DerivedCategory.Q)
      (degreeZeroDerivedEquivalence (R := R) (A := A)).functor := by
  have := degreeZero_localization (R := R) (A := A)
  have := degreeZeroComponentFunctor_comp_Q_isLocalization (R := R) (A := A)
  exact inferInstanceAs (Localization.Lifting _ _ _
    (Localization.uniq
      (toHomotopyCategory (degreeZero R S) ⋙ (quasiIsomorphisms (degreeZero R S)).Q)
      (degreeZeroComponentFunctor R A ⋙ DerivedCategory.Q)
      ((HomologicalComplex.quasiIso (ModuleCat.{u} A) (.up ℤ)).inverseImage
        (degreeZeroComponentFunctor R A))).functor)

/-- The equivalence `D(S, d) ≌ D(A)` sends a differential graded module to its complex of
`A`-modules. -/
def degreeZeroDerivedComponentIso :
    (toHomotopyCategory (degreeZero R S) ⋙ (quasiIsomorphisms (degreeZero R S)).Q) ⋙
        (degreeZeroDerivedEquivalence (R := R) (A := A)).functor ≅
      degreeZeroComponentFunctor R A ⋙ DerivedCategory.Q := by
  have := degreeZero_localization (R := R) (A := A)
  have := degreeZeroComponentFunctor_comp_Q_isLocalization (R := R) (A := A)
  exact Localization.compUniqFunctor _ _ _

/-- The equivalence `D(degreeZero R S, d) ≌ D(A)` is additive: both categories are
pre-triangulated, so they have binary products, and an equivalence preserves them. -/
instance degreeZeroDerivedEquivalence_functor_additive :
    (degreeZeroDerivedEquivalence (R := R) (A := A)).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The equivalence `D(S, d) ≌ D(A)` is `R`-linear. -/
instance degreeZeroDerivedEquivalence_functor_linear :
    (degreeZeroDerivedEquivalence (R := R) (A := A)).functor.Linear R := by
  have := degreeZero_localization (R := R) (A := A)
  rw [← Localization.functor_linear_iff
    (toHomotopyCategory (degreeZero R S) ⋙ (quasiIsomorphisms (degreeZero R S)).Q)
    ((HomologicalComplex.quasiIso (ModuleCat.{u} A) (.up ℤ)).inverseImage
      (degreeZeroComponentFunctor R A)) R
    (degreeZeroComponentFunctor R A ⋙ DerivedCategory.Q)
    (degreeZeroDerivedEquivalence (R := R) (A := A)).functor]
  infer_instance

/-- The equivalence `D(S, d) ≌ D(A)` commutes with the shift. -/
instance degreeZeroDerivedEquivalence_functor_commShift :
    (degreeZeroDerivedEquivalence (R := R) (A := A)).functor.CommShift ℤ := by
  have := degreeZero_localization (R := R) (S := S) (A := A)
  exact Functor.commShiftOfLocalization
    (toHomotopyCategory (degreeZero R S) ⋙ (quasiIsomorphisms (degreeZero R S)).Q)
    ((HomologicalComplex.quasiIso (ModuleCat.{u} A) (.up ℤ)).inverseImage
      (degreeZeroComponentFunctor R A)) ℤ
    (degreeZeroComponentFunctor R A ⋙ DerivedCategory.Q)
    (degreeZeroDerivedEquivalence (R := R) (A := A)).functor

end Derived

end DifferentialGradedModule

end
