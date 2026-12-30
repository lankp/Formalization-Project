/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/ScalarTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: split in two; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LimitHomDescent.Counterexample
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Scheme

/-!
# The perfect unit over a field
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

variable {k : Type u} [Field k]

/-- `O_{Spec k}[0]` as a perfect object. -/
abbrev perfectUnitSpecField : PerfectDerivedCategory (Spec (.of k)) :=
  ⟨(DerivedCategory.singleFunctor (Spec (.of k)).Modules 0).obj
    (SheafOfModules.unit (Spec (.of k)).ringCatSheaf), DescentSituation.isPerfect_unitObj _⟩

end AlgebraicGeometry
