/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/EulerChar/Cohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Sheaf cohomology on a scheme over a field

For a scheme with a structure morphism to the spectrum of a field, the cohomology of a sheaf of
modules is a vector space over that field: scalars are restricted along the structure morphism.

## Main definitions

* `AlgebraicGeometry.cohomologyOverField`: the cohomology of a sheaf of modules on a scheme over a
  field, as a vector space over that field.

## References

* [Stacks Project, Tag 0BEF](https://stacks.math.columbia.edu/tag/0BEF)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- Taking the global sections of sheaves of modules on a scheme is an additive functor. -/
instance evaluationAdditive (X : Scheme.{u}) :
    (SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).Additive where

/-- The cohomology `Hⁿ(X, ℱ)` of a sheaf of modules on a scheme `X` over a field `k`, with its
structure of a `k`-vector space. -/
def cohomologyOverField (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (F : X.Modules) (n : ℕ) : ModuleCat.{u} k :=
  (ModuleCat.restrictScalars
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom).obj
    ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived n |>.obj F)

end AlgebraicGeometry
