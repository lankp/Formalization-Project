/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraUniversalTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Data.DFinsupp.BigOperators
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import SchemeTheory.Divisors.Groupoids.FittingIdealSheaf
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme

/-!
# Exterior algebras up to isomorphism

## References

* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public section

open CategoryTheory

universe t a v u

namespace SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {M : SheafOfModules.{a} R}

namespace IsExteriorAlgebra

variable {A B : GradedAlgebra.{t, a} R} {ι : M ⟶ A.piece 1}

/-- Let `A` be the exterior algebra of `M`, and `κ : M ⟶ B₁` a morphism with square zero. If the
homomorphism `A ⟶ B` of `κ` is an isomorphism in every degree, then `B` is the exterior algebra of
`M`. -/
theorem of_desc_isIso (hA : IsExteriorAlgebra A ι) (κ : M ⟶ B.piece 1) (hκ : SquareZero κ)
    (h : ∀ n : ℤ, IsIso ((hA.desc B κ hκ).app n)) : IsExteriorAlgebra B κ := by
  have hext : ι ≫ (hA.desc B κ hκ).app 1 = κ := hA.desc_extends B κ hκ
  have := h
  have huniv := hA.isUniversal.ofDegreewiseIso (hA.desc B κ hκ) (by rw [hext]; exact hκ)
  rw [hext] at huniv
  exact huniv

end IsExteriorAlgebra

end SheafOfModules.GradedAlgebra
