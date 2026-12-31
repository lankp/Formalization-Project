/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/Complex/ExteriorAlgebraComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences

/-!
# Exterior algebras of isomorphic sheaves of modules

An isomorphism `M ≅ N` of sheaves of modules induces isomorphisms between the exterior powers of `M`
and `N`.

## Main definitions

* `SheafOfModules.GradedAlgebra.IsExteriorAlgebra.pieceIsoOfIso`: the isomorphism in each degree

## Main results

* `SheafOfModules.GradedAlgebra.IsExteriorAlgebra.isIso_desc_app`: the homomorphism of exterior
  algebras that extends an isomorphism `M ⟶ N` is an isomorphism in every degree -/

@[expose] public section

open CategoryTheory

universe t a v₁ u₁

namespace SheafOfModules.GradedAlgebra

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {M N : SheafOfModules.{a} R} {A B : GradedAlgebra.{t, a} R}

/-- Precomposing a square-zero degree-one generator with a morphism of sheaves of modules
leaves it square-zero. -/
theorem SquareZero.comp {κ : N ⟶ B.piece 1} (hκ : SquareZero κ) (c : M ⟶ N) :
    SquareZero (c ≫ κ) := by
  intro U s
  change (B.mul 1 1).app U (κ.val.app U (c.val.app U s)) (κ.val.app U (c.val.app U s)) = 0
  exact hκ U (c.val.app U s)

/-- The exterior algebras of two isomorphic sheaves of modules are isomorphic in every degree,
by the comparison homomorphism determined by the generators and the isomorphism. -/
noncomputable def IsExteriorAlgebra.pieceIsoOfIso {ι : M ⟶ A.piece 1} {κ : N ⟶ B.piece 1}
    (hA : IsExteriorAlgebra A ι) (hB : IsExteriorAlgebra B κ) (c : M ⟶ N) (hc : IsIso c)
    (n : ℤ) : A.piece n ≅ B.piece n :=
  hA.pieceIso (hB.comp_iso c hc) n

/-- The comparison homomorphism out of an exterior algebra of `M` into one of `N` extending an
isomorphism `M ⟶ N` is an isomorphism in every degree. -/
theorem IsExteriorAlgebra.isIso_desc_app {ι : M ⟶ A.piece 1} {κ : N ⟶ B.piece 1}
    (hA : IsExteriorAlgebra A ι) (hB : IsExteriorAlgebra B κ) (c : M ⟶ N) (hc : IsIso c)
    (hκ : SquareZero (c ≫ κ)) (n : ℤ) : IsIso ((hA.desc B (c ≫ κ) hκ).app n) :=
  (hA.pieceIsoOfIso hB c hc n).isIso_hom

end SheafOfModules.GradedAlgebra
