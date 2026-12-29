/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/TriangleMorphismHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

/-!
# Comparing the cohomology of distinguished triangles

Small tools for comparing the cohomology of objects of a derived category along a morphism of
distinguished triangles.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

open HomologySequence

variable {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _)
include hT

/-- In a distinguished triangle, the third vertex has no `H^n` when the first map is onto on
`H^n` and injective on `H^{n+1}`. -/
theorem isZero_homologyFunctor_obj₃ (n : ℤ) (h₁ : Epi ((homologyFunctor C n).map T.mor₁))
    (h₂ : Mono ((homologyFunctor C (n + 1)).map T.mor₁)) :
    IsZero ((homologyFunctor C n).obj T.obj₃) :=
  (exact₃ T hT n (n + 1) rfl).isZero_X₂ ((epi_homologyMap_mor₁_iff T hT n).1 h₁)
    ((mono_homologyMap_mor₁_iff T hT n (n + 1) rfl).1 h₂)

end DerivedCategory
