/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/HomFromStructureSheafLinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# Linear structures on a derived category

## Main results

* `DerivedCategory.smul_id_eq_smul_id_of_forall`: scalars that act in the same way on the objects of
  `C` act in the same way on the objects of `D(C)`.
-/

public section

open CategoryTheory

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] [Linear R₁ C] [Linear R₂ C]

/-- If `r₁` and `r₂` act in the same way on every object of `C`, then they act in the same way on
every object of `D(C)`. -/
theorem smul_id_eq_smul_id_of_forall (r₁ : R₁) (r₂ : R₂) (h : ∀ B : C, r₁ • 𝟙 B = r₂ • 𝟙 B)
    (N : DerivedCategory C) : r₁ • 𝟙 N = r₂ • 𝟙 N := by
  have hB : r₁ • 𝟙 (Q.objPreimage N) = r₂ • 𝟙 (Q.objPreimage N) := by
    ext n
    exact h _
  have hQ : r₁ • 𝟙 (Q.obj (Q.objPreimage N)) = r₂ • 𝟙 (Q.obj (Q.objPreimage N)) := by
    rw [← Q.map_id, ← Functor.Linear.map_smul, ← Functor.Linear.map_smul, hB]
  simpa using (Q.objObjPreimageIso N).inv ≫= hQ =≫ (Q.objObjPreimageIso N).hom

end DerivedCategory

end
