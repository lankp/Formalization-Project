/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CoherentAdicSystem/Equivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.AffineComparison

/-!
# The ideal sheaf of an ideal on an affine scheme

## Main results

* `ofIdealTop_ideal_top`: the global sections of the sheaf of ideals given by an ideal `I` are `I`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01HR
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Coherent

/-- On an affine scheme the global sections of the sheaf of ideals given by an ideal `I` are `I`. -/
theorem ofIdealTop_ideal_top (X : Scheme.{u}) [IsAffine X] (I : Ideal Γ(X, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop I).ideal ⟨⊤, isAffineOpen_top X⟩ = I := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  have hmap : (X.presheaf.map (homOfLE (le_top (a := (⊤ : X.Opens)))).op).hom =
      RingHom.id _ := by
    rw [show (homOfLE (le_top (a := (⊤ : X.Opens)))).op = 𝟙 (op (⊤ : X.Opens)) from
      Subsingleton.elim _ _]
    ext a
    exact congrArg (fun f ↦ f a) (X.presheaf.map_id (op (⊤ : X.Opens)))
  rw [hmap, Ideal.map_id]

end DCAG.Coherent
