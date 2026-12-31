/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategoryIsoDetection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategory
public import Preliminaries.Tags.StacksAttribute

/-!
# Cohomology detects quasi-isomorphisms

## Main results

* `DifferentialGradedModule.quasiIsomorphisms_iff_forall_isIso_degreeZeroCohomology`: a morphism of
  `K(A, d)` is a quasi-isomorphism if and only if it induces isomorphisms on `H^n` for all `n`.

## References

* [Stacks Project, Tag 09KW](https://stacks.math.columbia.edu/tag/09KW)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra R)

/-- A morphism `g` of `K(A, d)` is a quasi-isomorphism if and only if `H⁰(g[n])` is an isomorphism
for all `n`. -/
@[stacks 09KW "cohomology detects quasi-isomorphisms"]
theorem quasiIsomorphisms_iff_forall_isIso_degreeZeroCohomology {X Y : HomotopyCategory A}
    (g : X ⟶ Y) :
    quasiIsomorphisms A g ↔
      ∀ n : ℤ, IsIso ((degreeZeroHomologyOnHomotopy A).map (g⟦n⟧')) := by
  rw [← acyclic_trW_eq_quasiIsomorphisms A,
    ← homologicalKernel_degreeZeroHomology_eq_acyclic A]
  let := degreeZeroHomologyOnHomotopy_isHomological A
  let : (degreeZeroHomologyOnHomotopy A).ShiftSequence ℤ :=
    Functor.ShiftSequence.tautological _ ℤ
  exact (degreeZeroHomologyOnHomotopy A).mem_homologicalKernel_trW_iff g

end DifferentialGradedModule

end
