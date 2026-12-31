/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Descent/ShrunkStagePrime.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.RingTheory.Ideal.Over

/-!
# Elements outside a prime
-/

@[expose] public section

namespace DCAG.EtaleCohomology

/-- Let the prime `q` lie over `p`.  If `x ∉ p`, then the image of `x` is not in `q`. -/
theorem notMem_algebraMap_of_liesOver {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (p : Ideal A) (q : Ideal R) [q.LiesOver p] {x : A} (hx : x ∉ p) :
    algebraMap A R x ∉ q := fun hmem ↦ hx (by
  rw [q.over_def p, Ideal.under_def]
  exact Ideal.mem_comap.mpr hmem)

end DCAG.EtaleCohomology
