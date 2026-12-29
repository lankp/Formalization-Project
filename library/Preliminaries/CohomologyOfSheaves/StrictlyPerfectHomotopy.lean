/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/StrictlyPerfectHomotopy.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Preliminaries.CohomologyOfSheaves.TriangleLemmas
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# Building a null homotopy degree by degree

Let `α : E ⟶ F` be a morphism of cochain complexes indexed by `ℤ` in a preadditive category,
and suppose `E` is concentrated in degrees `[a, b]`. This file constructs a null homotopy of
`α` out of the degreewise lifting problems that the source proof of Stacks 08C7 solves: for
each degree `p` in `[a, b]`, every map `E.X p ⟶ F.X p` killed by the differential of `F` must
factor through `F.d (p - 1) p`.

The induction runs *downwards* from `b`. Having a partial homotopy in degrees above `p`, the
map that remains to be factored in degree `p` is `γ = α.f p - E.d p (p + 1) ≫ h (p + 1)`, and
`γ ≫ F.d p (p + 1) = 0` follows from the homotopy identity one degree up together with
`d ≫ d = 0`. So `γ` is a lifting problem of the stated kind, and its solution is the next
value of the homotopy.

## Main results

* `AlgebraicGeometry.RingedSpace.epi_toCycles_of_isZero_homology`: vanishing of the `i`-th
  cohomology sheaf of a complex of `𝒪_X`-modules makes `ℱ^{i-1} ⟶ Z^i(ℱ)` an epimorphism.

## Implementation notes

The family carrying the homotopy is taken to be
`∀ p q : ℤ, q + 1 = p → (E.X p ⟶ F.X q)` rather than `∀ p : ℤ, E.X p ⟶ F.X (p - 1)`. The
second index is redundant, but keeping it — and keeping `CochainComplex.IsNullHomotopyAt`
universally quantified over it — means the identity can be used at `p + 1` without rewriting
`p + 1 - 1` to `p`, so no `eqToHom` or transport appears anywhere. Extending the family by
one degree is `Function.update`, which is already dependent.

The resulting homotopy is produced through
`CochainComplex.HomComplex.Cochain.equivHomotopy`, which identifies a homotopy from `α` to
`0` with a `(-1)`-cochain `z` satisfying `Cochain.ofHom α = δ (-1) 0 z`; the value of
`δ (-1) 0 z` in degree `p` is exactly the right-hand side of
`CochainComplex.IsNullHomotopyAt`.

## References

* [The Stacks Project, Lemma 20.46.5 (08C7)](https://stacks.math.columbia.edu/tag/08C7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive TopologicalSpace

universe v u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u, u}}

/-- If the `i`-th cohomology sheaf of a complex `ℱ` of `𝒪_X`-modules vanishes then
`ℱ^{i-1} ⟶ Z^i(ℱ)` is an epimorphism: the cohomology sheaf is its cokernel. -/
theorem epi_toCycles_of_isZero_homology {F : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ}
    {i j : ℤ} (hij : j + 1 = i) (hF : IsZero (F.homology i)) : Epi (F.toCycles j i) :=
  epi_of_isZero_cokernel' _
    (F.homologyIsCokernel (i := j) (j := i) (by simp only [CochainComplex.prev]; omega)) hF

end AlgebraicGeometry.RingedSpace

end
