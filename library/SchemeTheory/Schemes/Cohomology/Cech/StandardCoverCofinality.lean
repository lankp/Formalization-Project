/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Cech/StandardCoverCofinality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Cech.StandardCoverVanishing

/-!
# Finite standard open coverings of an affine open are cofinal

Let `X` be a scheme and let `U` be an affine open of `X`. A *finite standard open covering* of
`U` is the family of ambient basic opens `X.basicOpen (g i)` attached to a finite family
`g : Fin n → Γ(X, U)` of sections whose basic opens cover `Spec Γ(X, U)`, that is, which
satisfies `PrimeSpectrum.IsStandardOpenCoverOfSpectrum`. These coverings are the ones
for which Čech cohomology of a quasi-coherent module vanishes, by
`DCAG.Cohomology.Cech.isZero_cechCohomology_of_isStandardOpenCover` (Tag 01X9).

This file proves the two combinatorial facts about that system of coverings which the
Čech-to-derived comparison of [Stacks, Tag 01EW] consumes when it is applied, as in
[Stacks, Tag 01XB], with basis the affine opens of `X` and covering system the finite standard
open coverings of affine opens:

* the opens occurring in the Čech complex of such a covering are again affine opens, so the
  system is closed under the finite intersections appearing in its Čech complexes
  (condition (1) of Tag 01EW), and
* every open covering of an affine open is refined by a finite standard open covering of it, so
  these coverings are cofinal among the open coverings of a basis open (condition (2) of
  Tag 01EW).

The second is the scheme-level form of [Stacks, Tag 01HS] part (2), which
`PrimeSpectrum.exists_finite_basicOpen_refinement` proves for a basic open of an affine
spectrum.

## Main results

* `DCAG.Cohomology.Cech.isAffineOpen_iInf_basicOpen`: a finite intersection of basic opens of
  sections over an affine open is an affine open.

## Implementation notes

The affine open `U` stays an open of the ambient scheme `X` and the members of a covering are the
ambient basic opens `X.basicOpen (g i)`, exactly as in `DCAG.Ch30.Sec2.Tag01X9`, so no
restriction comparison along `U ⟶ X` appears.

The refinement is produced by the source's argument: the affine opens form a basis, so each point
of `U` lies in an affine open contained in a member of the given covering; shrinking that
intersection to a basic open of `U` by `AlgebraicGeometry.exists_basicOpen_le_affine_inter` gives
a covering of `U` by basic opens each contained in a member of the given covering; and `U` is
quasi-compact, so finitely many of them suffice. The index type of the given covering is allowed
to live in its own universe.

The standard-covering condition is recorded in the ring-theoretic form of
[Stacks, Tag 01HT], a statement about `Spec Γ(X, U)`, and is obtained from the geometric covering
condition `⨆ j, X.basicOpen (g j) = U` through `AlgebraicGeometry.IsAffineOpen`'s
`iSup_basicOpen_eq_self_iff`; both forms are returned, since Tag 01X9 consumes the first and the
cofinality condition of Tag 01EW the second.

## References

* [Stacks Project, Tag 01HS](https://stacks.math.columbia.edu/tag/01HS)
* [Stacks Project, Tag 01HT](https://stacks.math.columbia.edu/tag/01HT)
* [Stacks Project, Tag 01X9](https://stacks.math.columbia.edu/tag/01X9)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open DCAG.CategoryTheory.CechComplex

universe v u

namespace DCAG.Cohomology.Cech

variable {X : Scheme.{u}}

/-- A finite intersection of basic opens of sections over an affine open `U` is an affine open:
it is the basic open of the product of those sections. -/
theorem isAffineOpen_iInf_basicOpen {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (g : Fin n → Γ(X, U)) {m : ℕ} (x : Fin (m + 1) → Fin n) :
    IsAffineOpen (⨅ k, X.basicOpen (g (x k))) := by
  rw [← basicOpen_tupleProd]
  exact hU.basicOpen _

end DCAG.Cohomology.Cech

end
