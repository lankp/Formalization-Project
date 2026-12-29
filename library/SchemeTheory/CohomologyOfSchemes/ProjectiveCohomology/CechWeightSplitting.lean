/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/CechWeightSplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.InjectiveVanishing
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.ModelComparison
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveCohomology.WeightSplittingNaturality
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Čech complex of a twist on projective space, in terms of the localizations

Let `R` be a commutative ring. The proof of [Stacks, Tag 01XT] computes the cohomology of a
twist `𝒪(d)` on `Proj R[T₀, …, Tₙ]` from the Čech complex of the `n + 1` standard coordinate
charts. Three files built the pieces of that complex:

* `library/SchemeTheory/CohomologyOfSchemes/ProjectiveCohomology/TwistWeights.lean` identified the
  sections of `𝒪(d)` over an intersection of standard charts with the degree-`d` part of a
  localization of the polynomial ring, and gave its Laurent monomial basis;
* `StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/WeightSplitting.lean` split that
  degree-`d` part along the `ℤ^{n+1}`-valued Laurent weight, and built the localization map
  `DCAG.ProjectiveCohomology.chartTransition` between two of them, weight by weight;
* `library/SchemeTheory/ConstructionsOfSchemes/ProjectiveCohomology/WeightSplittingNaturality.lean`
  proved that the restriction maps of `𝒪(d)` between standard opens *are* those localization
  maps.

What was still missing is the crossing from those three to
`DCAG.Cohomology.CechSheaf.cechComplex` itself — the complex whose homology
`DCAG.ProjectiveCohomology.projModelRightDerivedCechIso` identifies with the cohomology of
`𝒪(d)`. That complex is Mathlib's `CategoryTheory.cechComplexFunctor` applied to the sections
presheaf over the *slice category* `Over ⊤`, valued in modules over the ring of global
sections. This file supplies the crossing, and with it the splitting of the Čech complex.

**The terms.** `DCAG.ProjectiveCohomology.cechTwistTermEquiv` identifies the degree-`p` term
with the product, over the tuples `x` of `p + 1` coordinate indices, of the degree-`d` parts
`DCAG.ProjectiveCohomology.twistWeightSpan` of the localizations. Nothing has to be
constructed for the slice and change-of-scalars layers: the underlying abelian group of
`DCAG.Cohomology.CechSheaf.sectionsPresheaf ⊤ 𝒪(d)` at an object of the slice is the group of
sections of `𝒪(d)` over the underlying open, and the presheaf restriction of the former is the
sheaf restriction of the latter, both by `rfl`. The only comparison is the equality of opens
`DCAG.ProjectiveCohomology.interCoverObject_left_eq`, and it is consumed as an inequality in
each direction through `DCAG.Cohomology.Basis.res`, so no `eqToHom` appears anywhere below.

**The differential.** `DCAG.ProjectiveCohomology.cechTwistComp_cechTwistD` reads the Čech
differential through that identification: at each tuple it is the alternating sum, over the
faces of the tuple, of `DCAG.ProjectiveCohomology.chartTransitionWeight`, the localization
map restricted to the degree-`d` parts. Since those maps are weight-diagonal, the Čech
differential is weight-diagonal:
`DCAG.ProjectiveCohomology.cechTwistComp_cechTwistD_mem_twistChartWeight`.

## Main definitions

* `DCAG.ProjectiveCohomology.chartIndices`: the tuple of coordinate indices a Čech index
  selects.

## Implementation notes

**No attribute for tag 01XT is attached, and the omission is deliberate**, for the same reason
as in `TwistWeights.lean`, `WeightSplitting.lean` and `WeightSplittingNaturality.lean`: that tag
is a statement about the cohomology groups `H^q(ℙⁿ_R, 𝒪(d))`, and nothing here computes a
homology group. What is proved is that the complex which computes them is, term by term and map
by map, built from the localizations of the polynomial ring, and that it splits along the
Laurent weight. The attribute token is deliberately not spelled out in this comment: a
comment-blind attribute grep reads a spelled token as coverage.

**Why the proofs are in term mode.** Every statement below that mentions a Čech term crosses
the seam between `AlgebraicGeometry.ProjectiveSpectrum.Proj.structureSheaf`, which is a
`TopCat.Sheaf`, and the `CategoryTheory.Sheaf` over `TopologicalSpace.Opens.grothendieckTopology`
that `DCAG.Cohomology.CechSheaf.cechComplex` is stated over. The two are definitionally equal
but not at the `implicit` transparency level that `rw` checks its motive against, so `rw` on
such a goal fails, either as a deterministic `isDefEq` timeout at 200000 heartbeats or as an
outright refusal naming that seam. `Eq.trans`, `congrArg` and `Subtype.ext` form
no motive and go through every time; `res_sum`, `res_zsmul` and `res_res` are therefore applied
as terms rather than rewritten with. No heartbeat option is raised anywhere in this file.

**What the element layer is reused from.** The components and the differential are taken from
`library/Preliminaries/CohomologyOfSheaves/CechOfSheavesOfModules/InjectiveVanishing.lean` —
`rawcomp`, `mcomp`, `mmk`, `md`, `rawcomp_md`, `mcomp_mmk`, `mcech_ext` and
`inter_coverObject_left` — rather than rebuilt. That layer was
written for the Čech acyclicity of an injective sheaf of modules, and it is model-free: nothing
in it mentions projective space.
`library/SchemeTheory/CohomologyOfSchemes/Cech/StandardCoverVanishing.lean` is the same crossing
at
an affine cover, done with an isomorphism of terms instead of elementwise; the elementwise route is
taken here because the weight splitting of `WeightSplitting.lean` is a statement about elements
of the localizations.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
* [Stacks Project, Tag 01EP](https://stacks.math.columbia.edu/tag/01EP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj CategoryTheory
open CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.CategoryTheory.CechComplex
open DCAG.Cohomology.CechSheaf
open DCAG.Cohomology.Basis (res res_id res_res res_zero res_sum res_zsmul)
open DCAG.PartialLaurent

universe u

namespace DCAG.ProjectiveCohomology

attribute [local instance] MvPolynomial.gradedAlgebra

section CechTwist

variable (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)

/-- The tuple of coordinate indices a Čech index of the standard cover selects. -/
abbrev chartIndices {n p : ℕ} (x : Fin (p + 1) → ULift.{u} (Fin (n + 1))) :
    Fin (p + 1) → Fin (n + 1) := fun j => (x j).down

end CechTwist

end DCAG.ProjectiveCohomology

end
