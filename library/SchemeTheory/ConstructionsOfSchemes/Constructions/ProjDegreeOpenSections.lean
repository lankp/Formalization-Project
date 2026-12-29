/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjDegreeOpenSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOpen
public import SchemeTheory.ConstructionsOfSchemes.GoodOpenClose.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.NonvanishingLocus
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Comparison
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.VeroneseGrading

/-!
# The twist form of the graded ring map `ψ^d : S^(d) ⟶ Γ_*(U_d, 𝒪_{U_d}(d))`

Let `S = ⨁_{k ≥ 0} 𝒮 k` be a graded ring, `X = Proj 𝒮`, and `d ≥ 1`. On the degree `d` open
`U_d = ⋃_{f ∈ 𝒮 d} D₊(f)` the sections of the twists `𝒪(k)` form a graded ring under pointwise
multiplication of local fractions, and its `d`-th Veronese part

  `⨁_{n ≥ 0} Γ(U_d, 𝒪_{U_d}(nd))`

receives the `d`-th Veronese subring `S^(d) = ⨁_{n ≥ 0} 𝒮 (nd)` by restricting to `U_d` the
graded ring map `S ⟶ ⨁_k Γ(X, 𝒪_X(k))` on global sections: a homogeneous element of degree `nd`
gives a global section of `𝒪_X(nd)`, which restricts to a section over `U_d`. That restriction is
the twist form of the map `ψ^d`. Stacks Equation 01N6 has as target the graded ring
`Γ_*(U_d, 𝒪_{U_d}(d)) = ⨁_{n ≥ 0} Γ(U_d, 𝒪_{U_d}(d)^{⊗ n})` of [Stacks, Tag 01CV]; that map is
`DCAG.AlgebraicGeometry.ProjDegreeOpenPsiTensor.psiTensor`.

The `d`-th twist is invertible on `U_d`, with no quasi-compactness hypothesis: `U_d` is contained
in the locus where the ratios of homogeneous elements whose degrees differ by `d` trivialize every
`d`-divisible twist, so `U_d` is a good open in the sense of the invertible locus of `Proj`. That
is why the `n`-th graded piece above, the sections of `𝒪_{U_d}(nd)`, is the group of sections of
the `n`-th tensor power of the one invertible sheaf `𝒪_{U_d}(d)`, and the displayed graded ring is
the graded section ring of an invertible sheaf; see the implementation notes.

## Main results

* `DCAG.AlgebraicGeometry.ProjDegreeOpenSections.degreeOpen_le_ratioLocus` and
  `isGoodOpen_degreeOpen` — the degree `d` open is a good open for `d`, so every `d`-divisible
  twist is invertible on it.

## Implementation notes

The target is the honest direct sum of the section groups `Γ(Y, 𝒪(nd))`, graded by `n`, rather
than the direct sum of the section groups of the tensor powers of `𝒪_{U_d}(d)`. The two agree,
because `𝒪_{U_d}(d)` is invertible and the multiplication maps `𝒪(nd) ⊗ 𝒪(md) ⟶ 𝒪((n+m)d)`
restrict to isomorphisms on `U_d` — both clauses of `isGoodOpen_degreeOpen`. Phrasing the target
by the twists themselves keeps `ψ^d` a construction rather than a choice.

A coherent family of isomorphisms `𝒪_{U_d}(d)^{⊗ n} ≅ 𝒪_{U_d}(nd)`, built from the canonical
multiplication isomorphisms rather than chosen degree by degree, is
`DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen.theta`, with `thetaNat` the same family
at the Veronese indexing.

The product is the pointwise product of local fractions,
`DCAG.ProjTwistMultiplication.twistSectionsMul`, which is defined over an arbitrary open and
in arbitrary integer degrees.

Every graded-monoid law is proved first, as an equation between sections of a single twist with
the degree moved by `cast`, and the graded ring structure is then a list of references to those
theorems; `veroneseCast_apply` says the transport is invisible pointwise. This is the discipline
of `StacksFrontier/AlgebraicGeometry/ProjTwistSectionRing/GradedRing.lean`, for the same reason: a
law stated as the heterogeneous equality of `GradedMonoid` cannot be proved pointwise without
first eliminating the degree equality.

`veroneseGradedRing` is a `def`, not an instance: the family it grades is a section group of a
sheaf on `Proj`, and registering a graded ring structure on it globally would stand in the way of
instance search for every such section group. Statements that need it open with a `letI`, which
has to be `letI` and not `let` so that the statement is literally the quantified equation.

`DCAG.Veronese.veroneseGradingGradedRing` is likewise a `def` and takes the positivity of `d`
explicitly, so `psi` takes `0 < d` as an argument: the decomposition of the Veronese subring into
the pieces `𝒮 (nd)` is what makes a ring map out of it, and that decomposition needs `n ↦ nd`
injective.

## References

* [Stacks Project, Tag 01N6](https://stacks.math.columbia.edu/tag/01N6)
* [Stacks Project, Tag 01N5](https://stacks.math.columbia.edu/tag/01N5)
* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01MV](https://stacks.math.columbia.edu/tag/01MV)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.Veronese
open scoped DirectSum

namespace DCAG.AlgebraicGeometry.ProjDegreeOpenSections

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-! ### The degree `d` open is a good open -/

/-- The degree `d` open lies in the locus where the ratio of two homogeneous elements whose
degrees differ by `d` trivializes the `d`-divisible twists: a homogeneous `f` of degree `d`
contributes the pair `(f, 1)`. -/
public theorem degreeOpen_le_ratioLocus (d : ℕ) :
    Proj.degreeOpen 𝒮 d ≤ ProjShared.ratioLocus 𝒮 d :=
  iSup_le fun f => ProjShared.basicOpen_le_ratioLocus 𝒮 dvd_rfl f.2

/-- **The degree `d` open is a good open for `d`**: every twist `𝒪(dn)` restricts to an
invertible module on it and every multiplication map between those twists restricts to an
isomorphism. No quasi-compactness is needed. -/
public theorem isGoodOpen_degreeOpen (d : ℕ) : IsGoodOpen 𝒮 d (Proj.degreeOpen 𝒮 d) :=
  GoodOpenClose.isGoodOpen_of_le_ratioLocus 𝒮 d (degreeOpen_le_ratioLocus 𝒮 d)

end DCAG.AlgebraicGeometry.ProjDegreeOpenSections

end
