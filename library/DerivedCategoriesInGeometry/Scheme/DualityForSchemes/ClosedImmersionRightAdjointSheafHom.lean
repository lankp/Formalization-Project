/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ClosedImmersionRightAdjointSheafHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerived
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportQuasicoherent
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.ClosedQuotient
import Preliminaries.Tags.StacksAttribute

/-!
# The right adjoint of pushforward for a closed immersion is derived sheaf Hom

Let `i : Z ⟶ W` be a pseudo-coherent closed immersion of schemes and let `a` be a right adjoint
of `Ri_* : D_QCoh(𝒪_Z) ⥤ D_QCoh(𝒪_W)`. Then on bounded-below complexes `a` is derived sheaf Hom
out of the structure sheaf of the closed subscheme, `a(K) = R𝓗om_{𝒪_W}(𝒪_Z, K)`.

## Implementation notes

The proof is uniqueness of adjoints. Derived sheaf Hom with exact support is a right adjoint of
`Ri_*` on *all* module sheaves ([Stacks, Tag 0A76]), and it carries `D⁺_QCoh(𝒪_W)` into
`D⁺_QCoh(𝒪_Z)` ([Stacks, Tag 0A78] part (1), which needs the pseudo-coherence of `i`, and whose
boundedness half is [Stacks, Tag 0A9I]). So for `K` in `D⁺_QCoh(𝒪_W)` both `a(K)` and
`R𝓗om(𝒪_Z, K)` represent the same functor on `D_QCoh(𝒪_Z)`, and the canonical comparison map
between them — the mate of the counit of `a`, written here as `rightAdjointToDerivedSheafHom` —
is invertible by Yoneda.

The two models of `Ri_*` are identified first: the adjunction of [Stacks, Tag 0A76] uses the
functor induced on derived categories by the exact functor `i_*`, while `D_QCoh` is cut out of
the total right derived functor; `DCAG.ClosedImmersion.mapDerivedCategoryIsoTotalRightDerived`
([Stacks, Tag 0E2K]) is the comparison.

Part (1) of [Stacks, Tag 0A78] is used in the form
`AlgebraicGeometry.Scheme.derivedSheafHomExactSupport_mem_derivedCategoryBPlus`, which rests on
part (1) of [Stacks, Tag 0A6H] for an arbitrary scheme,
`AlgebraicGeometry.derivedCategoryB_derivedSheafHom_of_isPseudoCoherent`.

The quasi-compactness and quasi-separatedness that [Stacks, Tag 0A9X] asks of `W` are used in
the source only to produce `a`; since `a` and its adjunction are arguments here, they are not
hypotheses of `isDerivedSheafHomRightAdjoint_of_pseudoCoherent`.

## References

* [Stacks Project, Tag 0A9X](https://stacks.math.columbia.edu/tag/0A9X)
* [Stacks Project, Tag 0A76](https://stacks.math.columbia.edu/tag/0A76)
* [Stacks Project, Tag 0A78](https://stacks.math.columbia.edu/tag/0A78)
* [Stacks Project, Tag 0A9I](https://stacks.math.columbia.edu/tag/0A9I)
* [Stacks Project, Tag 0E2K](https://stacks.math.columbia.edu/tag/0E2K)
* [Stacks Project, Tag 0684](https://stacks.math.columbia.edu/tag/0684)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory RingedSpaceModuleAdjunction

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace DCAG.Duality

variable {Z W : Scheme.{u}} (i : Z ⟶ W) [IsClosedImmersion i]

/-- A closed immersion of schemes, read as a closed quotient morphism of ringed spaces: the form
in which the adjunctions of [Stacks, Tag 0A75] and [Stacks, Tag 0A76], sheaf Hom with exact
support and its right derived functor are stated.

No derived category enters this abbreviation, so it is the same morphism of ringed spaces at
every choice of `CategoryTheory.HasDerivedCategory`; it is therefore shared by the standard-model
statements here and by the locally small ones of
`Scheme/DualityForSchemes/ClosedImmersionTwistedInverseImageLocallySmall.lean` and
`Scheme/DualityForSchemes/ClosedImmersionRightAdjointSheafHomLocallySmall.lean`,
whose `DCAG.Duality.LocallySmall` namespace resolves the bare name `closedQuotient` to this
declaration. -/
abbrev closedQuotient : ClosedQuotientMorphismOfRingedSpaces.{u} :=
  DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i

end DCAG.Duality

end
