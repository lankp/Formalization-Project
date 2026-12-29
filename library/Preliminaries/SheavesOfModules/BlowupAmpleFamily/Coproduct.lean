/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BlowupAmpleFamily/Coproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.Perfect.ResolutionProperty
public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.MorphismsOfSchemes.PullbackExtension.Basic
public import SchemeTheory.PropertiesOfSchemes.TensorSectionPower.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingOpen.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtensionNoAmple.Annihilator
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import SchemeTheory.PropertiesOfSchemes.TensorSectionProduct.Basic
public import SchemeTheory.Divisors.SectionPowerOpen
public import SchemeTheory.Divisors.InvertibleSheafGeneral
public import SchemeTheory.ConstructionsOfSchemes.CommonDegreeTwist.AffineSectionBasis
public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import Mathlib.Topology.Sets.OpenCover
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.ClosedCoverGlue.Sections
public import SchemeTheory.Divisors.LocallyPrincipalComplementAffine

/-!
# Ample families of invertible modules on a disjoint union

If schemes `A` and `B` carry ample families of invertible modules and `A ⨿ B` is reduced, then
`A ⨿ B` carries an ample family of invertible modules. This is the step of the proof of
[Stacks, Tag 0GTU] in which the source of the morphism is assembled as a disjoint union.

## The argument

Let `x` be a point of `A`. The ample family on `A` gives an invertible module `N` on `A` (a
tensor power of a member of the family) and a global section `s` of it whose nonvanishing locus
`V` is an affine open containing `x`. Glue `N` on `A` and the structure sheaf on `B` to an
invertible module `M` on `A ⨿ B`, together with the sections `s` and `0`; the nonvanishing locus
of the glued section `t` is then `V` on `A` and empty on `B`, so it is the image of `V`, an affine
open of `A ⨿ B` containing `x`. Points of `B` are treated symmetrically, and the family of all the
`M` so obtained, indexed by the points of `A ⨿ B`, is ample
(`DCAG.AmpleFamilyCartier.exists_isAmpleFamily_of_pointwise_affine_nonvanishing`), `A ⨿ B`
being quasi-compact.

## Implementation notes

The glueing is [Stacks, Tag 09NE] with prescribed sections,
`DCAG.ClosedCoverGlue.exists_invertible_with_sections_of_closed_cover_discrete_intersections`,
applied
to the closed cover of `A ⨿ B` by its two summands, whose pairwise intersections are empty. That
result is stated for a reduced scheme, which is why `A ⨿ B` is assumed reduced. The identification
of the nonvanishing locus of the glued section on each summand is [Stacks, Tag 0H78]
(`DCAG.NonvanishingPullback.preimage_nonvanishingLocus`) followed by invariance of the
nonvanishing locus under an isomorphism of modules (`DCAG.Ample.nonvanishingLocus_congr`).

The summands are indexed by `WalkingPair` through `CategoryTheory.Limits.pair`, so that
`summand A B .left` is `A` and `summandι A B .left` is `coprod.inl` by definition.

## References

* [Stacks Project, Tag 0FXR](https://stacks.math.columbia.edu/tag/0FXR)
* [Stacks Project, Tag 09NE](https://stacks.math.columbia.edu/tag/09NE)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 0GTU](https://stacks.math.columbia.edu/tag/0GTU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open RingedSpaceModuleAdjunction

universe u v w

namespace DCAG.BlowupAmpleFamily

section Coprod

variable (A B : Scheme.{u})

/-- The first inclusion of a binary coproduct of schemes is a closed immersion. -/
theorem isClosedImmersion_inl : IsClosedImmersion (coprod.inl : A ⟶ A ⨿ B) :=
  .of_isPreimmersion _ <| (isCompl_range_inl_inr A B).eq_compl ▸
    (IsOpenImmersion.isOpen_range (coprod.inr : B ⟶ A ⨿ B)).isClosed_compl

/-- The second inclusion of a binary coproduct of schemes is a closed immersion. -/
theorem isClosedImmersion_inr : IsClosedImmersion (coprod.inr : B ⟶ A ⨿ B) :=
  .of_isPreimmersion _ <| (isCompl_range_inl_inr A B).symm.eq_compl ▸
    (IsOpenImmersion.isOpen_range (coprod.inl : A ⟶ A ⨿ B)).isClosed_compl

/-- The summands of `A ⨿ B`, indexed by `WalkingPair`. -/
abbrev summand (j : WalkingPair) : Scheme.{u} := (pair A B).obj ⟨j⟩

/-- The inclusion of a summand of `A ⨿ B`. -/
abbrev summandι (j : WalkingPair) : summand A B j ⟶ A ⨿ B := colimit.ι (pair A B) ⟨j⟩

/-- The inclusion of a summand of `A ⨿ B` is a closed immersion. -/
instance isClosedImmersion_summandι (j : WalkingPair) : IsClosedImmersion (summandι A B j) := by
  cases j
  · exact isClosedImmersion_inl A B
  · exact isClosedImmersion_inr A B

end Coprod

end DCAG.BlowupAmpleFamily

end
