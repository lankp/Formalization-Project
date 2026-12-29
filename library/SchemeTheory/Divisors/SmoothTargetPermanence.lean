/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularImmersion/SmoothTargetPermanence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.ImmersionIntoSmooth
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Composition
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Defs
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Perfect
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.Implications
public import SchemeTheory.Divisors.SyntomicIntoSmooth
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.Divisors.Spaces.RegularImmersionComposition
public import SchemeTheory.Divisors.SmoothPermanence
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import SchemeTheory.MorphismsOfSchemes.Conormal.AffineSections
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.AffineIdentification
public import SchemeTheory.Divisors.ConormalAlgebra.ReesPullback
public import SchemeTheory.Divisors.NormalCone.Functoriality.AffineChartMap
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGraded
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelationSheaves
public import SchemeTheory.MorphismsOfSchemes.Conormal.IdealLift
public import SchemeTheory.MorphismsOfSchemes.PartTwo.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.IdealSheafComparison
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentExistence
public import SchemeTheory.Schemes.Smooth.TildeTransport
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import SchemeTheory.MorphismsOfSchemes.ConormalAffineCotangent.Sections
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.Divisors.Immersion
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import SchemeTheory.Divisors.Germ
public import SchemeTheory.Divisors.RingedSpace.IdealSheafGenerators
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Nakayama
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.Divisors.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeLocallySurjective
public import Preliminaries.CommutativeAlgebra.Nakayama
public import SchemeTheory.Divisors.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import SchemeTheory.Divisors.Independence
public import Preliminaries.MoreOnAlgebra.Concatenation.KoszulRegularAppend
public import Preliminaries.MoreOnAlgebra.Concatenation.KoszulRegularQuotient
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Concatenation.GeneratorIndependence
public import Preliminaries.MoreOnAlgebra.Regular
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Defs.Defs
public import SchemeTheory.Divisors.OpenIndependence
public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.MoreOnAlgebra.Localization

public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.RegularIsQuasiRegular
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.QuotientByPrefix
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.FlatBaseChangeAndLocalConverse
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.SpreadToStandardOpen

import Preliminaries.Tags.EgaSgaAttribute

/-!
# Regularity of an immersion into a scheme smooth over the base

Let `Y ⟶ X ⟶ S` with `X ⟶ S` smooth and both `Y ⟶ X` and `Y ⟶ S` immersions. Stacks tag 0693
asserts that Koszul-regularity, `H₁`-regularity and quasi-regularity of `Y ⟶ X` are inherited by
`Y ⟶ S`. Its proof is local on the source, which is what this file supplies: each of the three
conditions may be checked on an open neighbourhood of every point of the source.

## Main results

* `isKoszulRegularIdealSheaf_definingIdealOfHom`: for a *closed* immersion, Koszul-regularity may
  be read off the defining ideal sheaf on the target itself rather than on the coborder range,
  which is where `IsKoszulRegularImmersion` states it.  This is the form in which Stacks tag 067N
  consumes it.

## Implementation notes

An open immersion is an immersion between two schemes smooth over the target, hence regular by
Stacks tag 067U; so restricting the source along an open immersion preserves all three conditions
by Stacks tag 067Q, and Stacks tag 067S removes an open immersion from the target. Given these,
locality on the source follows from gluing along an open cover of the target (Stacks tag 063J):
for a closed immersion `j` and an open `U` of its source the open `X ∖ j(Y ∖ U)` of the target has
preimage inside `U`, and these opens together with the complement of the image cover the target.

Over an affine open `T` of the base on which the source is closed, the chart of Stacks tag 04II
is a Koszul-regular immersion into a relative affine space whose coordinates lift to `T`; those
lifts define a section of the affine space over `T`, retracted by the projection, through which
the chart factors. Stacks tag 068Z for a retracted immersion then descends Koszul-regularity,
respectively `H₁`-regularity, to the structure morphism over `T`.

A general immersion is reduced to a closed one by factoring through its coborder range. The
transfer back is not a composition of immersions — that would need the quasi-regular case of
Stacks tag 067Q in a shape it does not have — but the independence of the chosen open of Stacks
tag 063J: for a closed immersion the coborder range is everything, so the ambient reading of the
condition on it is the condition on the ambient space itself.

## References

* [Stacks Project, Definition 31.21.4 (Tag 063J)](https://stacks.math.columbia.edu/tag/063J)
* [Stacks Project, Lemma 31.21.6 (Tag 067Q)](https://stacks.math.columbia.edu/tag/067Q)
* [Stacks Project, Lemma 31.23.9 (Tag 067S)](https://stacks.math.columbia.edu/tag/067S)
* [Stacks Project, Lemma 31.23.12 (Tag 0693)](https://stacks.math.columbia.edu/tag/0693)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.RegularIdealSheaf

universe u

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

section SourceLocal

variable {Y X : Scheme.{u}}

/-- The coborder range of a closed immersion is the whole target. -/
private theorem mem_coborderRange_of_isClosedImmersion (g : Y ⟶ X) [IsClosedImmersion g]
    (x : X) : x ∈ g.coborderRange := by
  change x ∈ coborder (Set.range g.base)
  rw [g.isClosedEmbedding.isClosed_range.coborder_eq]
  exact Set.mem_univ x

/-- For a closed immersion the ambient defining ideal sheaf itself satisfies the Koszul-regularity
condition, since the coborder range imposes no constraint on the neighbourhoods. -/
theorem isKoszulRegularIdealSheaf_definingIdealOfHom (g : Y ⟶ X) [IsClosedImmersion g]
    (hg : IsKoszulRegularImmersion g) :
    IsKoszulRegularIdealSheaf X.toLocallyRingedSpace.toRingedSpace (definingIdealOfHom g) := by
  have h1 := (isKoszulRegularIdealSheaf_restrictSubmodule_iff g.coborderRange
      (definingIdealOfHom g)).mp
    ((isKoszulRegularImmersion_iff g _
      (restrictSubmodule_coborderRange_definingIdealOfHom g)).mp hg)
  intro x hx
  obtain ⟨U, hxU, -, r, f, hK, hG⟩ := h1 x (mem_coborderRange_of_isClosedImmersion g x) hx
  exact ⟨U, hxU, r, f, hK, hG⟩

end SourceLocal

end DCAG.AlgebraicGeometry.RegularIdealSheaf

end
