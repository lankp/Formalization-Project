/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/MeromorphicFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Embedded
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.RingTheory.Localization.Basic
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# The sheaf of meromorphic functions on an algebraic space

Let `F` be an algebraic space over a scheme `S`.  A section of the structure sheaf of `F` over
an étale chart `U` is *regular* when it is a regular section of the structure sheaf of the
scheme underlying `U`, in the sense of Stacks 01WY.  Regularity is preserved by restriction
along a morphism of charts — the underlying morphism of schemes is étale, hence flat — and the
regular sections over a chart are closed under multiplication and contain `1`, so they form a
multiplicative subpresheaf `𝒮_F` of the structure sheaf.

The *sheaf of meromorphic functions* `𝒦_F` is the sheafification of the presheaf of sectionwise
localizations `U ↦ 𝒮_F(U)⁻¹ 𝒪_F(U)`, and a *meromorphic function* on `F` is a global section
of `𝒦_F`.

On an *affine* étale chart the regular sections are exactly the nonzerodivisors in the ring of
sections; in general regularity over a chart coincides with regularity in the sheaf-theoretic
sense on the slice étale site over that chart.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleScheme` is the scheme underlying an étale chart.
* `AlgebraicGeometry.Space.IsRegularSection` is regularity of a section of `𝒪_F` over a chart,
  and `AlgebraicGeometry.Space.regularSections` collects the regular sections over a chart into
  a multiplicative subset, `AlgebraicGeometry.Space.regularSectionsSubpresheaf` into the
  multiplicative subpresheaf `𝒮_F` of the structure sheaf.
* `AlgebraicGeometry.Space.meromorphicFunctionSheaf` is `𝒦_F`,
  `AlgebraicGeometry.Space.toMeromorphicFunctionSheaf` the canonical map `𝒪_F ⟶ 𝒦_F`, and
  `AlgebraicGeometry.Space.MeromorphicFunction` the ring of meromorphic functions on `F`.
* `AlgebraicGeometry.Space.IsRegularSectionOnSlice` is regularity of a section over a chart `U`
  on the slice étale site over `U`, expressed as a monomorphism of presheaves of modules.

## Implementation notes

The ringed site carrying the construction is the library's
`AlgebraicGeometry.Space.smallEtaleRingedSite`, and the sheafified sectionwise localization is
`AlgebraicGeometry.RingedSite.MultiplicativeSubpresheaf.localizationPresheaf` of Stacks 0EMC,
so only the multiplicative subpresheaf of regular sections is built here.  Sheafification of
presheaves of commutative rings on the small étale site is available at the universe of the
schemes because the site is essentially small there
(`AlgebraicGeometry.Space.SmallEtale.instHasSheafify`); it is restated for the projections of
the ringed site, which instance search does not unfold.

Restriction of a regular section along a morphism of charts is reduced to the scheme-level
statement for a flat morphism, Stacks 02OU: the underlying morphism of schemes of a morphism of
étale charts is étale, hence flat.

The slice-site description is proved by comparing the two over the Zariski opens of the scheme
underlying the chart, every one of which is itself an étale chart over it
(`AlgebraicGeometry.Space.openChart`).  This is what makes the comparison hold for an arbitrary
chart, with affineness entering only through the scheme-level identification of regular global
sections with nonzerodivisors.

## References

* [Stacks Project, Tag 0EN3](https://stacks.math.columbia.edu/tag/0EN3)
* [Stacks Project, Tag 0EN4](https://stacks.math.columbia.edu/tag/0EN4)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The scheme underlying a small étale chart of `F`. -/
abbrev smallEtaleScheme (U : SmallEtale B S hS F) : Scheme.{u} :=
  (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj U)

/-! ### The sheaf of meromorphic functions -/

/-- Presheaves of commutative rings on the small étale ringed site of `F` admit sheafification,
in the form in which the sheafified localization of Stacks 0EMC consumes it.

The content is `AlgebraicGeometry.Space.SmallEtale.instHasSheafify`; this restates it for the
topology projection of `AlgebraicGeometry.Space.smallEtaleRingedSite`, which instance search
does not unfold. `AlgebraicGeometry.Space.smallEtaleRingedSite_hasWeakSheafify_addCommGrpCat` is
the same restatement for presheaves of abelian groups. -/
instance smallEtaleRingedSite_hasWeakSheafify_commRingCat (hF : IsAlgebraicSpace B S hS F) :
    HasWeakSheafify (smallEtaleRingedSite B S hS F hF).J CommRingCat.{u} := by
  change HasWeakSheafify (SmallEtale.topology B S hS F) CommRingCat.{u}
  infer_instance

end Space

end AlgebraicGeometry

end
