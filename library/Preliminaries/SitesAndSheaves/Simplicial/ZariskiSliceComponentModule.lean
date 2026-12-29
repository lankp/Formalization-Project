/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Simplicial/ZariskiSliceComponentModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import SchemeTheory.Descent.AssociatedModule.OpenRestriction
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Scheme
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.AffineOpenHom
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.ZariskiSite
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.Topology.Category.TopCat.Opens
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModules
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackGlobalPresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction
public import Preliminaries.ModulesOnSites.LocallyRingedSites.MorphismsGeneral
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Preliminaries.SitesAndSheaves.CoverLifting
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentDenseSubsite
public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceTransport
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleEquiUniverseModel
public import SchemeTheory.Descent.RingUniverseLift
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentLocality
public import Preliminaries.Topology.Simplicial.SliceSite
public import Preliminaries.SitesAndSheaves.SlicePost.Pushforward

/-!
# The component functors on a slice of the total Zariski site

Let `X` be a simplicial scheme and `(a, W)` an object of its total Zariski site. An object of the
slice at `(a, W)` is an object `(b, V)` of the total site together with an arrow into `(a, W)`,
that is: a simplex map `φ : b ⟶ a` together with an open `V` of `X_b` contained in `(X φ)⁻¹W`.
The slice therefore has one component site for every simplex map `φ : b ⟶ a`, namely the slice of
the open-set site of `X_b` at `(X φ)⁻¹W`, and the degree-`a` component is the one at `φ = 𝟙`.

This file constructs the restriction functors to those components and records their properties:
the one at `φ = 𝟙` is the localization at `W` of the degree-`a` component functor
`AlgebraicGeometry.SimplicialScheme.componentModule`, they preserve colimits, and the family of
all of them is jointly conservative.

## Implementation notes

The component inclusion of the slice is `Over.post` of the level inclusion followed by `Over.map`
of the arrow over `φ`, and all the facts about it are Mathlib's or the development's facts about
those two: `DCAG.Topology.Simplicial.levelFunctor_overPost_isContinuous` and Mathlib's
instances for continuity and cocontinuity, and
`DCAG.SheafOfModules.pushforward_preservesColimits` for the colimits.

The structure map is "just the restriction of the structure map", as in Stacks 04J0; it is
`SheafOfModules.overComparison` of the identification `componentStructureHom` of the degree-`a`
component of `𝒪_X` with the structure sheaf of `X_a`. Its target typechecks with no comparison
map inserted because clause (d) of Stacks 03CF
(`CategoryTheory.sheafPushforwardContinuous_overPost_eq`) is a strict equality of functors: the
restriction to the slice of the direct image of `𝒪_X` along the level inclusion *is* the direct
image along `Over.post` of the restriction of `𝒪_X`. That strictness is also what makes the two
comparisons of a component of a slice with a slice of a component the identity.

Two spellings of a site are in play throughout and both are needed. The site of a simplicial
degree is `Opens ((zariskiSpace X).obj a)` through the underlying simplicial space, which is what
the inclusion of the degree is a functor out of and what its continuity is stated for, and
`Opens ↥(X.obj a)` through the scheme, which is what the structure sheaf
`(X.obj a).ringCatSheaf` and all of `AlgebraicGeometry.Scheme.Modules` live on. The two are
definitionally equal but not syntactically, and instance synthesis runs at a transparency that
unfolds neither `Scheme.forgetToTop` nor a plain `def`, so an instance stated in one spelling is
never found for a goal in the other. Everything here is therefore stated through the scheme, and
the two facts about the level inclusion that are stated through the simplicial space —
cocontinuity and that `componentStructureHom` is invertible — are repeated in that spelling.

The same friction for the slice of the *total* site is removed at the source rather than worked
around: `AlgebraicGeometry.SimplicialScheme.zariskiRingedTopos` is now reducible, so that the
topology carried by `𝒪_X` restricted to a slice, which is spelled through its projections, is
seen by instance search as the `zariskiTopology X` that `ZariskiSliceSheafify` and
`DCAG.Topology.Simplicial.levelFunctor_overPost_isContinuous` speak about. Without that, a
category of sheaves of modules on a slice has no `Category` instance that search can find, and
nothing in this file can even be stated.

One elaboration order has to be forced by hand: in `SheafOfModules.{u} R` the instance argument
for the category of the site comes before `R`, so with the site left implicit it is searched
before `R` fixes it and the search fails. A category of sheaves of modules on a slice is
therefore written `@SheafOfModules.{u} (Over _) _ _ R`.

## References

* [Stacks Project, Tag 03CF](https://stacks.math.columbia.edu/tag/03CF)
* [Stacks Project, Tag 04J0](https://stacks.math.columbia.edu/tag/04J0)
* [Stacks Project, Tag 09VL](https://stacks.math.columbia.edu/tag/09VL)
* [Stacks Project, Tag 0D7M](https://stacks.math.columbia.edu/tag/0D7M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Sheaves.RingedToposModules

universe u

namespace AlgebraicGeometry.SimplicialScheme

variable (X : SimplicialObject Scheme.{u}) (a : SimplexCategoryᵒᵖ)
  (W : Opens ↥(X.obj a))

/-- Every slice of the open-set site of a scheme is essentially small in the universe of the
scheme. -/
public instance essentiallySmall_over_opens (S : Scheme.{u}) (V : Opens S) :
    EssentiallySmall.{u} (Over V) :=
  essentiallySmall_of_small_of_locallySmall (Over V)

/-- Abelian sheafification exists on every slice of the open-set site of a scheme. -/
public instance opensOver_hasSheafify (S : Scheme.{u}) (V : Opens S) :
    HasSheafify ((Opens.grothendieckTopology ↥S).over V) AddCommGrpCat.{u} := by
  let : CategoryTheory.Limits.PreservesLimits (forget AddCommGrpCat.{u}) :=
    AddCommGrpCat.forget_preservesLimits
  exact hasSheafifyEssentiallySmallSite ((Opens.grothendieckTopology ↥S).over V)
    AddCommGrpCat.{u}

/-- Abelian sheafification on a slice of the open-set site of a scheme inverts exactly the
locally bijective morphisms. -/
public instance opensOver_wEqualsLocallyBijective (S : Scheme.{u}) (V : Opens S) :
    ((Opens.grothendieckTopology ↥S).over V).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  let : CategoryTheory.Limits.PreservesLimits (forget AddCommGrpCat.{u}) :=
    AddCommGrpCat.forget_preservesLimits
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall
    (A := AddCommGrpCat.{u}) ((Opens.grothendieckTopology ↥S).over V)

end AlgebraicGeometry.SimplicialScheme

end
