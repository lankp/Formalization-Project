/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineSheafCondition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.Categories.FibredOneMorphism
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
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
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Stacks.Sites.Stack.InheritedSite
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Logic.Small.Basic
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
public import Mathlib.AlgebraicGeometry.Limits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import SchemeTheory.Descent.BaseSites
public import SchemeTheory.Descent.BigSiteColimits.AffineQuasiCompact
public import Mathlib.CategoryTheory.Sites.Precoverage.Generates
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# One covering family per covering sieve is enough at the distinguished objects

A presheaf on a site satisfies the sheaf condition for *every* covering sieve of a distinguished
object as soon as it satisfies it for *one* covering family contained in each such sieve, provided
the distinguished objects carry a covering family of every object for which the presheaf is
separated.  Separatedness is the only part of the condition that has to be known away from the
distinguished objects, and it is strictly weaker than the sheaf condition.

The reduction has two halves, which are independent of each other and are stated separately.
Separatedness for an arbitrary covering sieve of an arbitrary object follows from separatedness
for the covering sieves of the distinguished objects, because two sections over an object agree
as soon as they agree over the members of a family of distinguished objects, and over a
distinguished object they amalgamate one family for a covering sieve.  Given that, the sheaf
condition for a covering sieve follows from the sheaf condition for a covering family contained
in it: an amalgamation over the family is one over the whole sieve because the two agree after
restriction along the arrows of the pulled-back family, which is a covering sieve, and
separatedness applies there.

For a slice of the associated fppf site of a category fibred in groupoids this turns the affine
hypothesis of `AlgebraicGeometry.FibredSite.isSheaf_over_of_isSheafFor_affine_of_exists_isSheafFor`
— the sheaf condition for every covering sieve of every affine object — into the sheaf condition
for one covering family of affine objects inside each such sieve, which is the form in which a
covering of an affine object is verified: a covering sieve of an affine object contains a finite
covering family of affine objects
(`AlgebraicGeometry.FibredSite.exists_finite_affine_ofArrows_le_over`), a finite family of affine
objects has an affine disjoint union
(`AlgebraicGeometry.FibredSite.nonempty_finiteDisjointUnion`), and the sheaf condition for a
covering by a single affine object is the one the Amitsur complex computes.  The hypothesis at the
non-affine objects is unchanged, and by
`CategoryTheory.Presheaf.not_isSheaf_of_isSheafFor_objects_eqFalse` it cannot be dropped.

## Main results

* `CategoryTheory.Presieve.IsSeparatedFor.of_le`: separatedness passes to a larger presieve.
* `CategoryTheory.Presheaf.isSeparatedFor_of_exists_isSeparatedFor_le`: **separatedness for a
  covering sieve follows from separatedness for one family of arrows of it.**

## Implementation notes

The family of distinguished objects over each object is not asked to be covering in
`CategoryTheory.Presheaf.isSeparatedFor_of_isSeparatedFor_objects`: separatedness of the presheaf
for it already forces two sections which agree over its members to be equal, and the covering
sieves that enter the argument are the pullbacks of the given one along the members, which cover
by stability under pullback.  In the geometric application the family is covering anyway.

The index universe of the families is free in the site-level statements and is the universe of
the chosen covering families of the fppf site in the geometric ones, which is where the family of
affine objects over a non-affine object comes from.  A family indexed by a finite type is used
there at `ULift` of its index type, exactly as in
`AlgebraicGeometry.FibredSite.nonempty_finiteDisjointUnion`.

Both halves of the reduction are about a presheaf of types; the statements for a presheaf with
values in an arbitrary category are obtained by testing against each object of the target, which
is what the sheaf condition for such a presheaf means, and so no separate proof is needed.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 022H](https://stacks.math.columbia.edu/tag/022H)
* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
* [Stacks Project, Tag 06WY](https://stacks.math.columbia.edu/tag/06WY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w' w v₂ u₂ v u

namespace CategoryTheory.Presieve

variable {C : Type u} [Category.{v} C] {X : C} {P : Cᵒᵖ ⥤ Type w}

/-- **Separatedness passes to a larger presieve.**  Two amalgamations of a family for the larger
presieve are amalgamations of its restriction to the smaller one. -/
theorem IsSeparatedFor.of_le {R R' : Presieve X} (hR : IsSeparatedFor P R) (hle : R ≤ R') :
    IsSeparatedFor P R' := fun y t₁ t₂ ht₁ ht₂ =>
  hR (y.restrict hle) t₁ t₂ (isAmalgamation_restrict hle y t₁ ht₁)
    (isAmalgamation_restrict hle y t₂ ht₂)

end CategoryTheory.Presieve

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ Type w)

/-- **Separatedness for a covering sieve follows from separatedness for one family of arrows of
it.**  The arrows of the family belong to the sieve, so the presieve they form is contained in it
and `CategoryTheory.Presieve.IsSeparatedFor.of_le` applies; nothing about the topology is used. -/
@[sga "3 IV 6.2.3" "partial"]
theorem isSeparatedFor_of_exists_isSeparatedFor_le {X : C} (T : Sieve X) {I : Type w'}
    {Y : I → C} (g : ∀ i, Y i ⟶ X) (hgT : ∀ i, T (g i))
    (hg : Presieve.IsSeparatedFor P (Presieve.ofArrows Y g)) :
    Presieve.IsSeparatedFor P (T : Presieve X) :=
  hg.of_le (by rintro Z f ⟨i⟩; exact hgT i)

end CategoryTheory.Presheaf

end
