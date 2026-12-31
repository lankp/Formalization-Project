/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Thickenings/ConormalRankBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Varieties.ComponentDegrees.Rank
public import SchemeTheory.MorphismsOfSchemes.FiberRank.ConstantRank
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.KernelConstantRank
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.AffineIdentification
public import SchemeTheory.Divisors.ConormalAlgebra.ReesPullback
public import SchemeTheory.Divisors.NormalCone.Functoriality.AffineChartMap
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGraded
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelationSheaves
public import SchemeTheory.MorphismsOfSchemes.Conormal.IdealLift
public import SchemeTheory.MorphismsOfSchemes.Conormal.AffineSections
public import SchemeTheory.MorphismsOfSchemes.PartTwo.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.IdealSheafComparison
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Unramified.Basic
public import SchemeTheory.MorphismsOfSchemes.Smooth.ThickeningRestriction
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import SchemeTheory.ConstructionsOfSchemes.Conormal.Charts
public import Preliminaries.SheavesOnSpaces.Basis.ModuleHomOnBasis
public import SchemeTheory.Divisors.ConormalAlgebra.GradedPullback
public import SchemeTheory.Divisors.NormalSheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The rank of the conormal sheaf is detected by a flat base change

Let `h : Z ⟶ S` be a formally unramified morphism of schemes whose conormal sheaf `𝒞_{Z/S}` is
finite locally free. Suppose that every point of `Z` is in the image of the source leg of some
cartesian square
```
Z' --h'--→ S'
|          |
α          β
↓          ↓
Z ---h---→ S
```
with `β` flat and with `𝒞_{Z'/S'}` finite locally free *of rank `n`*. Then `𝒞_{Z/S}` is finite
locally free of rank `n`.

The two ingredients are flat base change for the conormal sheaf — the conormal sheaf of `h'` is
the pullback along `α` of the conormal sheaf of `h`, which is the conormal-sheaf conclusion of
[Stacks Project, Tag 04F9] — and the fact that the rank of a finite locally free sheaf is
detected at a single point of a nonempty scheme.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_pullback_obj`: the pullback of a
  finite locally free sheaf of rank `r` along an arbitrary morphism of schemes is finite locally
  free of rank `r`.

## Implementation notes

The conormal sheaf of [Stacks Project, Tag 04F4] is `DCAG.Thickenings.universalConormalSheaf`,
built from the conormal sheaf of an *immersion*; the morphism of conormal sheaves induced by a
commutative square is therefore taken in the matching spelling
`DCAG.Thickenings.universalImmersionConormalSheafMap`, whose invertibility under a flat base
change is `DCAG.Thickenings.isIso_immersionConormalSheafMap_of_isPullback_of_flat`.

No flatness is used for the comparison of ranks: once the conormal sheaf of `h'` is identified
with a pullback of the conormal sheaf of `h`, the rank of the pullback is the rank of the
original for *any* morphism, and the two candidate ranks are compared at the chosen point `z'`
of the nonempty open `α ⁻¹ᵁ V`.

## References

* [Stacks Project, Tag 04F4](https://stacks.math.columbia.edu/tag/04F4)
* [Stacks Project, Tag 04F9](https://stacks.math.columbia.edu/tag/04F9)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **The pullback of a finite locally free sheaf of rank `r` is finite locally free of rank
`r`.** No hypothesis on the morphism is needed: a pullback functor is additive and sends the
structure sheaf to the structure sheaf, so it sends a free sheaf of rank `r` to a free sheaf of
rank `r`.

This is `DCAG.AlgebraicGeometry.ComponentDegrees.rankPullbackData` for the structure-sheaf
morphism of a morphism of schemes. -/
theorem Scheme.Modules.isFiniteLocallyFreeOfRank_pullback_obj {X Y : Scheme.{u}} (g : X ⟶ Y)
    (M : Y.Modules) (r : ℕ)
    (h : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} ((Scheme.Modules.pullback g).obj M) r :=
  have : (_root_.SheafOfModules.pushforward.{u} g.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).isRightAdjoint
  DCAG.AlgebraicGeometry.ComponentDegrees.rankPullbackData g.base g.toRingCatSheafHom M r h

end AlgebraicGeometry

end
