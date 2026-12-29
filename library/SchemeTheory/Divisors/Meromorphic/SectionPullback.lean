/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/SectionPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.Meromorphic.MeromorphicSections
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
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
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# Pullback of meromorphic sections

Let `f : X ⟶ Y` be a morphism of locally ringed spaces for which pullbacks of meromorphic
functions are defined, and let `F` be a sheaf of `𝒪_Y`-modules. Pulling back a numerator and
a denominator separately carries a meromorphic section of `F` to a meromorphic section of
`f^* F`; equivalently, the sheaf `𝒦_Y(F)` of meromorphic sections of `F` maps canonically to
the direct image of `𝒦_X(f^* F)` over the pullback morphism `𝒦_Y ⟶ f_* 𝒦_X` of sheaves of
meromorphic functions.

## Main definitions

* `AlgebraicGeometry.LocallyRingedSpace.ringCatSheaf`,
  `AlgebraicGeometry.LocallyRingedSpace.totalQuotientRingCatSheaf` and
  `AlgebraicGeometry.LocallyRingedSpace.toTotalQuotientRingCatSheaf`: the structure sheaf, the
  sheaf of meromorphic functions, and the map between them, as `RingCat`-valued sheaves of
  rings, the form over which sheaves of modules are taken.

## Implementation notes

The construction is the adjunct of a morphism of `𝒪_Y`-modules: `F` maps to the direct image
of its pullback by the unit of `f^* ⊣ f_*`, and the pullback maps to its sheaf of meromorphic
sections by the unit of extension of scalars along `𝒪_X ⟶ 𝒦_X`. The resulting morphism lands
in a direct image taken over the composite `𝒪_Y ⟶ f_* 𝒪_X ⟶ f_* 𝒦_X`, whereas extension of
scalars along `𝒪_Y ⟶ 𝒦_Y` produces one taken over `𝒪_Y ⟶ 𝒦_Y ⟶ f_* 𝒦_X`; the two composites
agree by the commuting square, and `CategoryTheory.SheafOfModules.pushforwardCongr` transports
between them. Direct image along a continuous functor absorbs restriction of scalars on either
side, so both targets are literally direct images over those composites.

A global section of a direct image is read off at the top open set: its component there is a
section over the preimage of the whole target space, which is the whole source space, and
`PresheafOfModules.sectionsOfTop` spreads that value back over all open sets.

Everything is stated for sheaves of modules in the universe of the space, which is the
universe in which pullback of sheaves of modules along a morphism of ringed spaces is
available.

## References

* [Stacks Project, Tag 02OY](https://stacks.math.columbia.edu/tag/02OY)
* [Stacks Project, Tag 02OT](https://stacks.math.columbia.edu/tag/02OT)
* [Stacks Project, Tag 01X4](https://stacks.math.columbia.edu/tag/01X4)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace LocallyRingedSpace

/-- The structure sheaf of a locally ringed space as a sheaf of `RingCat`-valued rings; this
is the form over which sheaves of modules on the space are taken. -/
noncomputable abbrev ringCatSheaf (Z : LocallyRingedSpace.{u}) :
    Sheaf (Opens.grothendieckTopology Z.toPresheafedSpace) RingCat.{u} :=
  DCAG.Sheaves.Differentials.ringSheaf (C := Opens Z.toPresheafedSpace)
    (J := Opens.grothendieckTopology Z.toPresheafedSpace) Z.sheaf

end LocallyRingedSpace

end AlgebraicGeometry
