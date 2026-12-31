/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteObjectOver
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Divisors.ProjectiveBundle.Proper

/-!
# The projective bundle of a vector bundle, as an algebraic space

For a vector bundle `ℰ` on a scheme `T` of the big fppf site over `S`, whose rank may vary, the
projective bundle `P(ℰ)` is again in the site.  This file defines its projection to `T` as a
morphism of algebraic spaces; it holds definitions only.

## Main definitions

* `DCAG.Examples.projectiveBundleObject`: `P(ℰ)`, as an object of the site over `S`.
* `DCAG.Examples.projectiveBundleHom`: the projection `P(ℰ) ⟶ T`, as a morphism of
  algebraic spaces.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Example 1.2.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.RelativeProj

namespace DCAG.Examples

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (T : BigFppfOver B S hS)
  (ℰ : ((BigFppfOver.toScheme B S hS).obj T).Modules)
  [SheafOfModules.IsFiniteLocallyFree.{u, u, u} ℰ]

/-- The projective bundle `P(ℰ)` of a vector bundle `ℰ`, as an object of the site; the site contains
it because it contains `T`.  An abbreviation, so that its scheme is this scheme. -/
abbrev projectiveBundleObject : BigFppfOver B S hS :=
  have := isProper_projectiveBundleToBase _ ℰ
  BigFppfOver.siteObjectOver B S hS T (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
    (projectiveBundleToBase _ ℰ) T.left.property) (projectiveBundleToBase _ ℰ)

/-- The projection `P(ℰ) ⟶ T`, as a morphism of the site.  An abbreviation, so that it is this
morphism of schemes. -/
abbrev projectiveBundleSiteHom : projectiveBundleObject T ℰ ⟶ T :=
  Over.homMk ⟨projectiveBundleToBase _ ℰ⟩ rfl

/-- The projection `P(ℰ) ⟶ T`, as a morphism of algebraic spaces.  An abbreviation, so that it is
given by a morphism of the site. -/
abbrev projectiveBundleHom :
    yonedaSpace B S hS (projectiveBundleObject T ℰ) ⟶ yonedaSpace B S hS T :=
  representedSpaceMap B S hS (projectiveBundleSiteHom T ℰ)

end DCAG.Examples
