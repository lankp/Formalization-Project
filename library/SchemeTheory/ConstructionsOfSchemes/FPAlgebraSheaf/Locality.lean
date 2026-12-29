/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FPAlgebraSheaf/Locality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Finiteness
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.QuasicoherentSquare
public import Mathlib.RingTheory.RingHom.FiniteType
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Finite presentation of a quasi-coherent algebra is local on the base

`AlgebraicGeometry.Scheme.QuasicoherentAlgebra.IsOfFinitePresentation` asks for finite
presentation of the structural ring map over *every* affine open of `X`.  This file shows the
condition is local: for a quasi-coherent algebra it can be checked on basic opens covering an
affine open, and hence on the members of any family of affine opens covering `X`.

The companion file `DCAG.QcohAlgebraFPColimit.Restriction` proves the other direction, that
the condition descends along an inclusion of affine opens; the two together are what make the
"every affine open" quantifier of [Stacks, Tag 05JS] a checkable condition rather than an
unbounded one.

## Main results

* `DCAG.FPAlgebraSheaf.isLocalization_away_sections`: for a quasi-coherent algebra, the
  sections over a basic open `D(f)` of an affine open are the localization of the sections over
  that affine open away from the image of `f`.

## Implementation notes

The localization statement is the content, and it is read off the base-change square of
[Stacks, Tag 01LN] already available as
`DCAG.RelativeSpec.AlgebraSheaf.isPushout_sections`: for affine opens `D(f) ≤ U` and `A`
quasi-coherent, `A(D(f)) = A(U) ⊗_{Γ(X, U)} Γ(X, D(f))`, and `Γ(X, D(f))` is `Γ(X, U)` localized
away from `f`.  `Algebra.isLocalization_iff_isPushout` turns the square into the assertion that
`A(D(f))` is `A(U)` localized at the image of the powers of `f`, which
`Algebra.algebraMapSubmonoid_powers` rewrites into a localization away from the image of `f`.

With that, locality over an affine open is Mathlib's
`RingHom.OfLocalizationSpan.ofIsLocalization` applied to
`RingHom.finitePresentation_isLocal.ofLocalizationSpan`.  That form of the hypothesis is what
makes the proof short: it accepts arbitrary rings carrying `IsLocalization.Away` instances
rather than demanding the literal `Localization.Away`, so no transport along a localization
comparison isomorphism is needed, and the commuting square it also asks for is the naturality of
the structure morphism of `A`.

Passing from a cover of `X` to an arbitrary affine open `V` uses
`AlgebraicGeometry.IsAffineOpen.exists_basicOpen_le` to cover `V` by basic opens of `V`, each
contained in a member of the cover; finite presentation over such a basic open comes from
`DCAG.QcohAlgebraFPColimit.finitePresentation_app_of_le`, and the basic opens exhaust `V`, so
`AlgebraicGeometry.IsAffineOpen.basicOpen_union_eq_self_iff` returns the spanning set that
`finitePresentation_app_of_span` consumes.  No quasi-compactness is used anywhere: the spanning
set may be infinite.

## References

* [Stacks Project, Tag 05JS](https://stacks.math.columbia.edu/tag/05JS)
* [Stacks Project, Tag 01LN](https://stacks.math.columbia.edu/tag/01LN)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open DCAG.RelativeSpec DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.FPAlgebraSheaf

variable {X : Scheme.{u}}

/-- **For a quasi-coherent algebra, the sections over a basic open of an affine open are a
localization of the sections over that affine open.**  This is the base-change square of
[Stacks, Tag 01LN] read as a localization: `A(D(f)) = A(U) ⊗_{Γ(X, U)} Γ(X, U)_f`. -/
theorem isLocalization_away_sections (A : AlgebraSheaf X) [A.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) (f : Γ(X, U)) :
    letI := AlgebraSheaf.algebraRestrict A (X.basicOpen_le f)
    IsLocalization.Away ((A.hom.hom.app (op U)).hom f)
      (AlgebraSheaf.sections A (X.basicOpen f)) := by
  let _ := AlgebraSheaf.algebraSections A U
  let _ := AlgebraSheaf.algebraSections A (X.basicOpen f)
  let _ := AlgebraSheaf.algebraRestrict A (X.basicOpen_le f)
  let _ := AlgebraSheaf.algebraSectionsOfLE A (X.basicOpen_le f)
  let _ := AlgebraSheaf.isScalarTower_restrict A (X.basicOpen_le f)
  let _ := AlgebraSheaf.isScalarTower_sections A (X.basicOpen_le f)
  let _ := hU.isLocalization_basicOpen f
  have h : IsLocalization
      (Algebra.algebraMapSubmonoid (AlgebraSheaf.sections A U) (Submonoid.powers f))
      (AlgebraSheaf.sections A (X.basicOpen f)) :=
    (Algebra.isLocalization_iff_isPushout (Submonoid.powers f) Γ(X, X.basicOpen f)).mpr
      (AlgebraSheaf.isPushout_sections A (hU.basicOpen f) hU (X.basicOpen_le f)).symm
  rwa [Algebra.algebraMapSubmonoid_powers] at h

end DCAG.FPAlgebraSheaf
