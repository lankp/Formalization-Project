/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FittingIdealSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Fitting ideal sheaves

The Fitting ideals of a module over a commutative ring form an increasing chain of ideals.
Applied to the modules of sections of a sheaf of modules on a scheme, they cut out a
decreasing chain of closed subschemes: the *Fitting stratification*.

## Main definitions

* `DCAG.Morphisms.pushforwardStructureSheaf` is `f_* 𝒪_X`, regarded as an `𝒪_S`-module.

## Main results

* `DCAG.Fitting.fittingIdeal_monotone` says the Fitting ideals of a finite module increase.
* `DCAG.Fitting.idealSheaf_pushforward_zero` says that the zeroth Fitting ideal sheaf of
  `f_* 𝒪_X` vanishes as soon as `f` admits a section: the first closed subscheme of the
  Fitting stratification is the whole base.
* `DCAG.Fitting.fittingIdeal_map_basicOpen` says that, for a finite `f`, the Fitting ideals
  of the sections of `f_* 𝒪_X` commute with restriction to a basic open.
* `DCAG.Fitting.ideal_idealSheaf_pushforward` concludes that for a finite `f` the Fitting
  ideal sheaf is cut out by exactly those ideals.

## Implementation notes

`idealSheaf` is `Scheme.IdealSheafData.ofIdeals` applied to the family of module-theoretic
Fitting ideals of the sections, with the convention that the family is zero on an affine open
whose sections do not form a finite module (the Fitting ideals are only defined for finite
modules). Because `ofIdeals` is the *largest* ideal sheaf below a family, only the inequality
`DCAG.Fitting.ideal_idealSheaf_le` holds in general; the reverse inequality needs the family
to be compatible with localization. That compatibility is proved here for `f_* 𝒪_X` with `f`
finite, where it does not need quasi-coherence of `f_* 𝒪_X`: the preimage of an affine open is
affine, the sections over a basic open are the corresponding ring localization, and the
module-theoretic Fitting ideals commute with that base change by Stacks Tag 07ZA. The
localization is transported from `IsLocalization` to `IsLocalizedModule` over the base ring by
`isLocalizedModule_iff_isLocalization`, whose middle algebra is the sections of `𝒪_X` over the
preimage.

`DCAG.Morphisms.pushforwardStructureSheaf` is Stacks Tag 02KA's `f_* 𝒪_X`. It is declared
here, rather than in a Chapter 29 file, because this is its only consumer.

## References

* [Stacks Project, Tag 07Z9](https://stacks.math.columbia.edu/tag/07Z9)
* [Stacks Project, Tag 07Z7](https://stacks.math.columbia.edu/tag/07Z7)
* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
* [Stacks Project, Tag 0C3D](https://stacks.math.columbia.edu/tag/0C3D)
* [Stacks Project, Tag 05P8](https://stacks.math.columbia.edu/tag/05P8)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace DCAG.Morphisms

/-- The direct image `f_* 𝒪_X`, regarded as a sheaf of `𝒪_S`-modules. -/
@[ega "0 4.2.1" "case F = A", ega "II 1.1.1" "partial"]
noncomputable abbrev pushforwardStructureSheaf {X S : Scheme.{u}} (f : X ⟶ S) : S.Modules :=
  (Scheme.Modules.pushforward f).obj (SheafOfModules.unit _)

/-- The sections of `f_* 𝒪_X` over an affine open form a finite module when `f` is finite. -/
instance module_finite_pushforwardStructureSheaf {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f]
    (U : S.affineOpens) :
    Module.Finite Γ(S, U.1) Γ(pushforwardStructureSheaf f, U.1) :=
  IsFinite.finite_app f U.1 U.2

/-- The previous instance, in the shape typeclass search needs on a basic open: the open
`S.basicOpen a` does not expose the `S.affineOpens` it is a basic open of. -/
instance module_finite_pushforwardStructureSheaf_basicOpen {X S : Scheme.{u}} (f : X ⟶ S)
    [IsFinite f] {U : S.affineOpens} (a : Γ(S, U.1)) :
    Module.Finite Γ(S, S.basicOpen a) Γ(pushforwardStructureSheaf f, S.basicOpen a) :=
  module_finite_pushforwardStructureSheaf f (S.affineBasicOpen a)

end DCAG.Morphisms

end
