/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/FiniteTilde.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.FiniteType
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness

/-!
# Quasi-coherent modules of finite type on affine opens

## Main results

* `DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict`: the restriction of a module of finite
  type along an open immersion is of finite type.
* `DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteTildeOn_of_isQuasicoherent_of_isFiniteType`: on every
  affine open `U` of a scheme `X`, a quasi-coherent module of finite type is the sheaf associated to
  a finite `Γ(X, U)`-module.

These are parts of [Stacks, Tag 01XZ].

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
* [Stacks Project, Tag 01B6](https://stacks.math.columbia.edu/tag/01B6)
-/

@[expose] public section

open CategoryTheory Limits SheafOfModules TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.CoherentTFAE

variable {X Y : Scheme.{u}}

/-- The restriction of a module of finite type along an open immersion is of finite type. -/
theorem isFiniteType_restrict (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules)
    [M.IsFiniteType] : (M.restrict f).IsFiniteType :=
  have : ((Scheme.Modules.pullback f).obj M).IsFiniteType :=
    _root_.AlgebraicGeometry.SheafOfModules.pullback_isFiniteType f.toLRSHom.toShHom M
  DCAG.SheafOfModules.isFiniteType_of_iso.{u}
    ((Scheme.Modules.restrictFunctorIsoPullback f).app M).symm

/-- On every affine open `U`, a quasi-coherent module of finite type is the sheaf associated to a
finite `Γ(X, U)`-module ([Stacks, Tag 01XZ]). -/
theorem isFiniteTildeOn_of_isQuasicoherent_of_isFiniteType (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] (U : X.Opens) (hU : IsAffineOpen U) :
    IsFiniteTildeOn F U hU :=
  have : (F.restrict U.ι).IsFiniteType := isFiniteType_restrict U.ι F
  have : (specRestrict F hU).IsFiniteType := isFiniteType_restrict hU.isoSpec.inv _
  have : (specRestrict F hU).IsQuasicoherent := inferInstance
  have h : (tilde (specModule F hU)).IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_of_iso.{u} (M := specRestrict F hU)
      (asIso (specRestrict F hU).fromTildeΓ).symm
  isFiniteTildeOn_of_finite_specModule F U hU
    ((AlgebraicGeometry.tilde_isFiniteType_iff (specModule F hU)).mp h)

/-- On every affine open `U`, a coherent module is the sheaf associated to a finite `Γ(X, U)`-module
([Stacks, Tag 01XZ]). -/
theorem isFiniteTildeOn_of_isCoherent (F : X.Modules) [F.IsCoherent] (U : X.Opens)
    (hU : IsAffineOpen U) : IsFiniteTildeOn F U hU :=
  have ⟨h₁, h₂⟩ := isQuasicoherent_isFiniteType_of_isCoherent F
  have := h₁
  have := h₂
  isFiniteTildeOn_of_isQuasicoherent_of_isFiniteType F U hU

end DCAG.AlgebraicGeometry.CoherentTFAE
