/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/ExtendFiniteType/IdealSheafOfHomComap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.SheavesOfModules.Quasicoherent
public import SchemeTheory.Descent.SectionsPullbackComparison.GeneratingFamily
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.PropertiesOfSchemes.ExtendFiniteType.QuasiCompactOpenIdeal
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic

/-!
# The pullback of a quasi-coherent module is quasi-coherent

## Main results

* `AlgebraicGeometry.isQuasicoherent_modulesPullbackObj`: the instance for modules on schemes.

## References

* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- The pullback of a quasi-coherent module along a morphism of schemes is quasi-coherent. -/
instance isQuasicoherent_modulesPullbackObj (f : Y ⟶ X) (A : X.Modules) [A.IsQuasicoherent] :
    ((Scheme.Modules.pullback f).obj A).IsQuasicoherent :=
  @SheafOfModules.modulePullback_isQuasicoherent Y.toRingedSpace X.toRingedSpace
    f.toLRSHom.toShHom A ‹_›

end AlgebraicGeometry
