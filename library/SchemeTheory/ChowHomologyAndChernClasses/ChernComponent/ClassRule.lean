/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ChernComponent/ClassRule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme

/-!
# The pullback of an invertible module along a morphism of schemes

The pullback of an invertible module along a morphism of schemes is invertible.

## Main results

* `DCAG.Chow.isInvertible_presheaf_modulePullback`: the pullback of an invertible module along a
  morphism of schemes is invertible.

## References

* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Chow

open DCAG.Divisors

variable (C : ChowSituation.{u}) {X : Scheme.{u}} (p : X ⟶ C.S) [LocallyOfFiniteType p] (k : ℤ)
  (L : X.Modules)
  [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

/-! ### Invertibility of pullbacks -/

/-- The pullback of an invertible module along a morphism of schemes `f : X' ⟶ X` is invertible
(Stacks, Tag 0B8L), with the structure sheaf of `X'` spelled as `Scheme.presheaf` and its sheaf
condition as `Scheme.ringCatSheaf.2`. -/
theorem isInvertible_presheaf_modulePullback {X' : Scheme.{u}} (f : X' ⟶ X) :
    DCAG.SheafOfModules.IsInvertible X'.presheaf X'.ringCatSheaf.2
      ((Scheme.Modules.pullback f).obj L) :=
  have : DCAG.SheafOfModules.IsInvertible X'.sheaf.obj X'.ringCatSheaf.property
      ((Scheme.Modules.pullback f).obj L) :=
    DCAG.RingedSpace.modulePullback_isInvertible_algebraicGeometry f.toLRSHom.toShHom L
      ‹DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L›
  this

end DCAG.Chow

end
