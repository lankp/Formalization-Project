/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ChernComponent/ClassRule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.Trivialization
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicCascade.Quasicoherent

/-!
# The first Chern class component rule of an invertible module

Let `X` be a scheme locally of finite type over the base scheme `S` of chapter 42 of the Stacks
Project and let `L` be an invertible `𝒪_X`-module. A *component rule* for `L` assigns to every
integral closed subscheme `W ⊆ X` of delta-dimension `k + 1` a value for the first Chern class of
`L|_W` capped with the fundamental cycle of `W`: a `k`-cycle for
`DCAG.Chow.FirstChernComponentCycleRule C p k`, and a class in `A_k(W)` for
`DCAG.Chow.FirstChernComponentClassRule C p k`. We construct both rules from `L`, and with them
the first Chern class cap product and the Gysin homomorphism of `L`.

## Main results

* `DCAG.Chow.isInvertible_presheaf_modulePullback`: the pullback of an invertible module along a
  morphism of schemes is invertible.

## References

* [Stacks Project, Tag 02SO](https://stacks.math.columbia.edu/tag/02SO)
* [Stacks Project, Tag 02SJ](https://stacks.math.columbia.edu/tag/02SJ)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 02T8](https://stacks.math.columbia.edu/tag/02T8)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Chow

open DCAG.Divisors

variable (C : ChowSituation.{u}) {X : Scheme.{u}} (p : X ⟶ C.S) [LocallyOfFiniteType p] (k : ℤ)
  (L : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

/-! ### Invertibility of pullbacks -/

/-- The pullback of an invertible module along a morphism of schemes `f : X' ⟶ X` is invertible
(Stacks, Tag 0B8L), with the structure sheaf of `X'` spelled as `Scheme.presheaf` and its sheaf
condition as `Scheme.ringCatSheaf.2`. -/
theorem isInvertible_presheaf_modulePullback {X' : Scheme.{u}} (f : X' ⟶ X) :
    AlgebraicGeometry.SheafOfModules.IsInvertible X'.presheaf X'.ringCatSheaf.2
      ((Scheme.Modules.pullback f).obj L) :=
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X'.sheaf.obj X'.ringCatSheaf.property
      ((Scheme.Modules.pullback f).obj L) :=
    DCAG.RingedSpace.modulePullback_isInvertible_algebraicGeometry f.toLRSHom.toShHom L
      ‹AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L›
  isInvertible_presheaf _

end DCAG.Chow

end
