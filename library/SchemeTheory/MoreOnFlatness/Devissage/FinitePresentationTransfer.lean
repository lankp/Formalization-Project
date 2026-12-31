/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/FinitePresentationTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import Preliminaries.SheavesOnSpaces.StalkFiniteType.FinitePresentation
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Descent.Parasitic.FinitePushforward
public import SchemeTheory.MoreOnFlatness.Devissage.Defs
public import SchemeTheory.MoreOnFlatness.Devissage.ElementaryDevissage
public import SchemeTheory.MoreOnMorphisms.FiniteSingletonFibre
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic

/-!
# Finite presentation in an elementary dévissage

Let $(Z, Y, i, π, h, G)$ be an elementary dévissage of a module over a morphism locally of finite
presentation. Then the finite morphism $π : Z → Y$ is of finite presentation.

## Main results

* `AlgebraicGeometry.ElementaryDevissage.finitePresentation_π`

## References

* [Stacks Project, Tag 057T](https://stacks.math.columbia.edu/tag/057T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace ElementaryDevissage

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {x : X}
  {hx : f.asFiber x ∈
    SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)}

/-- The finite morphism `π` of an elementary dévissage over a morphism locally of finite
presentation is of finite presentation. -/
@[stacks 057T "the morphism π"]
theorem finitePresentation_π [LocallyOfFinitePresentation f] (D : ElementaryDevissage f F x hx) :
    FinitePresentation D.π := by
  have : LocallyOfFinitePresentation D.i := D.finitePresentation.locallyOfFinitePresentation
  have : Smooth D.h := D.smooth.smooth
  have : IsFinite D.π := D.finite_π
  have hcomp : (D.π ≫ D.h) ≫ D.V.toBase = (D.i ≫ D.U.toBase) ≫ f := by
    simp only [← D.commutes_closed, Category.assoc, D.commutes_base]
  have : LocallyOfFinitePresentation ((D.π ≫ D.h) ≫ D.V.toBase) := by
    rw [hcomp]
    infer_instance
  have : LocallyOfFinitePresentation (D.π ≫ D.h) :=
    locallyOfFinitePresentation_of_comp (D.π ≫ D.h) D.V.toBase
  have : LocallyOfFinitePresentation D.π := locallyOfFinitePresentation_of_comp D.π D.h
  exact FinitePresentation.mk inferInstance inferInstance inferInstance

end ElementaryDevissage

end AlgebraicGeometry

end
