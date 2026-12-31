/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/WeaklyAssociatedVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.SymbolicPower
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor

/-!
# Sections of a zero module on an algebraic space

## Main results

* `AlgebraicGeometry.Space.subsingleton_sections_of_isZero`: the sections of a zero `𝒪_X`-module
  over an étale chart are zero.

## References

* [Stacks Project, Tag 0CU0](https://stacks.math.columbia.edu/tag/0CU0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u m

namespace AlgebraicGeometry.Space

/-- The sections of a zero `𝒪_X`-module over an étale chart are zero. -/
theorem subsingleton_sections_of_isZero
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) {F : Modules.{u, m} B S hS X.1 X.2} (hF : IsZero F)
    (U : (SmallEtale B S hS X.1)ᵒᵖ) : Subsingleton (F.val.obj U) :=
  AddCommGrpCat.subsingleton_of_isZero
    (Functor.map_isZero ((evaluation _ _).obj U)
      (Functor.map_isZero (PresheafOfModules.toPresheaf.{m} _)
        (Functor.map_isZero (SheafOfModules.forget _) hF)))

end AlgebraicGeometry.Space

end
