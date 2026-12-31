/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModuleShriekStalkMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAbelianExtensionByZeroStalkMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleShriekForgetStalk

/-!
# The stalks of an extension by zero of a morphism of modules

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces over `S` and let `α` be a morphism of
`𝒪_X`-modules. The stalk of `f_! α` at a geometric point `x̄` of `Y` is the direct sum of the stalks
of `α` at the lifts of `x̄`, so it is an isomorphism if these are.

## Main results

* `AlgebraicGeometry.Space.isIso_sheafFiber_toSheaf_etaleModuleShriek_map_of_lifts`: this
  statement.

## References

* [Stacks Project, Tag 08GU](https://stacks.math.columbia.edu/tag/08GU)
* [Stacks Project, Tag 0798](https://stacks.math.columbia.edu/tag/0798)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
  (x : GeometricPoint B S hS Y.1)

/-- If the stalks of `α` at all lifts of `x̄` are isomorphisms, then so is the stalk of `f_! α` at
`x̄`. -/
@[stacks 08GU "the stalk of an extension by zero of a map of modules"]
theorem isIso_sheafFiber_toSheaf_etaleModuleShriek_map_of_lifts
    {M N : Modules.{u, u} B S hS X.1 X.2} (α : M ⟶ N)
    (hα : ∀ t : GeometricPointLift B S hS f.hom x,
      IsIso ((liftSitePoint B S hS f t).sheafFiber.map
        ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).map α))) :
    IsIso ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).map
        ((etaleModuleLowerShriek B S hS f hf).map α))) :=
  isIso_sheafFiber_toSheaf_etaleModuleShriek_map B S hS f hf x α
    (EtaleShriekStalk.isIso_sheafFiber_extensionByZero_map B S hS f hf x
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).map α) hα)

end AlgebraicGeometry.Space

end
