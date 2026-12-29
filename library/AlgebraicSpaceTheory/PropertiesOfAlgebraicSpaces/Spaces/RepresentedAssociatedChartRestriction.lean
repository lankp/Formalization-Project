/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAssociatedChartRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionFunctorial
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadingsFunctor
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence

/-!
# The associated module of a scheme module, restricted to an étale chart

Let `Z` be an object of the big fppf site over `S`, with underlying scheme `Z₀`, and `𝒢` a
quasi-coherent `𝒪_{Z₀}`-module. Its associated module `𝒢ᵃ`, read on the small étale site of the
algebraic space `h_Z = yoneda.obj Z`, is `AlgebraicGeometry.Space.representedModuleOf Z 𝒢`. The
Zariski restriction of `𝒢ᵃ` to the scheme of an étale chart `C` of `h_Z`, through the comparison
`ε_* = AlgebraicGeometry.Space.representedZariskiDirectImage`, is the inverse image of `𝒢` along
the morphism of schemes `C₀ ⟶ Z₀` underlying the chart.

## Main definitions

* `AlgebraicGeometry.Space.representedModuleOf`: `𝒢ᵃ`, on the small étale site of `h_Z`.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- `𝒢ᵃ`: the associated module of an `𝒪_{Z₀}`-module, read on the small étale site of the
algebraic space `yoneda.obj Z`. -/
abbrev representedModuleOf (Z : BigFppfOver B S hS)
    (G : ((BigFppfOver.toScheme B S hS).obj Z).Modules) :
    SheafOfModules.{u} (representedStructureRingSheaf B S hS Z) :=
  (representedSmallEtaleModuleEquivalence B S hS Z).functor.obj
    ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj Z) Z.left.property).obj G)

end AlgebraicGeometry.Space

end
