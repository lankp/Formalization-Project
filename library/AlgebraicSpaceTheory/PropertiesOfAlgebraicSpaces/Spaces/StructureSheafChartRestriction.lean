/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StructureSheafChartRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafification
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import SchemeTheory.Descent.TensorQuasicoherent

/-!
# The structure sheaf of an algebraic space under inverse image and chart restriction

The structure sheaf `𝒪_X` of an algebraic space is the free `𝒪_X`-module of rank one on its
small étale site, and this file proves that the two constructions which move `𝒪_X`-modules
around carry it to the corresponding structure sheaf:

* the inverse image of Stacks 03LU along a morphism `h : X' ⟶ X` of algebraic spaces carries
  `𝒪_X` to `𝒪_{X'}`;
* the restriction of Stacks 03G6 to the scheme of an étale chart `V` of `X` carries `𝒪_X` to the
  structure sheaf of that scheme.

## Main definitions

* `AlgebraicGeometry.Space.modulePullbackUnitIso`: the inverse image of the structure sheaf
  along a morphism of algebraic spaces is the structure sheaf.

## Implementation notes

The first is `DCAG.Sheaves.RingedToposModules.pullbackModulesObjUnitIso` at the morphism of
small étale ringed topoi of Stacks 03G8, which is the morphism
`AlgebraicGeometry.Space.modulePullback` is defined from.

The second goes through the three steps `AlgebraicGeometry.Space.restrictToChartScheme` is built
from, each of which carries the free module of rank one to the free module of rank one: the
universe of the sections is raised by an amount already present
(`SheafOfModules.uliftForPresentationSelfIso`, applicable because the module universe of the
structure sheaf of an algebraic space is the universe of the schemes), the change of scalars
`AlgebraicGeometry.Space.chartSchemeRestrictionRingHom` is an isomorphism — it is
`AlgebraicGeometry.Scheme.restrictFunctorΓ` whiskered with the forgetful functor to `RingCat`,
so `PresheafOfModules.pushforwardUnitIso` applies and the invertibility is found by instance
search rather than proved — and the structure presheaf of a scheme is its own sheafification
(`DCAG.SheafOfModules.FreeSheafification.unitIso`).

The two sheafification instances for the Zariski site of the chart are restated from its
essential smallness exactly as in `AlgebraicGeometry.Space.restrictToChartScheme`; both classes
are propositions, so which term is used is immaterial.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03G6](https://stacks.math.columbia.edu/tag/03G6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- **The inverse image of the structure sheaf is the structure sheaf.**  For a morphism
`h : X' ⟶ X` of algebraic spaces, the inverse image of Stacks 03LU carries `𝒪_X` to `𝒪_{X'}`. -/
def modulePullbackUnitIso (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X X' : AlgebraicSpaces B S hS} (h : X' ⟶ X) :
    (modulePullback B S hS h).obj
        (SheafOfModules.unit
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))) ≅
      SheafOfModules.unit
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X'.1 X'.2).O)) :=
  (DCAG.Sheaves.RingedToposModules.pullbackModulesObjUnitIso
    (smallEtaleRingedToposModulesHom B S hS h)).symm

end AlgebraicGeometry.Space

end
