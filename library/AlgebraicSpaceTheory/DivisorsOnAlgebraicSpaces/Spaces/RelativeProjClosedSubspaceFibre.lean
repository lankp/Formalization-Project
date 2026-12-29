/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjClosedSubspaceFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.AlgebraicSpace
public import SchemeTheory.Divisors.RelativeProjGradedIdeal.FiniteTypePresentationOffSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtensionStep
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartRestrictionFromSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadingsFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionBaseChange
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteKernel
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange

/-!
# A closed subspace of the constructed relative Proj, read on the fibres of Stacks 084B

Let `π : P = Proj_X(𝒜) ⟶ X` be the relative homogeneous spectrum of Situation 0849 constructed in
Stacks 084A–084B (`AlgebraicGeometry.Space.RelativeProjSituation.relativeProjFunctor`), and let
`i : Z ⟶ P` be a closed immersion.  Over a scheme point `f : T ⟶ X` the second assertion of
Stacks 084B identifies `T ×_X P` with the scheme `Proj_T(f^*𝒜)`
(`AlgebraicGeometry.Space.RelativeProjSituation.relativeProjPoints`); the base change of `i` to it
is a closed subscheme `Z_T` of `Proj_T(f^*𝒜)`.  This file constructs that closed subscheme,
transfers to it the hypotheses of Stacks 085N, and applies the case of schemes, Stacks 0803, over
an affine étale chart of `X`.

## References

* [Stacks Project, Tag 085N](https://stacks.math.columbia.edu/tag/085N)
* [Stacks Project, Tag 0803](https://stacks.math.columbia.edu/tag/0803)
* [Stacks Project, Tag 084B](https://stacks.math.columbia.edu/tag/084B)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjGradedIdeal

universe u

namespace AlgebraicGeometry.Space

/-- **The Zariski reading of a quasi-coherent module of finite type on a represented space is of
finite type**: it is the chart restriction of the module along the identity chart. -/
theorem isFiniteType_zariskiReading_piece {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} (T : BigFppfOver B S hS)
    (N : Modules.{u, u} B S hS (yoneda.obj T)
      (_root_.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))
    (hqc : N.IsQuasicoherentOnSite) (hft : N.IsFiniteTypeOnSite) :
    SheafOfModules.IsFiniteType.{u, u, u}
      ((SheafOfModules.pushforward.{u} (selfOpensStructureMap B S hS T)).obj
        N : (chartScheme (idEtaleChart B S hS T)).Modules) := by
  have h5 := isFiniteType_restrictToChart B S hS (X := yonedaSpace B S hS T) N hqc hft
    (idEtaleChart B S hS T)
  let e := restrictToChartIsoRestrictToChartScheme B S hS
      (_root_.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T) N (idEtaleChart B S hS T) ≪≫
    restrictToChartSchemeIdEtaleChartIso B S hS T N ≪≫ selfOpensPushforwardIso B S hS T N
  exact DCAG.SheafOfModules.isFiniteType_of_epi e.hom h5

end AlgebraicGeometry.Space

end
