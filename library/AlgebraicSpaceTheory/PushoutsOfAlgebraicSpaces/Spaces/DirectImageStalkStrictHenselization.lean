/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageStalkStrictHenselization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartFactorizationEnoughObjects
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageBaseChangeAffineDerived
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageFlatBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeAffineChartwise
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeEtaleSquare
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeFromDegreeZero
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.OpenSubobject
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.SpecStalkInSite
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.StrictHenselization
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.StrictHenselizationClosedPoint
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.PointTopology
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleEtaleChartTransport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StrictHenselizationClosedPointStalk
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.AtPrime
public import SchemeTheory.LimitsOfSchemes.StalkAffineNhdsLimit.Basic
public import SchemeTheory.MoreOnFlatness.RelativelyPure.ImpurityAscent
public import SchemeTheory.MorphismsOfSchemes.HenselianLocalFinitePiece

/-!
# The strict henselization of an algebraic space at a geometric point

## Main definitions

* `AlgebraicGeometry.Space.strictHenselizationSpace`,
  `AlgebraicGeometry.Space.strictHenselizationSpaceHom`: the spectrum of the strictly henselian
  local ring `𝒪_{X, x̄}` as an algebraic space over `S`, and its morphism to `X`

## References

* [Stacks Project, Tag 0AES](https://stacks.math.columbia.edu/tag/0AES)
* [Stacks Project, Tag 04KG](https://stacks.math.columbia.edu/tag/04KG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The strict henselization as an algebraic space -/

/-- The spectrum of the strictly henselian local ring of `X` at a geometric point, as an algebraic
space over `S`.  It abbreviates a pair, so that lemmas on `strictHenselizationObj` apply. -/
abbrev strictHenselizationSpace (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1) :
    AlgebraicSpaces B S hS :=
  ⟨yoneda.obj (strictHenselizationObj X.2 x), isAlgebraicSpace_yoneda B S hS _⟩

/-- The canonical morphism from the spectrum of `𝒪_{X, x̄}` to `X`, as a morphism of algebraic
spaces.  It abbreviates `strictHenselizationToSpace`. -/
abbrev strictHenselizationSpaceHom (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1) :
    strictHenselizationSpace X x ⟶ X :=
  ObjectProperty.homMk (strictHenselizationToSpace X.2 x)

end AlgebraicGeometry.Space
