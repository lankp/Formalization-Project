/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedInvertibleTrivial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.BaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadingsFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkInvertible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleModuleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafGeometricStalk
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.PicardSchemesOfCurves.Group

/-!
# The restriction of a module to the identity chart

Let `U` be an object of the big fppf site over `S`. The restriction of a module on the small étale
site of `yoneda.obj U` to the Zariski site of the scheme underlying `U` agrees, for a
quasi-coherent module, with its restriction to the identity chart.

## Main definitions

* `AlgebraicGeometry.Space.idChartRestriction`: the restriction of a module on the small étale site
  of `yoneda.obj U` to the Zariski site of the scheme underlying `U`, in the shape of the right
  adjoint of Stacks 03DU, and `AlgebraicGeometry.Space.restrictToChartIsoIdChartRestriction` its
  comparison with the restriction to the identity chart.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The restriction to the scheme underlying a representable algebraic space -/

/-- The Zariski restriction to `Z₀` of a module on `h_Z`: the functor right adjoint to the
associated module functor of Stacks 03DU. -/
def idChartRestriction (U : BigFppfOver B S hS) {hY : IsAlgebraicSpace B S hS (yoneda.obj U)}
    (M : Modules.{u, u} B S hS (yoneda.obj U) hY) :
    ((BigFppfOver.toScheme B S hS).obj U).Modules :=
  (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj
    ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj M)

/-- **The restriction of a quasi-coherent module to the identity chart of `yoneda.obj U` is
`AlgebraicGeometry.Space.idChartRestriction`.** -/
def restrictToChartIsoIdChartRestriction (U : BigFppfOver B S hS)
    {hY : IsAlgebraicSpace B S hS (yoneda.obj U)} (M : Modules.{u, u} B S hS (yoneda.obj U) hY) :
    restrictToChart B S hS hY M (idEtaleChart B S hS U) ≅ idChartRestriction B S hS U M :=
  restrictToChartIsoRestrictToChartScheme B S hS hY M (idEtaleChart B S hS U) ≪≫
    restrictToChartSchemeIdEtaleChartIso B S hS U M

end AlgebraicGeometry.Space
