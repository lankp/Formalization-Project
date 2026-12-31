/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EffectiveCartierDivisorSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.CanonicalSectionRegular
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModuleEssentialImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportClosedFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.BaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionModuleUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkInvertible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleModuleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafGeometricStalk
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposLowerShriekUnit
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import SchemeTheory.PicardSchemesOfCurves.Group

/-!
# The structure sheaf of a nonempty algebraic space is not zero

## Main results

* `AlgebraicGeometry.Space.not_isZero_unit_of_nonempty_points`: the structure sheaf of a nonempty
  algebraic space is not zero, since its stalks at geometric points are local rings.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The structure sheaf of a nonempty algebraic space is not zero. -/
theorem not_isZero_unit_of_nonempty_points (X : AlgebraicSpaces B S hS)
    (hne : Nonempty (points B S hS X.1)) :
    ¬ IsZero (SheafOfModules.unit (structureRingSheaf B S hS X)) := by
  intro hz
  obtain ⟨y⟩ := hne
  obtain ⟨x, -⟩ := exists_geometricRepresentative B S hS X.1 y
  let O : Modules.{u, u} B S hS X.1 X.2 := SheafOfModules.unit (structureRingSheaf B S hS X)
  have hO : IsInvertibleModule X O := DCAG.SheafOfModules.isInvertible_unit _ _
  have hz' : IsZero O := hz
  have h0 : Subsingleton ((moduleStalkSetFunctor B S hS X x).obj
      (0 : Modules.{u, u} B S hS X.1 X.2)) :=
    subsingleton_moduleStalkSetFunctor_obj_zero B S hS X x
  have hst : Subsingleton ((moduleStalkSetFunctor B S hS X x).obj O) :=
    ((moduleStalkSetFunctor B S hS X x).mapIso hz'.isoZero).toEquiv.subsingleton
  have hlarge := subsingleton_moduleStalkLarge_of_subsingleton_stalkSet B S hS X x
    (smallEtaleRingedTopos B S hS X).O O hst
  let : IsLocalRing ↥(etaleLocalRing B S hS X.1 x) :=
    isLocalRing_etaleLocalRing B S hS X.1 X.2 x
  let : IsLocalRing ↥(((etaleSitePoint B S hS X.1 x X.2).presheafFiber
      (A := CommRingCat.{u})).obj (smallEtaleRingedTopos B S hS X).O.obj) :=
    (pointStalkRingEquiv B S hS X x).symm.isLocalRing
  obtain ⟨g⟩ := nonempty_linearEquiv_moduleStalkLarge_of_isInvertibleModule B S hS X x O hO
  have : Subsingleton ↥(((etaleSitePoint B S hS X.1 x X.2).presheafFiber
      (A := CommRingCat.{u})).obj (smallEtaleRingedTopos B S hS X).O.obj) :=
    g.toEquiv.symm.subsingleton
  exact not_subsingleton _ this

end AlgebraicGeometry.Space

end
