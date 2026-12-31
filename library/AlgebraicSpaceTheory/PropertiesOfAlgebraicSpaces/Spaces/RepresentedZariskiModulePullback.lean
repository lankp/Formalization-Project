/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiModulePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Stacks.Quasicoherent.SmallEtaleRestrictModulePullback
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSpaceMapComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompCoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleTwoIsoAtlasReduction
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice
public import Preliminaries.ModulesOnSites.Sites.OverMapComp
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.NatIsoSquare
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffective
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms

/-!
# The quasi-coherent module on the scheme underlying a representable algebraic space

Let `U` be an object of the big fppf site over a scheme `S`. An `𝒪`-module `F` on the small étale
site of `yoneda.obj U` restricts to a module `F|_{U_Zar}` on the scheme underlying `U`. For a
morphism `g : T' ⟶ T` of the site, with `r` the underlying morphism of schemes and `φ` the morphism
of algebraic spaces, `r^*(F|_{T_Zar}) ≅ (φ^*F)|_{T'_Zar}` for quasi-coherent `F`.

## Main definitions

* `AlgebraicGeometry.Space.representedZariskiModule`: the module on the scheme underlying `U` of an
  `𝒪`-module on the small étale site of `yoneda.obj U`.
* `AlgebraicGeometry.Space.representedZariskiModulePullbackIso`: **the comparison
  `r^*(F|_{T_Zar}) ≅ (φ^*F)|_{T'_Zar}`.**

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_representedSmallEtaleInverse`: a quasi-coherent
  `𝒪`-module on the small étale site of `yoneda.obj U` is quasi-coherent on the small étale site of
  the scheme underlying `U`.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_representedSpaceMap`: the inverse
  image `AlgebraicGeometry.Space.modulePullback` of a quasi-coherent module along a morphism of
  representable algebraic spaces is quasi-coherent. For an arbitrary morphism of algebraic spaces
  this is `AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A quasi-coherent `𝒪`-module on the small étale site of `h_U` corresponds to a quasi-coherent
module on the small étale site of the scheme underlying `U`. -/
theorem isQuasicoherentOnSite_representedSmallEtaleInverse (U : BigFppfOver B S hS)
    (F : SheafOfModules.{u} (representedStructureRingSheaf B S hS U))
    (hF : F.IsQuasicoherentOnSite) :
    ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj F).IsQuasicoherentOnSite :=
  (isQuasicoherentOnSite_representedSmallEtaleModule_iff B S hS U _).1
    (SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((representedSmallEtaleModuleEquivalence B S hS U).counitIso.app F).symm hF)

/-- The module on the scheme of `U` given by the Zariski restriction of a module on `h_U`. -/
noncomputable abbrev representedZariskiModule (U : BigFppfOver B S hS)
    (F : SheafOfModules.{u} (representedStructureRingSheaf B S hS U)) :
    ((BigFppfOver.toScheme B S hS).obj U).Modules :=
  (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj
    ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj F)

section Represented

variable {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
  (hg : yoneda.relativelyRepresentable (yoneda.map g))

include hg in
/-- **The inverse image of a quasi-coherent module along a morphism of representable algebraic
spaces is quasi-coherent.** -/
theorem isQuasicoherentOnSite_modulePullback_representedSpaceMap
    (F : SheafOfModules.{u} (representedStructureRingSheaf B S hS T))
    (hF : F.IsQuasicoherentOnSite) :
    ((modulePullback B S hS (representedSpaceMap B S hS g)).obj F).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((representedSmallEtaleModuleEquivalence B S hS T').counitIso.app _)
    ((isQuasicoherentOnSite_representedSmallEtaleModule_iff B S hS T' _).2
      (SheafOfModules.IsQuasicoherentOnSite.of_iso
        ((representedModulePullbackIso B S hS g hg).app F).symm
        (_root_.AlgebraicGeometry.SmallEtale.isQuasicoherentOnSite_pullback
          (associatedBigEtaleSite B) g.left _
          (isQuasicoherentOnSite_representedSmallEtaleInverse B S hS T F hF))))

/-- The module on the scheme underlying `U` commutes with inverse images. For `g : T' ⟶ T` of the
big fppf category over `S`, with `r` the underlying morphism of schemes and `φ` the morphism of
representable algebraic spaces represented by `g`, and for a quasi-coherent `𝒪`-module `F` on the
small étale site of `yoneda.obj T`,

`r^*(F|_{T_Zar}) ≅ (φ^*F)|_{T'_Zar}`. -/
noncomputable def representedZariskiModulePullbackIso
    (F : SheafOfModules.{u} (representedStructureRingSheaf B S hS T))
    (hF : F.IsQuasicoherentOnSite) :
    (Scheme.Modules.pullback
          (_root_.AlgebraicGeometry.SmallEtale.schemeHom (associatedBigEtaleSite B) g.left)).obj
        (representedZariskiModule B S hS T F) ≅
      representedZariskiModule B S hS T'
        ((modulePullback B S hS (representedSpaceMap B S hS g)).obj F) :=
  _root_.AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso (associatedBigEtaleSite B)
      g.left ((representedSmallEtaleModuleEquivalence B S hS T).inverse.obj F)
      (isQuasicoherentOnSite_representedSmallEtaleInverse B S hS T F hF) ≪≫
    (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T') T'.left.property).mapIso
      ((representedModulePullbackIso B S hS g hg).app F).symm

end Represented

end AlgebraicGeometry.Space
