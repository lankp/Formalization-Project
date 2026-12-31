/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSchemeFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFinitenessEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.RingedToposSmallModel
public import Preliminaries.ModulesOnSites.Sheaf.PullbackContinuousUnivLE
public import Preliminaries.ModulesOnSites.Stacks.ChartLocalRestrictionIdentification
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteKernel
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import SchemeTheory.EtaleCohomology.SmallEtaleRingedSiteInternalHom
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationSiteEquivalence

/-!
# Sheafification on the slices of the small étale sites

Abelian presheaves on a slice of the small étale site of a scheme, or of an algebraic space, have a
sheafification, and their local equivalences are the locally bijective morphisms.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.SmallEtale

variable (E : BigEtaleSite.{u}) (T : Scheme.{u}) (hT : E.Contains T)

/-- A slice of the small étale site of a scheme is essentially small. -/
instance schemeSmallEtale_essentiallySmall_over (X : AlgebraicGeometry.SmallEtale E T hT) :
    EssentiallySmall.{u} (Over X) :=
  inferInstanceAs (EssentiallySmall.{u} (CostructuredArrow (𝟭 _) X))

/-- Abelian presheaves on a slice of the small étale site of a scheme have a sheafification. -/
instance schemeSmallEtale_hasSheafify_over (X : AlgebraicGeometry.SmallEtale E T hT) :
    HasSheafify ((AlgebraicGeometry.SmallEtale.topology E T hT).over X) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- On a slice of the small étale site of a scheme the local equivalences of abelian presheaves are
exactly the locally bijective morphisms. -/
instance schemeSmallEtale_wEqualsLocallyBijective_over (X : AlgebraicGeometry.SmallEtale E T hT) :
    ((AlgebraicGeometry.SmallEtale.topology E T hT).over X).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  .ofEssentiallySmall _

end AlgebraicGeometry.SmallEtale

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (U : AlgebraicSpaces B S hS) (W : (smallEtaleRingedSite B S hS U.1 U.2).C)

/-- Abelian presheaves on the slice at a chart `W` of the small étale ringed site of an algebraic
space have a sheafification. -/
instance hasWeakSheafify_chartSlice :
    HasWeakSheafify ((smallEtaleRingedSite B S hS U.1 U.2).over W).J AddCommGrpCat.{u} :=
  inferInstanceAs (HasWeakSheafify ((smallEtaleRingedSite B S hS U.1 U.2).J.over W)
    AddCommGrpCat.{u})

/-- On the slice at a chart `W` of the small étale ringed site of an algebraic space the local
equivalences of abelian presheaves are exactly the locally bijective morphisms. -/
instance wEqualsLocallyBijective_chartSlice :
    ((smallEtaleRingedSite B S hS U.1 U.2).over W).J.WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  inferInstanceAs (((smallEtaleRingedSite B S hS U.1 U.2).J.over W).WEqualsLocallyBijective
    AddCommGrpCat.{u})

end AlgebraicGeometry.Space
