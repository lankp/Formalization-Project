/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ProjectionFormulaUnitHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaIso
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackUnit
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecOpenRestriction.GeneralBaseChange
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic

/-!
# Morphisms out of the structure sheaf and the projection formula

Let `f : X ⟶ Y` be a morphism of algebraic spaces, `P ∈ D(𝒪_X)` and `M ∈ D(𝒪_Y)`.  The
projection formula map `Rf_*P ⊗^L M ⟶ Rf_*(P ⊗^L Lf^*M)` (Stacks 08IN), the adjunction
`Lf^* ⊣ Rf_*` and `Lf^*𝒪_Y = 𝒪_X` give a map

`Hom(𝒪_Y, Rf_*P ⊗^L M) ⟶ Hom(𝒪_X, P ⊗^L Lf^*M)`,

natural in `M`. It is bijective when `f` is quasi-compact and quasi-separated and `P`, `M` have
quasi-coherent cohomology. At the shifts `M⟦i⟧` this is the identification
`H^i(Y, Rf_*P ⊗^L M) = H^i(X, P ⊗^L Lf^*M)` of Stacks 0A1M.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- `Lf^*𝒪_Y[0] ≅ 𝒪_X[0]` for a morphism of algebraic spaces. -/
def smallEtaleDerivedPullbackUnitIso (f : X ⟶ Y) :
    (smallEtaleDerivedModulePullback B S hS f).obj (structureDerived Y) ≅
      structureDerived X :=
  DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackUnitIsoGeneral
    (smallEtaleRingedToposHom B S hS f)

/-- The derived pushforward `Rf_*` along a morphism of algebraic spaces is additive. -/
instance (f : X ⟶ Y) : (derivedPushforward (X := smallEtaleRingedTopos B S hS _)
    (Y := smallEtaleRingedTopos B S hS _) (smallEtaleRingedToposHom B S hS f)).Additive :=
  Functor.IsTriangulated.instAdditive (derivedModulePushforward B S hS f)

/-- The derived pullback `Lf^*` along a morphism of algebraic spaces is additive. -/
instance (f : X ⟶ Y) : (smallEtaleDerivedModulePullback B S hS f).Additive :=
  (smallEtaleDerivedModuleAdjunction B S hS f).left_adjoint_additive

end AlgebraicGeometry.Space

end
