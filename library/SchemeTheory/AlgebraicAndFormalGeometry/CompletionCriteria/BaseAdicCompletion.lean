/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionCriteria/BaseAdicCompletion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Noetherian.ArtinRees
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.SheavesOfModules.Bridge.SchemeBridge
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.Cokernel
public import SchemeTheory.AlgebraicAndFormalGeometry.ComparisonInjectivity
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.RestrictOpen
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.CohomologyOfSchemes.DerivedPushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.CohomologyOfSchemes.FormalGeometry.CoherentAdicSystem.Equivalence
public import SchemeTheory.CohomologyOfSchemes.FormalGeometry.PowerAnnihilated
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.IdealPowerQuasicoherent
public import SchemeTheory.Descent.Etale.FpqcDescentApplication.OpenImmersion
public import SchemeTheory.Descent.FlatBaseChange.Descent
public import SchemeTheory.Descent.ModuleFiniteness.FiniteType
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.Descent.SchemeProperty.UniversallyInjective
public import SchemeTheory.Divisors.AssociatedPointsMono.Basic
public import SchemeTheory.Divisors.InvertiblePullbackFlat.Stalks
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import SchemeTheory.LimitsOfSchemes.ExtendScalarsCancel
public import SchemeTheory.MoreOnFlatness.EssentialFinitePresentation
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
public import SchemeTheory.MoreOnMorphisms.Flatness.ThickeningBaseChange
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Filtration
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Stability
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.MorphismsOfSchemes.Unramified.FiberCriterion
public import SchemeTheory.PropertiesOfSchemes.AlgebraFibreProductQcoh.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
public import SchemeTheory.PropertiesOfSchemes.FormalGeometry.CompletionCriteria.OpenExtension
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasicoherentSubobjectGluing.FiniteTypeCover
public import SchemeTheory.Schemes.IdealSheafComapMul
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact

/-!
# Open subschemes of Noetherian schemes
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct

universe u

namespace AlgebraicGeometry

/-- An open subscheme of a Noetherian scheme is Noetherian. -/
instance Scheme.Opens.isNoetherian {X : Scheme.{u}} [IsNoetherian X] (U : X.Opens) :
    IsNoetherian U.toScheme := by
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    TopologicalSpace.NoetherianSpace.set (U : Set X)
  exact ⟨⟩

end AlgebraicGeometry
