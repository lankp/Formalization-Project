/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/GenuineChern/SubbundleZeroScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorConstructionsAgree
public import Preliminaries.Categories.Monoidal.InvertibleObjectDual
public import Preliminaries.Categories.Monoidal.InvertibleTransport
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PushforwardUnit
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.ComparisonSections
public import Preliminaries.ModulesOnSites.Sheaf.OnSpaceMonoidal
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Basic
public import SchemeTheory.ConstructionsOfSchemes.SymSectionsBaseChange.SectionRing
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Functoriality
public import SchemeTheory.PropertiesOfSchemes.LocallySplitShortExact
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.TwistPullback
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.SymGenSections
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.FiniteLocallyFree
public import SchemeTheory.ChowHomologyAndChernClasses.Bivariant.Basic
public import Preliminaries.CommutativeAlgebra.Length.RingEquiv
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import Mathlib.Data.ENat.BigOperators
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponentModuleIso
public import SchemeTheory.Divisors.Reflexive.HullExtension
public import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import SchemeTheory.PropertiesOfSchemes.UnitStalk
public import SchemeTheory.SemistableReduction.Curves.Models.SpecialFiberPrincipal
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Tactic
public import Mathlib.RingTheory.SimpleModule.Rank
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.RingTheory.Flat.Domain
public import Preliminaries.CommutativeAlgebra.HilbertSamuel.Dimension
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.Transform.GenericPoints
public import Preliminaries.CommutativeAlgebra.InvertibleRankOneModule.Basic
public import SchemeTheory.Divisors.Chow.UniversalPrincipalDivisor.InfinityCartier
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Composite
public import Preliminaries.CommutativeAlgebra.Length.FlatLocalHom
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.IdealSheafStalk
public import Preliminaries.CommutativeAlgebra.Blowup.Affine
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportPullback.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.AffineRestrictTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.LocallyProjectiveSpace
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.LocalProperties.Semilocal
public import SchemeTheory.RelativeCycles.ModuleFamily
public import SchemeTheory.RelativeCycles.ModuleRestriction
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaLocal
public import SchemeTheory.MorphismsOfSchemes.Flat.AffinePushforward
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundleFormula.FreeTower.Bundle
public import Preliminaries.SheavesOfModules.ProjRepresentsF1.ZeroNotInvertible

/-!
# Invertible modules on a projective bundle

Let `π : 𝐏(𝒢) ⟶ X` be the projective bundle of a quasi-coherent module `𝒢` on a scheme `X`. The
pullback `π^*ℳ` of an invertible module `ℳ` on `X` and the twist `𝒪(1)` are invertible.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.SymGraded DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjDegreeOne

universe u

namespace DCAG.Chow.GenuineChern

section Chart

variable {X : Scheme.{u}} (G : X.Modules) [G.IsQuasicoherent] (hqc : IsQuasicoherentPieces G)
  (M : X.Modules)
  [hM : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
  (f : M ⟶ G)

/-- The pulled-back module `π^*ℳ` on the projective bundle is invertible. -/
instance isInvertible_pullback_bundle :
    DCAG.SheafOfModules.IsInvertible
      (relativeProj (schemeSheafGradedAlgebra G hqc)).scheme.sheaf.obj
      (relativeProj (schemeSheafGradedAlgebra G hqc)).scheme.ringCatSheaf.property
      ((Scheme.Modules.pullback (relativeProj (schemeSheafGradedAlgebra G hqc)).toBase).obj M) :=
  DCAG.Chow.isInvertible_presheaf_modulePullback M _

/-- The twist `𝒪(1)` of the projective bundle is invertible. -/
instance isInvertible_tautologicalTwist' :
    DCAG.SheafOfModules.IsInvertible
      (relativeProj (schemeSheafGradedAlgebra G hqc)).scheme.sheaf.obj
      (relativeProj (schemeSheafGradedAlgebra G hqc)).scheme.ringCatSheaf.property
      (DCAG.ProjectiveBundleSplitting.tautologicalTwist G hqc) :=
  DCAG.ProjectiveBundleSplitting.isInvertible_tautologicalTwist G hqc

end Chart

end DCAG.Chow.GenuineChern

end
