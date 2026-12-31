/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/GysinGysinCommute.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Length.RingEquiv
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import Mathlib.Data.ENat.BigOperators
public import SchemeTheory.Divisors.Chow.UniversalPrincipalDivisor.InfinityCartier
public import SchemeTheory.Divisors.InvertibleSheafPullback
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.Bivariant.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericResidueField
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.IdealSheafStalk
public import Preliminaries.CommutativeAlgebra.Blowup.Affine
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Tactic
public import Mathlib.RingTheory.SimpleModule.Rank
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.RingTheory.Flat.Domain
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.Existence
public import Preliminaries.CommutativeAlgebra.HilbertSamuel.Dimension
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.Transform.GenericPoints
public import SchemeTheory.Varieties.GeometricFieldChange.QuasiFiniteCodimensionOne
public import Preliminaries.CommutativeAlgebra.InvertibleRankOneModule.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponentModuleIso
public import SchemeTheory.Divisors.Reflexive.HullExtension
public import SchemeTheory.Divisors.RegularSectionAssociatedPoints
public import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import SchemeTheory.PropertiesOfSchemes.StalkSupport
public import SchemeTheory.Divisors.Meromorphic.DenominatorRule
public import SchemeTheory.Divisors.RegularSectionExistence
public import SchemeTheory.PropertiesOfSchemes.UnitStalk
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import SchemeTheory.SemistableReduction.Curves.Models.SpecialFiberPrincipal
public import SchemeTheory.Divisors.CanonicalSectionNonvanishing
public import SchemeTheory.Divisors.RegularSectionIntegral
public import SchemeTheory.Descent.TrivialModulePullback

/-!
# The pullback of an invertible module, for the pullback functor of schemes

The pullback of an invertible module along a morphism of schemes is invertible, as an instance for
`AlgebraicGeometry.Scheme.Modules.pullback`.

## References

* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.Chow

/-- The pullback of an invertible module along a morphism of schemes is invertible. -/
instance isInvertible_modulePullback_obj {X X' : Scheme.{u}} (f : X' ⟶ X) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    DCAG.SheafOfModules.IsInvertible X'.sheaf.obj X'.ringCatSheaf.property
      ((Scheme.Modules.pullback f).obj L) :=
  isInvertible_presheaf_modulePullback L f

end DCAG.Chow

end
