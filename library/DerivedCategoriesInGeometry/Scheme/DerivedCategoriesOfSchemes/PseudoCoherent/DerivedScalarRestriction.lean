/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/DerivedScalarRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.DerivedRestrictModules
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# Restriction of scalars along `f⁻¹𝒪_S ⟶ 𝒪_X` on derived categories

Let `f : X ⟶ S` be a morphism of schemes. Restriction of scalars along `f⁻¹𝒪_S ⟶ 𝒪_X` is exact,
because it does not change the underlying sheaf of abelian groups. So it induces a functor
`D(𝒪_X) ⥤ D(f⁻¹𝒪_S)`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.inverseImageRingToStructure`
* `AlgebraicGeometry.Scheme.Hom.scalarRestriction`
* `AlgebraicGeometry.Scheme.Hom.derivedScalarRestriction`
* `AlgebraicGeometry.Scheme.Hom.derivedScalarRestrictionFactors`

## Main results

* `AlgebraicGeometry.Scheme.Hom.exactFunctor_scalarRestriction`

## References

* [Stacks Project, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open TopologicalSpace StrictlyPerfect

universe d d' u

namespace AlgebraicGeometry

/-! ### Exactness of restriction of scalars -/

namespace RingedSpace

/-- Restriction of scalars along a map of sheaves of rings is additive. -/
public theorem additive_restrictScalars (Y : RingedSpace.{u, u})
    {R : Sheaf (Opens.grothendieckTopology Y.carrier) RingCat.{u}}
    (a : R ⟶ structureSheafOfRings.{u} Y) :
    (SheafOfModules.restrictScalars.{u, u, u, u} a).Additive :=
  inferInstance

/-- Restriction of scalars along a map of sheaves of rings `R ⟶ 𝒪_Y` is exact. -/
public theorem exactFunctor_restrictScalars (Y : RingedSpace.{u, u})
    {R : Sheaf (Opens.grothendieckTopology Y.carrier) RingCat.{u}}
    (a : R ⟶ structureSheafOfRings.{u} Y) :
    PreservesFiniteLimits (SheafOfModules.restrictScalars.{u, u, u, u} a) ∧
      PreservesFiniteColimits (SheafOfModules.restrictScalars.{u, u, u, u} a) := by
  have : PreservesFiniteColimits (SheafOfModules.toSheaf.{u, u, u, u} R) :=
    DCAG.SheafOfModules.instPreservesFiniteColimitsToSheaf R
  have : PreservesFiniteColimits
      (SheafOfModules.toSheaf.{u, u, u, u} (structureSheafOfRings.{u} Y)) :=
    DCAG.SheafOfModules.instPreservesFiniteColimitsToSheaf _
  have hlim : PreservesFiniteLimits (SheafOfModules.restrictScalars.{u, u, u, u} a ⋙
      SheafOfModules.toSheaf.{u, u, u, u} R) := by
    change PreservesFiniteLimits
      (SheafOfModules.toSheaf.{u, u, u, u} (structureSheafOfRings.{u} Y))
    infer_instance
  have hcolim : PreservesFiniteColimits (SheafOfModules.restrictScalars.{u, u, u, u} a ⋙
      SheafOfModules.toSheaf.{u, u, u, u} R) := by
    change PreservesFiniteColimits
      (SheafOfModules.toSheaf.{u, u, u, u} (structureSheafOfRings.{u} Y))
    infer_instance
  exact ⟨preservesFiniteLimits_of_reflects_of_preserves _
      (SheafOfModules.toSheaf.{u, u, u, u} R),
    preservesFiniteColimits_of_reflects_of_preserves _
      (SheafOfModules.toSheaf.{u, u, u, u} R)⟩

end RingedSpace

/-! ### Restriction of scalars along `f⁻¹𝒪_S ⟶ 𝒪_X` -/

namespace Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The map of sheaves of rings `f⁻¹𝒪_S ⟶ 𝒪_X` of a morphism `f : X ⟶ S`. -/
public def inverseImageRingToStructure :
    structureSheafOfRings.{u} (RingedSpace.inverseImage S.toRingedSpace f.base) ⟶
      structureSheafOfRings.{u} X.toRingedSpace :=
  (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u})).map (inverseImageStructureMap f)

/-- Restriction of scalars along `f⁻¹𝒪_S ⟶ 𝒪_X`, from `𝒪_X`-modules to `f⁻¹𝒪_S`-modules. -/
public def scalarRestriction : OXMod.{u, u} X.toRingedSpace ⥤
    OXMod.{u, u} (RingedSpace.inverseImage S.toRingedSpace f.base) :=
  SheafOfModules.restrictScalars (inverseImageRingToStructure f)

/-- Restriction of scalars along `f⁻¹𝒪_S ⟶ 𝒪_X` is additive. -/
public instance additive_scalarRestriction : (scalarRestriction f).Additive :=
  RingedSpace.additive_restrictScalars X.toRingedSpace (inverseImageRingToStructure f)

/-- Restriction of scalars along `f⁻¹𝒪_S ⟶ 𝒪_X` is exact. -/
public theorem exactFunctor_scalarRestriction :
    PreservesFiniteLimits (scalarRestriction f) ∧
      PreservesFiniteColimits (scalarRestriction f) :=
  RingedSpace.exactFunctor_restrictScalars X.toRingedSpace (inverseImageRingToStructure f)

/-- Restriction of scalars along `f⁻¹𝒪_S ⟶ 𝒪_X` is left exact. -/
public instance preservesFiniteLimits_scalarRestriction :
    PreservesFiniteLimits (scalarRestriction f) :=
  (exactFunctor_scalarRestriction f).1

/-- Restriction of scalars along `f⁻¹𝒪_S ⟶ 𝒪_X` is right exact. -/
public instance preservesFiniteColimits_scalarRestriction :
    PreservesFiniteColimits (scalarRestriction f) :=
  (exactFunctor_scalarRestriction f).2

/-! ### The induced functor on derived categories -/

section Derived

variable [HasDerivedCategory.{d} (OXMod.{u, u} X.toRingedSpace)]
  [HasDerivedCategory.{d'} (OXMod.{u, u} (RingedSpace.inverseImage S.toRingedSpace f.base))]

/-- Restriction of scalars along `f⁻¹𝒪_S ⟶ 𝒪_X` on derived categories. -/
public def derivedScalarRestriction :
    DerivedCategory (OXMod.{u, u} X.toRingedSpace) ⥤
      DerivedCategory (OXMod.{u, u} (RingedSpace.inverseImage S.toRingedSpace f.base)) :=
  (scalarRestriction f).mapDerivedCategory

/-- Derived restriction of scalars commutes with the shift. -/
public instance commShiftDerivedScalarRestriction :
    (derivedScalarRestriction f).CommShift ℤ :=
  inferInstanceAs ((scalarRestriction f).mapDerivedCategory.CommShift ℤ)

/-- Derived restriction of scalars is a triangulated functor. -/
public instance isTriangulated_derivedScalarRestriction :
    (derivedScalarRestriction f).IsTriangulated :=
  inferInstanceAs ((scalarRestriction f).mapDerivedCategory.IsTriangulated)

/-- On a complex, derived restriction of scalars is termwise restriction of scalars. -/
public def derivedScalarRestrictionFactors :
    DerivedCategory.Q ⋙ derivedScalarRestriction f ≅
      (scalarRestriction f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  (scalarRestriction f).mapDerivedCategoryFactors

end Derived

end Scheme.Hom

end AlgebraicGeometry

end
