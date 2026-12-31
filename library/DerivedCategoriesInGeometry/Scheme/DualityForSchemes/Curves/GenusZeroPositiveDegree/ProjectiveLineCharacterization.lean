/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GenusZeroPositiveDegree/ProjectiveLineCharacterization.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.StructureSheaf
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Homotopy
public import SchemeTheory.AlgebraicCurves.GenusCurve.RiemannRoch
public import SchemeTheory.AlgebraicCurves.GenusZeroPositiveDegree.PlaneConic
public import SchemeTheory.ChowHomologyAndChernClasses.CohenMacaulay
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.CohomologyOfSchemes.CohomologyZeroLinear.Basic
public import SchemeTheory.CohomologyOfSchemes.GlobalFunctions
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceProper
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.FreePresentation
public import SchemeTheory.Divisors.FlatBaseChange
public import SchemeTheory.Divisors.KoszulRegularIdealSheaf.Algebra
public import SchemeTheory.Divisors.KoszulRegularSmoothCover
public import SchemeTheory.LimitsOfSchemes.ProjectiveSpace
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.AffineOpenHom
public import SchemeTheory.MorphismsOfSchemes.DiagonalConormal.AffineDiagonal
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.MorphismsOfSchemes.RecoveryCatenary.Local
public import SchemeTheory.PropertiesOfSchemes.CardinalGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Regular
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.GlobalSections
public import SchemeTheory.Varieties.Cohomology.ZeroDimensionalSupport.Vanishing
public import SchemeTheory.Varieties.Geometrically.ProperGlobalSections
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism
public import SchemeTheory.Varieties.Smooth.GeometricallyReducedFibres
public import SchemeTheory.Varieties.Smooth.GeometricallyRegularNormal
public import SchemeTheory.Varieties.Smooth.Regular
public import SchemeTheory.Varieties.Smooth.RegularStalk

/-!
# Smooth geometrically irreducible schemes over a field

A smooth geometrically irreducible scheme over a field is geometrically integral and Gorenstein.
This is a step of the characterization of the projective line in [Stacks, Tag 0C6U].

## Main results

* `AlgebraicGeometry.geometricallyIntegral_and_isGorenstein_of_smooth`: a smooth geometrically
  irreducible scheme over `k` is geometrically integral and Gorenstein.

## References

* [Stacks Project, Tag 056S](https://stacks.math.columbia.edu/tag/056S)
* [Stacks Project, Tag 056T](https://stacks.math.columbia.edu/tag/056T)
* [Stacks Project, Tag 0C6U](https://stacks.math.columbia.edu/tag/0C6U)
* [Stacks Project, Tag 0DWG](https://stacks.math.columbia.edu/tag/0DWG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Invertible (tensorPowerModule)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- A smooth geometrically irreducible scheme over a field is geometrically integral and Gorenstein.
Smoothness gives geometric reducedness [Stacks, Tag 056T] and regularity [Stacks, Tag 056S], and a
regular scheme is Gorenstein [Stacks, Tag 0DWG]. -/
theorem geometricallyIntegral_and_isGorenstein_of_smooth [Smooth f] [GeometricallyIrreducible f] :
    GeometricallyIntegral f ∧ IsGorenstein X := by
  have : GeometricallyReduced f := geometricallyReduced_of_smooth f
  exact ⟨GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible f,
    isGorenstein_of_isRegular X (isRegular_of_smooth_over_field f)⟩

/-- `H⁰(X, 𝒪_X) = k` when the global functions are one-dimensional over `k`. The structure map
`k → Γ(X, 𝒪_X)` is an injective `k`-linear map between one-dimensional spaces. -/
theorem isIso_globalSections_of_finrank_eq_one
    (h : letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
      Module.finrank k Γ(X, ⊤) = 1) :
    IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) := by
  let : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  have : Nontrivial Γ(X, ⊤) := Module.nontrivial_of_finrank_pos (R := k) (by rw [h]; norm_num)
  have hinj : Function.Injective (Algebra.linearMap k Γ(X, ⊤)) :=
    (algebraMap k Γ(X, ⊤)).injective
  have : Module.Finite k Γ(X, ⊤) := Module.finite_of_finrank_eq_succ h
  have hsurj : Function.Surjective (Algebra.linearMap k Γ(X, ⊤)) := by
    have hrange : LinearMap.range (Algebra.linearMap k Γ(X, ⊤)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self, h]
    exact LinearMap.range_eq_top.mp hrange
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, hsurj⟩

end AlgebraicGeometry
