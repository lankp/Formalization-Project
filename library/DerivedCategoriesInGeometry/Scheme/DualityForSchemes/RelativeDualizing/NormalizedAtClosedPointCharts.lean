/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/NormalizedAtClosedPointCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.AssociatedShiftFunctionRestrict
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.NormalizedStalksOfClosedPoints
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekDualizingComplexOfCharts

/-!
# Relatively normalized dualizing complexes at closed points

Let `S` be a Noetherian scheme with a dualizing complex `ω_S`, let `p : X ⟶ S` be locally of finite
type, and let `ω_X` be normalized relative to `ω_S`: every point of `X` has an affine open
neighbourhood `U` with `ω_X|_U ≅ (U ⟶ S)^! ω_S`.  If `x` is a closed point of `X` and `ω_S` is
normalized at `p(x)`, then `ω_X` is normalized at `x`.

## Main results

* `DCAG.Duality.isNormalizedDualizingComplex_derivedStalkOfComplex`: this statement, [Stacks, Tag
  0AWL].

## References

* [Stacks Project, Tag 0AWL](https://stacks.math.columbia.edu/tag/0AWL)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality

open ChartCompactification _root_.DCAG.Duality.ProjectiveSpace
  _root_.AlgebraicGeometry.ProjectiveSpace DCAG.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Derived categories of modules over a ring are taken at the standard model, as
`Dualizing.IsNormalizedDualizingComplex` requires; those of sheaves of modules are not affected. -/
local instance (priority := 10000) (A : Type u) [CommRing A] :
    HasDerivedCategory (ModuleCat.{u} A) :=
  HasDerivedCategory.standard _

/-- A closed point of a scheme is closed in every open that contains it. -/
private theorem isClosed_singleton_opens {X : Scheme.{u}} {x : X} (hx : IsClosed ({x} : Set X))
    (U : X.Opens) (hxU : x ∈ U) : IsClosed ({⟨x, hxU⟩} : Set U.toScheme) := by
  have : ({⟨x, hxU⟩} : Set U.toScheme) = U.ι.base ⁻¹' {x} := by
    ext y
    exact ⟨fun h ↦ congrArg U.ι.base h, fun h ↦ Subtype.ext h⟩
  rw [this]
  exact hx.preimage U.ι.base.hom.continuous

/-- **Stacks Project, Tag 0AWL.** Let `S` be a Noetherian scheme with a dualizing complex `ω_S`,
let `p : X ⟶ S` be locally of finite type, and let `ω_X` be normalized relative to `ω_S`: every
point has an affine open neighbourhood `U` with `ω_X|_U ≅ (U ⟶ S)^! ω_S`.  Let `x` be a closed
point of `X`.  If the stalk of `ω_S` at `p(x)` is a normalized dualizing complex, then so is the
stalk of `ω_X` at `x`.  The source assumes also that `p(x)` is closed. -/
@[stacks 0AWL]
theorem isNormalizedDualizingComplex_derivedStalkOfComplex
    {S X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S] (p : X ⟶ S) [LocallyOfFiniteType p]
    (ωS : quasiCoherentDerivedCategory S) (hωS : IsDualizingComplex ωS.obj)
    (ωX : DerivedCategory X.Modules)
    (hωX : ∀ x : X, ∃ (U : X.Opens) (_ : IsAffine U.toScheme) (_ : x ∈ U)
      (j : CompactificationOf (Over.mk (ftsHomToBase (U.ι ≫ p)).left)),
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj ωX ≅
        ((schemeShriek (ftsHomToBase (U.ι ≫ p)) j).obj ωS).obj))
    (x : X) (hx : IsClosed ({x} : Set X))
    (hωSs : ∃ E : CochainComplex S.Modules ℤ, Nonempty (DerivedCategory.Q.obj E ≅ ωS.obj) ∧
      Dualizing.IsNormalizedDualizingComplex.{u, u} (derivedStalkOfComplex (p x) E)) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    ∀ E : CochainComplex X.Modules ℤ, Nonempty (DerivedCategory.Q.obj E ≅ ωX) →
      Dualizing.IsNormalizedDualizingComplex.{u, u} (derivedStalkOfComplex x E) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  rintro E ⟨eE⟩
  obtain ⟨U, hUa, hxU, j, ⟨e⟩⟩ := hωX x
  let g := ftsHomToBase (U.ι ≫ p)
  let x' : U.toScheme := ⟨x, hxU⟩
  have hx' : IsClosed ({x'} : Set U.toScheme) := isClosed_singleton_opens hx U hxU
  obtain ⟨ES, hES, hN⟩ := hωSs
  have hδL : associatedShiftFunction ((schemeShriek g j).obj ωS).obj x' = 0 :=
    (associatedShiftFunction_eq_of_hasUpperShriekCharts (U.ι ≫ p) hωS
      (UpperShriekCharts.hasUpperShriekCharts g j
        (upperShriekCharts g j ωS (isBoundedBelow_of_isDualizingComplex _ hωS))) hx').trans
      (((isUniversallyCatenary_and_isDimensionFunction_associatedShiftFunction hωS).2.1 (p x) ES
        hES 0).mp ((isNormalizedDualizingComplex_shift_neg_zero_iff _).mpr hN)).symm
  have hU : Dualizing.IsNormalizedDualizingComplex.{u, u}
      (derivedStalkOfComplex x' (restrictComplex U.ι E)) :=
    (associatedShiftFunction_eq_zero_iff (isDualizingComplex_upperShriek_obj g j ωS hωS)
      x').mp hδL _
      ⟨((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategoryFactors.app E).symm ≪≫
        (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.mapIso eE ≪≫ e⟩
  exact (isNormalizedDualizingComplex_shift_neg_zero_iff _).mp
    ((isNormalizedDualizingComplex_derivedStalkOfComplex_restrict_iff U.ι x' E 0).mp
      ((isNormalizedDualizingComplex_shift_neg_zero_iff _).mpr hU))

end DCAG.Duality

end
