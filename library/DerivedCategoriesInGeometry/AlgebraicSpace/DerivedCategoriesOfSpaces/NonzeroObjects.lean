/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.VanishingAboveTheDimensionInduction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSection
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisRightDerived
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.DerivedCategories.Sup
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import TriangulatedCategories.Defs
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Basic
import Preliminaries.CohomologyOnSites.Slice.FlatLocality
import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates

/-!
# An algebraic space is empty if and only if its bounded coherent derived category is zero

The bounded coherent derived category of an algebraic space `X` has a nonzero object if and only if
`X` has a point, and this property is invariant under equivalence.

## Main results

* `DCAG.AlgebraicSpace.exists_dbCoh_not_isZero_iff`: $D^b_{\operatorname{coh}}(X)$ has a
  nonzero object if and only if $X$ has a point.
* `DCAG.CategoricalPreliminaries.IsEquivalenceOn.exists_not_isZero_iff`: an equivalence
  between full subcategories matches the existence of nonzero objects.
* `DCAG.AlgebraicSpace.nonempty_pts_iff_of_isEquivalenceOn`: spaces with equivalent
  $D^b_{\operatorname{coh}}$ are both empty or both nonempty.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Corollary 6.5, proof.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.CategoricalPreliminaries

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

namespace DCAG.AlgebraicSpace

/-- If `F` restricts to an equivalence `P → Q`, then `P` has a nonzero object if and only if `Q`
does. -/
theorem _root_.DCAG.CategoricalPreliminaries.IsEquivalenceOn.exists_not_isZero_iff
    {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D}
    (h : IsEquivalenceOn P Q F) :
    (∃ X, P X ∧ ¬ IsZero X) ↔ ∃ Y, Q Y ∧ ¬ IsZero Y := by
  obtain ⟨hF, hE⟩ := h
  let G := Q.lift (P.ι ⋙ F) fun X ↦ hF X.obj X.property
  have hP (X : P.FullSubcategory) : IsZero X ↔ IsZero X.obj := by
    rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero, ← P.ι.map_injective.eq_iff,
      CategoryTheory.Functor.map_id, Functor.map_zero, ObjectProperty.ι_obj]
  have hQ (Y : Q.FullSubcategory) : IsZero Y ↔ IsZero Y.obj := by
    rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero, ← Q.ι.map_injective.eq_iff,
      CategoryTheory.Functor.map_id, Functor.map_zero, ObjectProperty.ι_obj]
  constructor
  · rintro ⟨X, hX, h0⟩
    exact ⟨F.obj X, hF X hX, fun h ↦ h0 ((hP ⟨X, hX⟩).1
      (.of_full_of_faithful_of_isZero G _ ((hQ (G.obj ⟨X, hX⟩)).2 h)))⟩
  · rintro ⟨Y, hY, h0⟩
    let X := G.objPreimage ⟨Y, hY⟩
    exact ⟨X.obj, X.property, fun h ↦ h0 ((hQ ⟨Y, hY⟩).1
      ((G.map_isZero ((hP X).2 h)).of_iso (G.objObjPreimageIso _).symm))⟩

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **An algebraic space is empty if and only if its bounded coherent derived category is zero**.
On a space with a point the structure sheaf is not zero, and on the empty space every module is
zero (AxiomMath's `AlgebraicGeometry.Space.not_isZero_unit_of_nonempty_points` and
`AlgebraicGeometry.Space.isZero_modules_of_isEmpty_points`). -/
theorem exists_dbCoh_not_isZero_iff (X : AlgebraicSpaces B S hS) :
    (∃ M : D B S hS X, DbCoh X M ∧ ¬ IsZero M) ↔ Nonempty (Pts X) := by
  constructor
  · rintro ⟨M, -, hM⟩
    obtain ⟨i, hi⟩ := DerivedCategory.exists_not_isZero_homology hM
    by_contra h
    exact hi (isZero_modules_of_isEmpty_points B S hS X (not_nonempty_iff.1 h) _)
  · intro h
    exact ⟨_, Examples.Elliptic.dbCoh_structureObj X, fun h0 ↦
      not_isZero_unit_of_nonempty_points B S hS X h (.of_full_of_faithful_of_isZero
        (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0) _ h0)⟩

/-- If a functor restricts to an equivalence between the bounded coherent derived categories of two
algebraic spaces, then one is empty if and only if the other is. -/
theorem nonempty_pts_iff_of_isEquivalenceOn {Y₁ Y₂ : AlgebraicSpaces B S hS}
    {F : D B S hS Y₁ ⥤ D B S hS Y₂} (h : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) F) :
    Nonempty (Pts Y₁) ↔ Nonempty (Pts Y₂) := by
  rw [← exists_dbCoh_not_isZero_iff, ← exists_dbCoh_not_isZero_iff, h.exists_not_isZero_iff]

end DCAG.AlgebraicSpace
