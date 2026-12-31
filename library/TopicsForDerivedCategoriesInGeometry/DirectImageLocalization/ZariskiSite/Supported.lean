/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SchemePointsNaturality
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ZariskiSite.Modules
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ZariskiSite.Morphisms
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ProperDirectImage
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FibreScheme
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCoherent

/-!
# Bounded coherent complexes with supports on the Zariski site

Let `X` be a scheme and `T` a closed subset.  This file defines the category of the bounded
complexes with coherent cohomology sheaves on the Zariski site of `X` that vanish on `X ∖ T`.  For
`X` Noetherian, `Lε_X^*` identifies it with `D^b_{coh,T}(X)`, and the derived direct image along a
proper morphism preserves these categories.

## Main definitions

* `DCAG.DirectImageLocalization.schemePush`: the derived direct image on the Zariski sites.
* `DCAG.DirectImageLocalization.SchemeDbCohSupported`: the category.
* `DCAG.DirectImageLocalization.closedPts`: the subset of `|X|` given by `T`.

## Main results

* `DCAG.DirectImageLocalization.isEquivalenceOn_schemeDbCohSupported`: the comparison of
  the categories on the two sites.
* `DCAG.DirectImageLocalization.schemeDbCohSupported_derivedPushforward`: the derived direct
  image along a proper morphism preserves the categories.

## References

* [Lan26m] P. Lank, Lemma 2.14.

## Tags

Zariski site, étale site, derived direct image, support
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver TopologicalSpace
open DCAG.CategoricalPreliminaries DCAG.IntegralTransform.Elliptic
open DCAG.AlgebraicSpace DCAG.IntegralTransform DCAG.Mates

namespace DCAG.DirectImageLocalization

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] pointTopology

/-! ### The categories on the Zariski site -/

section Scheme

variable {Y X : Scheme.{u}} (f : Y ⟶ X)

/-- The derived pullback on the Zariski sites is exact. -/
instance isTriangulated_schemeDerivedPullback :
    (Scheme.Modules.derivedPullback f).IsTriangulated :=
  DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_isTriangulated f.toLRSHom.toShHom

/-- The derived direct image `Rf_{Zar,*} : D(Y_Zar) ⥤ D(X_Zar)`, between the derived categories of
Mathlib's `AlgebraicGeometry.Scheme.Modules`. -/
def schemePush : DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules :=
  Scheme.Modules.derivedPushforward f

instance instCommShiftSchemePush : (schemePush f).CommShift ℤ :=
  Scheme.Modules.instCommShiftDerivedPushforward f

/-- The derived direct image on the Zariski sites is exact. -/
instance isTriangulated_schemePush : (schemePush f).IsTriangulated :=
  (Scheme.Modules.derivedPullbackPushforwardAdjunction f).isTriangulated_rightAdjoint

/-- The complexes killed by a derived pullback on the Zariski sites form a triangulated
subcategory. -/
private theorem isTriangulated_kernel_schemeDerivedPullback :
    (Scheme.Modules.derivedPullback f).kernel.IsTriangulated :=
  (Functor.isTriangulated_and_isSaturated_kernel _).1

/-- The bounded complexes on the Zariski site of a scheme `X` with coherent cohomology sheaves that
vanish on `X ∖ T`, for a closed subset `T`. -/
def SchemeDbCohSupported (X : Scheme.{u}) (T : Closeds X) :
    ObjectProperty (DerivedCategory X.Modules) :=
  DerivedCategoryB.derivedCategoryBBounded (fun F : X.Modules ↦ F.IsCoherent) ⊓
    (Scheme.Modules.derivedPullback (Scheme.Opens.ι (X := X) T.compl)).kernel

/-- The complexes of `SchemeDbCohSupported X T` form a triangulated subcategory. -/
instance isTriangulated_schemeDbCohSupported (X : Scheme.{u}) (T : Closeds X) :
    (SchemeDbCohSupported X T).IsTriangulated := by
  let P : ObjectProperty (DerivedCategory X.Modules) :=
    DerivedCategoryB.derivedCategoryBBounded fun F : X.Modules ↦ F.IsCoherent
  let Q : ObjectProperty (DerivedCategory X.Modules) :=
    (Scheme.Modules.derivedPullback (Scheme.Opens.ι (X := X) T.compl)).kernel
  have : P.IsTriangulated := DerivedCategoryB.derivedCategoryBBounded_isTriangulated _
    (DCAG.AlgebraicGeometry.ProperSupportCoherent.isCoherent_isWeakSerre X)
  have : P.IsClosedUnderIsomorphisms :=
    DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms _
      (DCAG.AlgebraicGeometry.ProperSupportCoherent.isCoherent_isWeakSerre X)
  have : Q.IsTriangulated := isTriangulated_kernel_schemeDerivedPullback _
  exact inferInstanceAs (P ⊓ Q).IsTriangulated

instance isClosedUnderIsomorphisms_schemeDbCohSupported (X : Scheme.{u}) (T : Closeds X) :
    (SchemeDbCohSupported X T).IsClosedUnderIsomorphisms where
  of_iso {_ _} e h :=
    ⟨(DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms _
      (DCAG.AlgebraicGeometry.ProperSupportCoherent.isCoherent_isWeakSerre X)).of_iso e h.1,
      h.2.of_iso ((Scheme.Modules.derivedPullback (Scheme.Opens.ι (X := X) T.compl)).mapIso e.symm)⟩

end Scheme

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The subset of `|X|` that corresponds to a closed subset `T` of a scheme `X`. -/
def closedPts (X : BigFppfOver B S hS) (T : Closeds ((toScheme B S hS).obj X)) :
    Set (Pts (schemeSpace X)) :=
  schemePointsHomeomorph B S hS X ⁻¹' T

/-- The subset of `|X|` that corresponds to a closed subset of the scheme `X` is closed. -/
theorem isClosed_closedPts (X : BigFppfOver B S hS) (T : Closeds ((toScheme B S hS).obj X)) :
    IsClosed (closedPts X T) :=
  T.isClosed.preimage (schemePointsHomeomorph B S hS X).continuous

/-- The preimage of `T` under a morphism of schemes `f : Y ⟶ X` corresponds to `|f|⁻¹(T)`. -/
theorem closedPts_preimage {Y X : BigFppfOver B S hS} (f : Y ⟶ X)
    (T : Closeds ((toScheme B S hS).obj X)) :
    closedPts Y (T.preimage ((toScheme B S hS).map f).continuous) =
      ptsMap (schemeSpaceMap f) ⁻¹' closedPts X T := by
  refine Set.ext fun x ↦ Iff.of_eq (congrArg (· ∈ T) ?_)
  exact (schemePointsHomeomorph B S hS X).symm_apply_eq.1
    ((schemePointsHomeomorph_symm_naturality B S hS f _).symm.trans
      (congrArg (ptsMap (schemeSpaceMap f)) ((schemePointsHomeomorph B S hS Y).symm_apply_apply x)))

/-- For a Noetherian scheme `X` and a closed subset `T`, the functor `Lε_X^*` restricts to an
equivalence from the bounded complexes with coherent cohomology sheaves on the Zariski site that
vanish on `X ∖ T` to `D^b_{coh,T}(X)`. -/
theorem isEquivalenceOn_schemeDbCohSupported (X : BigFppfOver B S hS)
    [IsNoetherian ((toScheme B S hS).obj X)] (T : Closeds ((toScheme B S hS).obj X)) :
    IsEquivalenceOn (SchemeDbCohSupported ((toScheme B S hS).obj X) T)
      (DbCohSupported (schemeSpace X) (closedPts X T)) (schemeAssociated X) := by
  have hX : IsNoetherianSpace (schemeSpace X) :=
    AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian X
  have h := (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit X).1
  have h' := (isEquivalenceOn_dminusCoh_and_boundedCoh X).2
  have hle := derivedCategoryB_isCoherent_le_isQuasicoherent ((toScheme B S hS).obj X)
  let P : ObjectProperty (DerivedCategory ((toScheme B S hS).obj X).Modules) :=
    DerivedCategoryB.derivedCategoryBBounded fun F ↦ F.IsCoherent
  have : P.IsClosedUnderIsomorphisms :=
    DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms _
      (DCAG.AlgebraicGeometry.ProperSupportCoherent.isCoherent_isWeakSerre _)
  have := isClosedUnderIsomorphisms_dbCohSupported (schemeSpace X) (closedPts X T)
  refine isEquivalenceOn_of_le h (fun E hE ↦ hle E hE.1.2) (fun E hE ↦ hE.1.1.2) fun E hE ↦ ?_
  have hcoh : coh (schemeSpace X) =
      isCoherent.{u, u} B S hS (schemeSpace X).1 (schemeSpace X).2 :=
    funext fun M ↦ propext (Duality.coh_iff_isCoherent _ M)
  rw [hcoh] at h'
  refine and_congr ((prop_iff_of_isEquivalenceOn (P' := P) h h' (fun E hE ↦ hle E hE.2) hE).trans
    (BaseChange.dbCoh_iff_of_isNoetherian hX _).symm) ?_
  refine (isZero_derivedPullback_iff_supp_subset T.compl E hE).trans ?_
  rw [closedPts, Closeds.coe_compl, compl_compl]

/-! ### Proper direct images -/

section Functor

variable {Y X : BigFppfOver B S hS} (f : Y ⟶ X)
  [IsNoetherian ((toScheme B S hS).obj Y)] [IsNoetherian ((toScheme B S hS).obj X)]
  [_root_.AlgebraicGeometry.IsProper ((toScheme B S hS).map f)]
  (T : Closeds ((toScheme B S hS).obj X))

/-- The functor `Rf_{Zar,*}` maps the bounded complexes with coherent cohomology sheaves that vanish
on `Y ∖ |f|⁻¹(T)` to those that vanish on `X ∖ T`, for a proper morphism `f : Y ⟶ X` of Noetherian
schemes: this holds for `Rf_*` on the small étale sites, and `ρ` is an isomorphism. -/
theorem schemeDbCohSupported_derivedPushforward :
    SchemeDbCohSupported _ (T.preimage ((toScheme B S hS).map f).continuous) ≤
      (SchemeDbCohSupported _ T).inverseImage (schemePush ((toScheme B S hS).map f)) := by
  intro E hE
  have hqc := derivedCategoryB_isCoherent_le_isQuasicoherent _ E hE.1.2
  have hpush := isQuasicoherent_derivedPushforward ((toScheme B S hS).map f) ⟨E, hqc⟩
  have := isIso_schemeAssociatedPushMap_app f E hqc
  have := isClosedUnderIsomorphisms_dbCohSupported (schemeSpace X) (closedPts X T)
  have := isClosedUnderIsomorphisms_schemeDbCohSupported ((toScheme B S hS).obj X) T
  refine (prop_iff_of_isEquivalenceOn (P' := SchemeDbCohSupported _ T)
    (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit X).1
    (isEquivalenceOn_schemeDbCohSupported X T)
    (fun E hE ↦ derivedCategoryB_isCoherent_le_isQuasicoherent _ E hE.1.2) hpush).2 ?_
  refine (DbCohSupported _ _).prop_of_iso (asIso ((schemeAssociatedPushMap f).app E)).symm ?_
  refine dbCohSupported_push (schemeSpaceMap f)
    (AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian X)
    ((Examples.Elliptic.isProper_yoneda_map_iff f).2 inferInstance) (isClosed_closedPts X T) _ ?_
  rw [← closedPts_preimage]
  exact (isEquivalenceOn_schemeDbCohSupported Y _).choose E hE

end Functor

end DCAG.DirectImageLocalization
