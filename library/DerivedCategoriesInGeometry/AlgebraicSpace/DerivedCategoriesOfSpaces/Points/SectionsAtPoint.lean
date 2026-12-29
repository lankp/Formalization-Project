/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ClosedPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceClosedPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceFieldSpectrum
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Chow.GenericFibreResidueFieldSquare
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.AffineSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Defs
public import Preliminaries.DerivedCategories.HomAcyclic
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Basic

/-!
# Sections of complexes supported at a closed point

On a Noetherian algebraic space `X` with a closed point `x`, the coherent sheaves supported at `x`
have no higher cohomology, those which are not zero have nonzero sections, and the cohomology of a
bounded complex with coherent cohomology supported at `x` is that of its cohomology sheaves.

## Main results

* `DCAG.AlgebraicSpace.isZero_rightDerived_and_not_isZero_globalSections`: `H^j(X, M) = 0`
  for `j > 0`, and `Γ(X, M) ≠ 0` for `M ≠ 0`, when `M` is coherent and supported at `x`.
* `DCAG.AlgebraicSpace.nonempty_hom_structureObj_shift_equiv`: `H^j(X, C) ≅ Γ(X, H^j(C))`
  when `C` is bounded with coherent cohomology and supported at `x`.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 4.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03JX, 0H1R, 0H1U.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.AlgebraicSpace

open DCAG.Examples

open DCAG.BaseChange DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 6000] hasInjectiveResolutions_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS}

/-- A closed point `x` of a Noetherian algebraic space is the point set of an affine closed
subspace: the residual space at `x`, which is the spectrum of a field and whose inclusion is a
closed immersion (AxiomMath's Stacks 03JX, 0H1R and 0H1U). -/
theorem exists_closedSubspace_isAffineSpace_range_eq_singleton (hX : IsNoetherianSpace X)
    {x : Pts X} (hx : IsClosedPt x) : ∃ Z : ClosedSubspaces B S hS X.1,
      IsAffineSpace B S hS Z.1.toFunctor ∧
        Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) = {x} := by
  obtain ⟨Z, r, hr, hrc⟩ :=
    (isClosed_singleton_iff_exists_isResidualSpaceAt_isClosedImmersion B S hS X.2 hX.2.2 x).1 hx
  let i : (⟨Z, hr.1⟩ : AlgebraicSpaces B S hS) ⟶ X := ObjectProperty.homMk r
  obtain ⟨k, hk⟩ := exists_isIso_fieldMorphism_of_isDecentSpace B S hS X.2
    (isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS X.1 X.2 hX.2.1) x r hr
  have : Mono r := hr.2.1
  refine ⟨closedSubspaceOfIsClosedImmersion B S hS i hrc, ?_, ?_⟩
  · exact ⟨k.siteObject B S hS Z, isAffine_toScheme_obj_siteObject B S hS k,
      ⟨(asIso (Subfunctor.toRange r)).symm ≪≫ (asIso (fieldMorphism B S hS Z k)).symm⟩⟩
  · rw [← range_ptsMap_eq_range_closedSubspaceOfIsClosedImmersion i hrc]
    exact range_pointsMap_of_isResidualSpaceAt B S hS r hr

/-- **Sections of a coherent sheaf supported at a closed point** ([Lan26k], the first display in the
proof of Lemma 4.1).  Let `M` be a coherent sheaf on a Noetherian algebraic space `X` with
`Supp(M) ⊆ {x}` for a closed point `x`.  Then `H^j(X, M) = 0` for `j > 0`, and `Γ(X, M) ≠ 0` if
`M ≠ 0`. -/
theorem isZero_rightDerived_and_not_isZero_globalSections (hX : IsNoetherianSpace X)
    {x : Pts X} (hx : IsClosedPt x) {M : Space.Modules.{u, u} B S hS X.1 X.2}
    (hM : IsCoherent B S hS X.1 X.2 M)
    (hMx : supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj M) ⊆ {x}) :
    (∀ j, 0 < j → IsZero (((globalSectionsAb B S hS X).rightDerived j).obj M)) ∧
      (¬ IsZero M → ¬ IsZero ((globalSectionsAb B S hS X).obj M)) := by
  obtain ⟨Z, hZa, hZx⟩ := exists_closedSubspace_isAffineSpace_range_eq_singleton hX hx
  obtain ⟨n, hn⟩ := (cohSupported_iff_exists_idealPowSubmodule_eq_bot hX Z ⟨M, hM⟩).1 (hZx ▸ hMx)
  refine isZero_rightDerived_and_not_isZero_of_isPowAnnihilated hX Z hZa n M hM ?_
  rwa [← Space.idealPowerMultiple_eq_bot_iff, idealPowerMultiple_eq_idealPowSubmodule]

/-- **Cohomology of a complex supported at a closed point** ([Lan26k], the second display in the
proof of Lemma 4.1).  Let `C` be a bounded complex with coherent cohomology on a Noetherian
algebraic space `X` with `Supp(C) ⊆ {x}` for a closed point `x`.  Then
`H^j(X, C) ≅ Γ(X, H^j(C))` for every `j`, where `H^j(X, C)` is the group `Hom(O_X, C[j])`. -/
theorem nonempty_hom_structureObj_shift_equiv (hX : IsNoetherianSpace X)
    {x : Pts X} (hx : IsClosedPt x) {C : D B S hS X} (hC : DbCohSupported X {x} C) (j : ℤ) :
    Nonempty ((structureObj X ⟶ C⟦j⟧) ≃+ (globalSectionsAb B S hS X).obj
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj C)) := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hcoh⟩ := (dbCoh_iff_of_isNoetherian hX C).1 hC.1
  have : C.IsGE a := (C.isGE_iff a).2 ha
  have : C.IsLE b := (C.isLE_iff b).2 hb
  obtain ⟨e⟩ := DerivedCategory.nonempty_hom_shift_equiv
    (C := SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) (SheafOfModules.unit _) C a b
    (fun i n hn f ↦ by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
      have h := (isZero_rightDerived_and_not_isZero_globalSections hX hx (hcoh i)
        ((Set.subset_iUnion _ i).trans hC.2)).1 n (by exact_mod_cast hn)
      exact (Elliptic.homStructureObjAddEquiv (X := X) _ n).injective
        ((AddCommGrpCat.subsingleton_of_isZero h).elim _ _)) j
  exact ⟨e.trans ((DCAG.Cohomology.SiteModules.coyonedaUnitGlobalSectionsIso _).app
    _).addCommGroupIsoToAddEquiv⟩

end DCAG.AlgebraicSpace
